# MATH0037 Lecture Notes

By Samuel Coskey

Based partially upon texts and notes by H Enderton, S Thomas, K Kunen, and others.

#### Table of contents

[Part I: Introduction to logic and set theory](#part-i-introduction-to-logic-and-set-theory)

- [1. Propositional logic](#1-propositional-logic)
- [2. More propositional logic, introductory set theory](#2-more-propositional-logic-introductory-set-theory)
- [3. Axiomatic set theory and foundations](#3-axiomatic-set-theory-and-foundations)

[Part II: First order logic and completeness](#part-ii-first-order-logic-and-completeness)

- [4. First order syntax, models](#4-first-order-syntax-models)
- [5. First order semantics, deductions](#5-first-order-semantics-deductions)
- [6. Compactness and completeness](#6-completeness-and-compactness)
- [7. Applications of compactness, more about theories](#7-applications-of-compactness-model-theory)

[Part III: Computability theory and incompleteness](#part-iii-computability-theory-and-incompleteness)

- [8. Definability, absoluteness, and decidability](#8-definability-absoluteness-and-decidability)
- [9. Computable functions, recursion, and undecidable sets](#9-computable-functions-recursion-and-undecidable-sets)
- [10. Decidability in logic and incompleteness](#10-decidability-in-logic-and-incompleteness)

## Part I: Introduction to logic and set theory

#### Introduction

*Logic* is the area of study that concerns reasoning. It has of course been studied by both philosophers and mathematicians for several millennia.

In this module we will study *mathematical logic*, which has been studied since the late 1800s. During that period mathematics itself was rapidly evolving and modernising, and mathematical logic was developed as the foundation for contemporary mathematics.

At its most basic level, mathematical logic provides a language we can use when discussing mathematics. To see why this is necessary, consider the classic statement: ``This sentence is false.'' This statement can't be true and it can't be false, because both options lead to a contradiction; this is called the *liar paradox*. When we use logical language, we ensure that any statement we express may be assigned a truth value without encountering a contradiction.

Logical language provides a foundation for rigorously defining mathematical structures like number systems, functions, graphs, groups, rings, topological spaces, and so on. It allows us to express theorems and conjectures about mathematical structures, and to prove or disprove such statements.

The modern field of mathematical logic consists of three interconnected subfields: set theory, first order logic and model theory, and computability theory. In these notes we will introduce the three subfields in their turn, with the largest amount of time spent on first order logic. First however we introduce propositional logic, because it is simple and helps motivate the modern logic.

### 1. Propositional logic

We begin our study of mathematical logic with *propositional logic*. Propositional logic deals with the boolean connectives (P implies Q, and so forth) but excludes quantifiers (for all, there exists). In the next part we will study first order logic, which adds in the quantifiers.

In logic we often distinguish between *syntax* and *semantics*. Syntax is like spelling and grammar, for example, deciding what symbols we will use and how we can put them together to make statements. Semantics gives the statements meaning, for example, deciding which statements are true under various assumptions.

We begin by introducing the syntax of propositional logic.

**Definition** The *alphabet* of propositional logic consists of the following symbols:

* the boolean connective symbols: $\neg$, $\wedge$, $\vee$, $\rightarrow$, $\leftrightarrow$
* propositional variable symbols: $P_1,P_2,P_3,\ldots$ (or sometimes $P,Q,R,\ldots$, $A,B,C,\ldots$, etc)
* brackets, also called parentheses: $($, $)$

**Definition** An *expression* is any finite sequence of symbols using the alphabet of propositional logic.

For example, both of the following are expressions:

* $(P\wedge Q)\vee R$
* $((P\rightarrow($

Clearly some expressions are more useful than others! The next key definition helps us pick out the expressions that are more likely to have a useful meaning.

**Definition** An expression is called a *well-formed formula* (or *wff*, or simply *formula*) if it can be constructed using the following base case and recursive rule:

* Every propositional variable symbol is a formula
* If $\alpha$ and $\beta$ are formulas, then so are $(\neg\alpha)$, $(\alpha\wedge\beta)$, $(\alpha\vee\beta)$, $(\alpha\rightarrow\beta)$, $(\alpha\leftrightarrow\beta)$

For example, the following are all well-formed formulas:

* $((P\wedge Q)\vee R)$
* $(P\rightarrow ((\neg Q)\vee (R\rightarrow P)))$

The following are not well-formed formulas:

* $((P\rightarrow)$
* $P\wedge Q\mathbin{\neg} R$

The expression $(P\wedge Q)\vee R$ mentioned above technically **is not** a well-formed formula because it has too few brackets. As humans we can see it should be interpreted as $((P\wedge Q)\vee R)$. When there is no cause for confusion we will sometimes write such incorrect expressions, and ask the reader to mentally insert the needed brackets.

In fact, the brackets could be completely eliminated by introducing an order of operations. For example, many authors declare that $\wedge$ should be applied before $\vee$. Thus the expression $P\wedge Q\vee R$ could be uniquely interpreted as $((P\wedge Q)\vee R)$. In these notes we will not assume any precedence order.

Another way to eliminate the brackets would be to use prefix notation instead of infix notation. In prefix notation we write $\mathord{\wedge}PQ$ instead of $(P\wedge Q)$, and similarly for all the other connective symbols. For the moment we will continue with the more familiar infix notation and brackets, but in the future we will switch to prefix notation for greater generality.

We now introduce the semantics of propositional logic, which is governed by truth tables. In the following, let $\alpha$ and $\beta$ be well-formed formulas.

$$\begin{array}{cc}\alpha&(\neg\alpha)\\\hline T&F\\F&T\end{array}$$

$$\begin{array}{ccc}\alpha&\beta&(\alpha\wedge\beta)\\\hline T&T&T\\T&F&F\\F&T&F\\F&F&F\end{array}$$

The boolean conditional connective $\rightarrow$ sometimes sparks a little bit of discussion.

$$\begin{array}{ccc}\alpha&\beta&(\alpha\rightarrow\beta)\\\hline T&T&T\\T&F&F\\F&T&T\\F&F&T\end{array}$$

This truth table attempts to capture the truth logic of implication without any causation. (This is sometimes called the *material conditional*.) We can think of $\alpha\rightarrow\beta$ like a promise: if $\alpha$ is true then $\to$ promises that $\beta$ is also true. If $\alpha$ is not true, then $\to$ doesn't promise anything, so $\alpha\to\beta$ is "vacuously true". We will see soon that this definition is useful because it forms a key part of the logic of deduction.

We invite the reader to fill in truth tables for the rest of the boolean connectives.

We now show how the truth tables are used. In the following, we say the set of *truth values* is $\set{T,F}$.

**Definition** A *truth assignment* or *valuation* is a function $v$ from the set of propositional symbols to the set of truth values. That is, $v\colon\set{P_1,P_2,\ldots}\to\set{T,F}$.

In other words, a truth assignment $v$ says whether each propositional symbol is true or false. Since the propositional symbols are the simplest well-formed formulas, intuitively we should be able to use $v$ together with the truth tables of the boolean connectives to determine whether $v$ says any well-formed formula $\alpha$ is true or false. The following definition makes this idea formal.

**Definition** Let $v$ be a truth assignment and $\alpha$ be a well-formed formula. We define $v\models\alpha$, said aloud "$v$ satisfies $\alpha$", using the following base case and recursive rules:

* If $\alpha=P$ and $v(P)=T$, let $v\models\alpha$. If $v(P)=F$ let $v\not\models\alpha$.
* If $\alpha=\neg\beta$ and $v\models\beta$ then let $v\not\models\alpha$. If $v\not\models\beta$ then let $v\models\alpha$.
* If $\alpha=\beta\wedge\gamma$ and $v\models\beta$ and $v\models\gamma$ then let $v\models\alpha$; otherwise let $v\not\models\alpha$.
* We invite the reader to add an additional recursive rule for each boolean connective using your truth tables as guides.

For the record, we state that the above definition is *well-defined*, meaning that for any $v$ and $\alpha$ it follows from these rules that either $v\models\alpha$ or $v\not\models\alpha$, and not both. While this assertion may seem intuitively true or unnecessary, it can be proved by a simple induction (we will do this in the next part).

When $v\models\alpha$ we think to ourselves that $\alpha$ is true under the assumptions contained within $v$. This is the real meaning of a well-formed formula $\alpha$: if we know the truth values of the propositional symbols then we can use the structure of $\alpha$ to derive the truth value of $\alpha$.

**Example** Let $\alpha$ be the well-formed formula $((P\leftrightarrow Q)\wedge(Q\rightarrow R))\rightarrow P$. In lecture we will consider several truth assignments $v$ and analyse in each case whether $v\models\alpha$.

Typically, some truth assignments will make $\alpha$ true, and others will make $\alpha$ false. However for some very special formulas $\alpha$, the truth assignment may have no impact on the truth value of $\alpha$. For instance, if $\alpha$ is the formula $P\vee\neg P$, then clearly all truth assignments $v$ make $\alpha$ true.

**Definition** A well-formed formula $\alpha$ is a *tautology* if for every truth assignment $v$ we have $v\models\alpha$.

The tautologies are thus little bits of reasoning that are always true, regardless of the truth values of the propositional variables. Another example of a tautology is $(P\wedge Q)\rightarrow P$. This is because any truth assignment that makes $P\wedge Q$ true must also make $P$ true.

The $\models$ notation may also be used for a set of formulas.

**Definition** Let $v$ be a truth assignment and let $\Sigma$ be a set of well-formed formulas. We say $v\models\Sigma$, read "$v$ satisfies $\Sigma$", if for all $\sigma\in\Sigma$ we have $v\models\sigma$.

We now introduce semantic implication.

**Definition** Let $\Sigma$ be a set of well-formed formulas, and $\alpha$ be a well-formed formula. We say $\Sigma\models\alpha$ if for every truth assignment $v$, if $v\models\Sigma$ then $v\models\alpha$.

Here $\Sigma$ acts like a theory or set of axioms, and $\alpha$ acts like a theorem or consequence of those axioms. It would also be possible to put a set of formulas on the right side, but we don't have any particular need to do so.

**Example** Let $\Sigma=\set{(\neg S)\vee R, R\rightarrow P, S}$, and let $\alpha=P$. In lecture we will show that $\Sigma\models\alpha$.

Semantic implication is related to the $\to$ implication. For example, we invite the reader to verify that $\alpha\vDash\beta$ if and only if $\alpha\to\beta$ is a tautology. We further invite the reader to observe a similar equivalence holds when $\Sigma$ is finite. Therefore, semantic implication $\Sigma\models\alpha$ is more interesting when $\Sigma$ is infinite. The next result about semantic implication is the cornerstone of propositional logic.

**Theorem** (Compactness theorem, version I). Let $\Sigma$ be a set of well-formed formulas. If $\Sigma\models\alpha$, then there exists a finite subset $\Sigma_0\subset\Sigma$ such that $\Sigma_0\models\alpha$.

The name of the compactness theorem is due to its relationship to the idea of compactness in analysis, something which we will explain later on.

The compactness theorem can be restated as a statement about consistency.

**Definition** Let $\Sigma$ be a set of well-formed formulas. We say $\Sigma$ is *consistent* if there exists a truth assignment $v$ such that $v\models\Sigma$.

We invite the reader to verify that $\Sigma$ is consistent if and only if $\Sigma\not\models(P\wedge(\neg P))$. Sometimes the symbol $\bot$ is used for a tautologically false formula such as $(P\wedge(\neg P))$. Thus we may say $\Sigma$ is consistent if and only if $\Sigma\not\models\bot$.

**Theorem** (Compactness theorem, version II). Let $\Sigma$ be a set of well-formed formulas. If every finite subset of $\Sigma$ is consistent, then $\Sigma$ is consistent.

We invite the reader to establish an equivalence between the two versions of the compactness theorem.

The compactness theorem has many interesting applications, to give a taste of this we explore just one of them from combinatorial graph theory. Recall that if $G$ is a graph with edge relation $\sim$, then a *proper coloring* of $G$ with $n$ colors is a function $\chi\colon G\to\set{c_1,\ldots,c_n}$ such that for $a,b\in G$ we have $a\sim b$ implies $\chi(a)\neq\chi(b)$.

**Corollary** Let $G$ be a combinatorial graph, finite or infinite. Suppose that every finite subgraph $G_0\subset G$ has a proper coloring with $n$ colors. Then $G$ has a proper coloring with $n$ colors.

*Proof*: The key is that proper colorability can be encoded using well-formed formulas. For convenience we will use the propositional variable symbols $P_{a,i}$, where $a\in G$ and $i\in 1,\ldots,n$. We then let $\Sigma$ consist of the following axioms:

> * $P_{a,1}\vee\cdots\vee P_{a,n}$ for each $a\in G$ and each $i$
> * $\neg(P_{a,i}\wedge P_{a,j})$ for each $a\in G$ and each $i,j$ such that $i\neq j$
> * $\neg(P_{a,i}\wedge P_{b,i})$ for each $a,b\in G$ such that $a\sim b$, and each $i$

The reader should verify that there exists a truth assignment $v$ that satisfies $\Sigma$ if and only if there exists a proper coloring $\chi$ with $n$ colors.

We claim $\Sigma$ is finitely satisfiable. To see this let $\Sigma_0\subset\Sigma$ be a finite subset. Note that since $\Sigma_0$ is finite and each sentence is finite in length, there exists a finite subset $G_0\subset G$ consisting just of the vertices of $G$ that appear in a subscript of a propositional symbol in $\Sigma_0$. By our hypothesis, there exists a proper coloring $\chi_0$ of $G_0$ with $n$ colors. Using the observation from the previous paragraph, this implies that $\Sigma_0$ is consistent.

By the compactness theorem, we have that $\Sigma$ is consistent. Again, as we have seen, this implies there exists a proper coloring of $G$ with $n$ colors. $\blacksquare$

This corollary itself has several important consequences. Recall that a bipartite graph is just another word for a graph with a proper coloring with $2$ colors. Thus if every finite subgraph of $G$ is bipartite, then $G$ is bipartite. Next recall the major theorem that every finite planar graph has a proper coloring with $4$ colors. Thus every planar graph (finite or infinite) has a proper coloring with $4$ colors.


### 2. More propositional logic, introductory set theory

In the previous section we introduced the propositional compactness theorem, and we saw its power with some key applications. We are now ready to prove the compactness theorem.

For convenience, let's say that a set $\Sigma$ of well-formed formulas is *finitely consistent* if every finite subset of $\Sigma$ is consistent. We can restate the compactness theorem in these terms:

**Theorem** (Compactness theorem, version II). Let $\Sigma$ be a set of well-formed formulas. If $\Sigma$ is finitely consistent, then $\Sigma$ is consistent.

*Proof*: Let $\alpha_1$ be any well-formed formula. Then at least one of $\Sigma\cup\lbrace\alpha_1\rbrace$ or $\Sigma\cup\lbrace\neg\alpha_1\rbrace$ is finitely consistent. We invite the reader to verify this claim.

We let $\Sigma_1$ be either $\Sigma\cup\lbrace\alpha_1\rbrace$ or $\Sigma\cup\lbrace\neg\alpha_1\rbrace$, whichever is finitely consistent. If both are finitely consistent, then we may choose either one; for definiteness we pick the first by default.

Now let $\alpha_n$ be an enumeration of all well-formed formulas. Assuming $\Sigma_n$ has been defined, we let $\Sigma_{n+1}$ be either $\Sigma_n\cup\lbrace\alpha_{n+1}\rbrace$ or $\Sigma_n\cup\lbrace\neg\alpha_{n+1}\rbrace$, whichever is finitely consistent. (With the same understanding as above.)

Finally let $\Sigma_\infty=\bigcup_n\Sigma_n$. We invite the reader to confirm that $\Sigma_\infty$ is finitely consistent. Moreover, $\Sigma_\infty$ has the property that for any well-formed formula $\alpha$, either $\alpha\in\Sigma_\infty$ or $\neg\alpha\in\Sigma_\infty$, and not both.

We now define a truth assignment $v$ by $v(P_n)=T$ iff $P_n\in\Sigma_\infty$. In other words we have $v\models P_n$ iff $P_n\in\Sigma_\infty$. We claim that for *any* well-formed formula $\alpha$, $v\models\alpha$ if and only if $\alpha\in\Sigma_\infty$.

To prove this claim, we use induction on the recursive construction of $\alpha$. The base case $\alpha=P_n$ is done. Next if $\alpha=\beta\wedge\gamma$, and the result is true for $\beta$ and $\gamma$, we have:

$$\begin{aligned}
  v\models\alpha
  \iff&v\models\beta\text{ and }v\models\gamma\\
  \iff&\beta\in\Sigma_\infty\text{ and }\gamma\in\Sigma_\infty\\
  \iff&\beta\wedge\gamma\in\Sigma_\infty\\
  \iff&\alpha\in\Sigma_\infty
\end{aligned}$$

The third equivalence is a little bit subtle. If $\beta\in\Sigma_\infty$ and $\gamma\in\Sigma_\infty$ then we couldn't have $\neg(\beta\wedge\gamma)\in\Sigma_\infty$ because that wouldn't be finitely consistent. Since $\Sigma_\infty$ contains every formula or its negation, we must have $\beta\wedge\gamma\in\Sigma_\infty$. Conversely if $\beta\wedge\gamma\in\Sigma_\infty$, then we couldn't have $\neg\beta\in\Sigma_\infty$, so we must have $\beta\in\Sigma_\infty$, and similarly for $\gamma$.

We invite the reader to confirm that a similar procedure works for the rest of the connectives $\neg,\vee,\rightarrow,\leftrightarrow$. It follows that $v\models\Sigma_\infty$ and so $\Sigma_\infty$ is consistent, and so $\Sigma$ is consistent. $\blacksquare$

We should acknowledge that we have only proved the compactness theorem when there is a *countable* set of propositional variable symbols $P_1,P_2,\ldots$. The compactness theorem remains true when there is an uncountable set of propositional variable symbols. This statement is stronger, and some of the steps of the proof will be different.

#### Deductions, completeness

The concept of $\Sigma\models\alpha$ is a kind of implication, that is, we understand it to mean that if the formulas in $\Sigma$ are taken as true, then $\alpha$ is true. But the "proof" of $\alpha$ is unenlightening: run through every possible truth assignment $v$, check whether $v$ satisfies each of the well-formed formulas in $\Sigma$, and if so, check whether $v$ satisfies $\alpha$.

How can we show that $\Sigma$ implies $\alpha$ using logical reasoning? The answer is with a *deduction*, which is a sequence of steps, together with justification that each step follows from the previous ones. 

**Definition** Let $\alpha,\beta$ be well-formed formulas. *Modus ponens* is the deductive rule that says, if $\alpha$ is true, and $\alpha\rightarrow\beta$ is true, then $\beta$ is true.

We leave it to the reader to verify that modus ponens is semantically correct, that is, $\set{\alpha,\alpha\rightarrow\beta}\models\beta$. This exercise should also help shed some light on why we defined the truth table for $\rightarrow$ the way we did.

**Definition** Let $\Sigma$ be a set of well-formed formulas, and let $\alpha$ be a well-formed formula. We define $\Sigma\vdash\alpha$, read "$\Sigma$ syntactically implies $\alpha$", if there exists a sequence of well-formed formulas $\alpha_1,\ldots,\alpha_n$ such that $\alpha_n=\alpha$, and for every $i\leq n$ at least one of the following is true:

> (a) $\alpha_i$ is a hypothesis, that is, an element of $\Sigma$  
(b) $\alpha_i$ is a tautology  
(c) $\alpha_i$ follows from two of the previous formulas in $\alpha_1,\ldots,\alpha_{i-1}$ by modus ponens

In other words, a deduction is a very simple kind of proof that the hypotheses $\Sigma$ imply the conclusion $\alpha$. While $\Sigma\models\alpha$ must be verified abstractly using truth tables, $\Sigma\vdash\alpha$ may be verified by checking the steps. The deduction includes its own reasoning.

We remark that it is excessive to allow *all* tautologies to be included in part (b) of the definition. Those who study deductions typically include only tautologies from a selected list of approved templates. For example, you can imagine including $\neg(\neg\alpha)\leftrightarrow\alpha$, $(\alpha\wedge\beta)\rightarrow\alpha$, and so on. It is also possible to allow only a few tautologies in (b), and instead allow a wider variety of deductive rules in (c).

Since studying propositional logic is not our primary goal, we will stick with the simple definition (a)–(c) above in order to showcase a few key results. We invite the interested reader to look up other deductive systems such as natural deduction.

**Example** Let $\Sigma=\set{(\neg S)\vee R, R\rightarrow P, S}$ and let $\alpha=P$. We show that $\Sigma\vdash\alpha$ using the following deduction:

> 1. $(\neg S)\vee R$ — (hypothesis)
> 2. $((\neg S)\vee R)\rightarrow (S\rightarrow R)$ — (tautology)
> 3. $S\to R$ — (modus ponens)
> 4. $S$ — (hypothesis)
> 5. $R$ — (modus ponens)
> 6. $R\rightarrow P$ — (hypothesis)
> 7. $P$ — (modus ponens)

We have now introduced two distinct ways of understanding logical consequence, semantic implication $\Sigma\models\alpha$ and syntactic implication $\Sigma\vdash\alpha$. We should naturally try to understand how the two are connected, and in fact we will see that the two are equivalent. What's provable is true, and what's true is provable.

**Theorem** (Soundness and completeness theorems) Let $\Sigma$ be a set of well-formed formulas and $\alpha$ a well-formed formula. Then $\Sigma\models\alpha$ if and only if $\Sigma\vdash\alpha$. 

*Proof*: The soundness portion says that if $\Sigma\vdash\alpha$ then $\Sigma\models\alpha$, that is, deductions are valid or *sound*. This is due to the fact that every step in a deduction is valid. The steps of the form (a) and (b) are evidently valid, and the reader should have already checked that modus ponens (c) is valid. The result follows using induction along the length of the deduction.

The completeness portion says that if $\Sigma\models\alpha$ then $\Sigma\vdash\alpha$, that is, the deductions witness all the semantic implications and so are *complete*. To accomplish this, we first note that if $\Sigma\models\alpha$ then by the compactness theorem there exists a finite subset $\Sigma_0\subset\Sigma$ such that $\Sigma_0\models\alpha$.

Since $\Sigma_0$ is finite, we may enumerate now the well-formed formulas in $\Sigma_0$ as $\sigma_1,\ldots,\sigma_n$. We leave it to the reader to show there is a deduction from $\Sigma_0$ of the well-formed formula $\sigma_1\wedge\cdots\wedge\sigma_n$ (insert brackets appropriately). Furthermore, it follows from $\Sigma_0\models\alpha$ that $(\sigma_1\wedge\cdots\wedge\sigma_n)\rightarrow\alpha$ is a tautology. The last two claims plus modus ponens show that $\Sigma_0\vdash\alpha$, and therefore that $\Sigma\vdash\alpha$. $\blacksquare$

We see from the proof above that the compactness theorem implies the completeness theorem. We invite the reader to prove that the reverse is also true. The key is that $\vdash$ automatically satisfies the compactness-like property: if $\Sigma\vdash\alpha$, then there exists a finite subset $\Sigma_0\subset\Sigma$ such that $\Sigma_0\vdash\alpha$. This is true because any deduction of $\alpha$ from $\Sigma$ has finitely many steps, and therefore may only use finitely many of the well-formed formulas in $\Sigma$.

#### Introductory set theory

In this subsection we take a short detour through set theory before returning to logic. The primary reason is that some elementary set theory will be used in our further studies of logic. Moreover, set theory is very beautiful in its own right, and relevant to many areas of mathematics including analysis and algebra.

Beginning informally, a *set* is a collection of mathematical objects which we call *elements*. When $x$ is an element of the set $A$, we write $x\in A$. For instance $\mathbb Q$ is a set whose elements are the rational numbers, so for instance $\frac35\in\mathbb Q$ and $\sqrt2\notin\mathbb Q$.

For finite sets we may use the notation $x=\set{a_1,\ldots,a_n}$ to abbreviate that $x$ is a set and $a_1,\ldots,a_n$ are its only elements. We sometimes extend this to large sets and infinite sets using $\ldots$ notation, which means to continue a clear pattern. So for example $\mathbb N=\set{0,1,2,\ldots}$. We may also use the *set-builder* notation $A=\set{x:\text{some property of }x}$ to abbreviate that $A$ is the set of all elements $x$ that satisfy some property. For instance we may write $\mathbb N=\set{x:x\text{ is a natural number}}$.

The basic rule of sets is that $A=B$ if and only if for all $x$, we have $x\in A\iff x\in B$. For instance, if $A=\set{1,2,3}$ and $B=\set{3,2,2,1}$ then $A=B$. This distinguishes sets from other similar mathematical objects. For example, recall that $(a,b)$ denotes an *ordered pair* or *tuple*, and that $(a,b)=(c,d)$ iff $a=b$ and $c=d$. We will use ordered pairs, but in the next section we'll see that ordered pairs can be constructed using sets only.

It is permitted to build sets of sets, such as $A=\set{x:x\text{ is a set of natural numbers containing a prime}}$. However a "naive" approach to sets of sets can lead to paradoxes. For example, if we let $y=\set{x:x\notin x}$, then both $y\in y$ and $y\notin y$ lead to a contradiction. This is called **Russell's paradox**, and it is a set theory version of the liar paradox. In this section we will proceed without worrying about it, but in the next section we will be more careful.

We now introduce some fundamental notation and key constructions for sets. We assume the reader is already familiar with the following:

> * the subset relation $X\subset Y$
> * the boolean set operations $\cap$ and $\cup$
> * the set difference operation $A\smallsetminus B$
> * the symmetric difference operation $A\mathbin{\triangle}B$.
> * the power set operation $\mathcal P(A)$

In lectures, we will review each of these. Note that "complement" $\bar{A}$ is not an operation in pure set theory, because we are not working with a universal set in which to take the complement.

We next introduce products and relations.

<!-- **Definition** Given any two objects $a,b$, the *ordered pair* $(a,b)$ is defined to be the set $\set{\set{a},\set{a,b}}$. -->

<!-- We invite the reader to check that this construction "works" in the sense that two ordered pairs are equal if and only if their left and right components are equal. -->

**Definition** Let $A,B$ be sets. The *cartesian product* of $A$ and $B$ is defined as $A\times B=\set{(a,b):a\in A,\ b\in B}$.

For instance, $\mathbb R\times\mathbb R$ is the Cartesian plane, and $\mathbb Z\times\mathbb Z$ is the grid points of the Cartesian plane.

**Definition** Let $A,B$ be sets.

* A *binary relation* between $A$ and $B$ is any subset $R\subset A\times B$. We sometimes use infixe notation $aRb$ to denote that $(a,b)\in R$.
* The *domain* of $R$ is $\set{a\in A:(\exists b)(a,b)\in R}$
* The *range* of $R$ is $\set{b\in B:(\exists a)(a,b)\in R}$

For example, the $<$ relation on real numbers is a binary relation between $\mathbb R$ and itself. Formally, $<$ is the set of all pairs $(m,n)\in\mathbb R\times\mathbb R$ such that $m$ is less than $n$. Thus $<$ is "physically" a region in the plane.

Many important types of mathematical objects are binary relations. All of the following are binary relations: partial orders, linear orders, equivalence relations, combinatorial graphs, and so on. In lectures, we will review the definitions of these mathematical concepts.

Functions are also binary relations. In elementary mathematics, we often teach that a function is a formula or rule. But in formal mathematics, a function is "physically" its graph, which is the set of ordered pairs (input, output).

**Definition** Let $A$ and $B$ be sets.

* A *function* from $A$ to $B$ is a binary relation $f\subset A\times B$ with the property: for all $a\in A$ there exists a unique $b\in B$ such that $(a,b)\in f$.
* $f$ is *injective* or *one-to-one* if $(a,b),(a',b)\in f$ implies $a=a'$
* $f$ is *surjective onto* $B$ (or simply *surjective* when $B$ is clear from context) if the range of $f$ is equal to $B$.
* $f$ is *bijective* between $A$ and $B$ if it is injective and surjective onto $B$.

When $f$ is a function from $A$ to $B$ we may write $f\colon A\to B$, and when $(a,b)\in f$ we may write $f(a)=b$.

In lectures we will give some examples of functions, their graphs, and their properties.

**Definition** Let $A,B$ be sets. Then $B^A$ denotes the set of functions from $A$ to $B$.

We note that in other resources, the set $B^A$ may be written as ${}^AB$ or $\mathrm{Fun}(A,B)$ (because it is fun).

When the exponent set $A$ is finite, say it is of size $n$, we can think of $B^A$ as a generalisation of the Cartesian product to tuples of length $n$. In more detail, let the symbol $n$ stand for the set $\set{0,\ldots,n-1}$. Then $B^n$ consists of all functions $f\colon\set{0,\ldots,n-1}\to B$. Given such a function $f$, we can think of it as an ordered $n$-tuple $(f(0),\ldots,f(n-1))$.

**Definition** Let $X$ be a set. Then An $n$-ary *relation* on $X$ is a subset $R\subset X^n$.

For example, if $G$ is a group then it possesses a multiplication operation $g\cdot h$. We can think of $\cdot$ as a function $G\times G\to G$. We can also think of $\cdot$ as the ternary relation $R\subset G^3$ consisting of all triples $(g,h,j)\in R$ such that $g\cdot h=j$.

Our definitions have the funny effect that $X\times X$ and $X^2$ are not exactly the same object. However, we invite the reader to define an obvious bijection between these two sets, showing that we can identify them with each other without much worry.

#### Cardinality

Informally, cardinality means the size of a set. If $A$ is finite, then there exists a unique natural number $n$ such that $A$ has exactly $n$ elements, and we usually write $\vert A\vert=n$. But if $A$ is infinite, how should $\vert A\vert$ be defined? In naive set theory, we do not define $\vert A\vert$ itself, but instead we define how it works.

**Definition** Let $A,B$ be sets.

* We say $\vert A\vert\leq\vert B\vert$ if there exists an injective function from $A$ to $B$.
* We say $\vert A\vert=\vert B\vert$ if there exists a bijective function from $A$ to $B$.
* We say $\vert A\vert<\vert B\vert$ if $\vert A\vert\leq\vert B\vert$ and $\vert A\vert\neq\vert B\vert$.

The simple notion of bijective cardinality allows us to define countable and uncountable sets, something frequently used throughout mathematics.

**Definition** Let $A$ be an infinite set. We say $A$ is *countable* if $\vert A\vert=\vert\mathbb N\vert$. Otherwise we say $A$ is *uncountable*.

Sometimes, we accept finite sets as countable, but a better term to include both the finite sets and countable infinite sets would be "at most countable".

The set $\mathbb N$ is countable by definition, and it's not difficult to show that $\mathbb Z$ is countable too. It's a somewhat more interesting exercise to show that sets like $\mathbb N\times \mathbb N$ and $\mathbb Q$ are countable also. Are there any sets which are not countable?

**Theorem** (Cantor). For any set $X$, $\vert X\vert<\vert\mathcal P(X)\vert$.

*Proof*: We invite the reader to show that $\vert X\vert\leq\vert\mathcal P(X)\vert$, that is, there is an injective function from $X$ to $\mathcal P(X)$.

Next, given any function $F\colon X\to\mathcal P(X)$, we let $Y=\set{x\in X\mid x\notin F(x)}$. Then for all $x\in X$, if $F(x)=Y$, then both $x\in Y$ and $x\notin Y$ lead to a contradiction. Thus $F$ is not surjective. $\square$

Do you recognise the main idea in this proof? It's similar to the liar paradox and Russell's paradox. But instead of leading to a contradiction, it leads to new and larger infinities....

#### Another application of compactness

In combinatorics a tree is a special kind of combinatorial graph, one without cycles. In set theory we view trees slightly differently, with a distinguished root vertex on level $0$, labeled children on level $1$, and so on.

More formally, a tree $T$ is a set with a distinguished root vertex $r$ and a predecessor relation $\prec$ satisfying the properties: for all $t\neq r$ we have $r\prec t$, for all $t$ the set $\lbrace s\in T:s\prec t\rbrace$ is finite, and $\prec$ does not have any cycles. For any $t$, the *level* of $t$ is the number of elements of $\lbrace s\in T:s\prec t\rbrace$.

A *branch* through $T$ is a sequence of elements $t_n\in T$ such that $t_n$ is on level $n$, and for all $m<n$ we have $t_m\prec t_n$.

**Theorem** (Konig's lemma) Let $T$ be a tree such that every level of $T$ is nonempty and finite. Then there exists a branch through $T$.

We invite the reader to give an example of a tree $T$ such that every level of $T$ is nonempty but there are no branches through $T$.

Konig's lemma makes a good example of an application of the compactness theorem, so we provide such a proof here. On the other hand, it's not hard to give a direct proof, and we invite the reader to do so.

*Proof*: The key is that the existence of a branch can be encoded using well-formed formulas. For convenience we will use the propositional variable symbols $P_t$, where $t$ ranges over the elements of $T$. We then let $\Sigma$ consist of the following axioms:

> * $P_{t_1^n}\vee\cdots\vee P_{t_k^n}$ where $t_1^n,\ldots,t_k^n$ is the list of elements of $T$ of level $n$, for each $n$;
> * $\neg(P_{t_i^n}\wedge P_{t_j^n})$ where $t_1^n,\ldots,t_k^n$ is the list of elements of $T$ of level $n$, for each $n$ and each $i\neq j$;
> * $P_t\rightarrow P_s$ where $s,t\in T$ and $s\prec t$.

The reader should verify that there exists a truth assignment $v$ that satisfies $\Sigma$ if and only if there exists a branch through $T$.

We claim $\Sigma$ is finitely satisfiable. Let $\Sigma_0\subset\Sigma$ be a finite subset, and note that there exists a maximum level $n\in\mathbb N$ which is the length of an element appearing in the subscript of a propositional symbol in $\Sigma_0$. Since $T$ is infinite, $T$ certainly contains a partial branch up to level $n$, and this implies that $\Sigma_0$ is consistent.

Therefore by the compactness theorem, $\Sigma$ is consistent. This implies there exists a branch through $T$. $\blacksquare$

We remark that it is also the case that Konig's lemma may be used to show that the compactness theorem is true. Thus there is a sense in which the (countable) propositional compactness theorem is *equivalent* to Konig's lemma.


### 3. Axiomatic set theory and foundations

We have said informally that a set is a collection of mathematical objects which are its elements. But what is a set and what is an element, really? In this section we introduce *axiomatic set theory*, which tells us more formally where sets come from, what constructions are permitted, and thus helps us better understand what sets really are.

We then go on to show that set theory is in some sense a "theory of everything", meaning nearly all mathematical objects can be defined using sets. We have already seen this to some extent, for instance we showed that relations and functions may actually be defined as special kinds of sets. We can additionally construct mathematical objects of central importance such as number systems, metric spaces, measure spaces and so forth. The possibilities are endless, and by the end you will be able to imagine how to extend these constructions much further.

Lastly set theory is the key to studying the infinite. We will conclude the section with a brief introduction to ordinals.

#### Axiomatic set theory

The starting point for axiomatic set theory is the following big idea: *everything is a set*. We have so far seen many examples of sets of sets, that is, sets whose elements are sets themselves. Are there any other types of elements, are there any objects that aren't themselves sets? To a modern set theorist, Everything. Is. A. Set.

What is needed is therefore not a *definition* of set (everything is a set), but rather *axioms* about sets, which govern what sets may be constructed and how they behave. Historically it took some time and debate for mathematicians to agree on the list of axioms. Here we elaborate the axioms of *Zermelo Fraenkel Choice* set theory, or ZFC, which is now the official accepted list.

The following is the most basic axiom of ZFC, because it defines how sets "work".

**Axiom** (Extensionality) $x=y$ iff for all $z$, $z\in x\iff z\in y$.

The next several axioms of set theory are construction axioms, that is, axioms that tell us we can do certain operations or constructions using sets.

**Axiom** (Strong Pairing) If $a_1,\ldots,a_n$ are sets, then $\set{a_1,\ldots,a_n}$ is a set.

For one thing, the Strong Pairing axiom implies that there exists a set. This is because we can apply it in the case when $n=0$ to obtain the set $\lbrace\rbrace$. This is called the *empty set* and given the special symbol $\emptyset$.

We say that a set is *hereditarily finite* if it may be constructed using repeated applications of the Strong Pairing axiom and nothing else. We invite the reader to write out several dozen different hereditarily finite sets, and to make a diagram of how they are related to one another by the $\in$ relation. (For example, draw an upwards arrow from $x$ to $y$ whenever $x\in y$.)

Without any other axioms, the Strong Pairing axiom can't be used to construct an infinite set. In addition to being the theory of everything, set theory is meant to be the theory of infinity! Therefore we need the following axiom, which lets us construct our first example of an infinite set.

**Axiom** (Infinity) There exists a set HF consisting of all hereditarily finite sets.

Putting the last two axioms together, we may also construct our first example of a finite but not hereditarily finite set, namely, $\lbrace HF\rbrace$. However, the axioms so far do not help us construct any infinite sets other than HF.

In order to construct new sets, we would like an axiom which allows us to define sets using properties. In the previous section we introduced the informal set-builder notation $\set{x:\text{some property of }x}$. However it turns out this is *too* informal!

Indeed we cannot construct a set of the form $A=\set{x:x\notin x}$. If you haven't done it before, we invite you to check that the definition of $A$ implies both $A\in A$ and $A\notin A$ are false, which is a contradiction. This is known as *Russell's paradox*, and as we choose our axioms we must navigate around this issue.

While we can't expect to use general set-builder constructions, the following axiom states we can use *bounded* set-builder constructions, meaning set-builder constructions taking place inside a given set.

**Axiom** (Separation) If $A$ is a set and $P(x)$ is a property of sets $x$, then the set $\set{x\in A:P(x)\text{ is true}}$ exists.

The axiom is also sometimes called Specification or (restricted) Comprehension. In the next part, we will elaborate further on the exact nature of the properties $P(x)$ which may be used. For now, we will continue to be *somewhat* informal and use standard mathematical language to express these properties.

For instance we could let $E=\set{x\in HF:x\text{ has an even number of elements}}$. Then $E$ is a new infinite set which is a subset of HF.

The Separation axiom allows us to construct sets which are contained in a set we already have. What about constructing sets which are larger? One way to do this is the following.

**Axiom** (Power Set) If $A$ is a set then there exists a set $\mathcal P(A)$ called the *power set* of $x$ which consists of all subsets of $A$.

One familiar operation on sets that we haven't mentioned so far is the union $A\cup B$. Although they are powerful, surprisingly, the axioms we have listed so far do not allow us to construct unions.

**Axiom** (Union) If $\mathcal F$ is a set, then there exists a set $\bigcup\mathcal F$ called the *union* of $\mathcal F$, which consists of all $x$ such that $x\in F$ for some $F\in\mathcal F$.

In particular, if $A,B$ are sets we can construct $A\cup B$ by first using Pairing to construct $\set{A,B}$, and then using Union to construct $\bigcup\set{A,B}$, which is simply another way of writing $A\cup B$.

Of course we have introduced several operations on sets besides unions, including intersections $\cap$, set difference $\smallsetminus$, and symmetric difference $\triangle$. We invite the reader to verify that these constructions may be carried out using the axioms we have introduced, and do not require separate axioms.

There is one more construction axiom called the *Replacement* axiom, which we will not cover here. This axiom allows the construction of orderings of very long length and sets of very large cardinality.

There are several more axioms which are not explicit constructions like those above, but which instead help define the structure of the sets. The first of these is the *Choice* axiom or *AC*, which states that if $\mathcal F$ is a set of nonempty, pairwise disjoint sets, then there exists a set $C$ which contains exactly one element from each $F\in\mathcal F$.

AC is famously equivalent to a list of other nonconstructive statements which are widely used throughout mathematics: Zorn's lemma, every set can be well-ordered, every equivalence relation has a system of representatives, every vector space has a basis, and more. We will not cover all these equivalent statements here. Some authors refrain from using AC when it isn't necessary, but in these notes we will use AC.

The last axiom is the *Regularity* axiom, which states that there does not exist an infinitely descending $\in$-sequence. That is, there does not exist a sequence of sets $x_1,x_2,x_3,\ldots$ such that $x_{n+1}\in x_n$ for all $n$. This axiom ensures, among other things, that circular relationships such as $x\in x$ or $x\in y\in x$ are never true.

#### Foundations

We now proceed to use the axioms to show how many familiar objects in mathematics may in fact be encoded as sets.

Perhaps the simplest and most important objects are the natural numbers $0,1,2,\ldots$ or sometimes $1,2,\ldots$. Previously we have used the natural numbers informally, such as when we introduced the propositional variable symbols $P_1,P_2,\ldots$, or when we stated the Pairing axiom starting from given sets $a_1,\ldots,a_n$. But how are natural numbers defined?

The first answer is that we will actually *continue* to allow ourselves to use them informally and without definition. This is part of what's called *metatheory*, or a basis of reasoning so primitive that we never formalise it. Metatheory also includes concepts like "symbol" and "finite sequence of symbols", and is necessary to prevent an unending series of questions of the form, "And how is *that* defined?".

The second answer is that we will also construct the natural numbers using set theory. Thus the informal natural numbers in the metatheory will have formal analogs in set theory. This is necessary to allow us to progress forwards and construct the *set* of natural numbers, something not present in the metatheory.

The *von Neumann* natural numbers are constructed as follows:

* $0=\emptyset=\lbrace\rbrace$
* $1=\lbrace0\rbrace=\lbrace\lbrace\rbrace\rbrace$
* $2=\lbrace0,1\rbrace=\lbrace\lbrace\rbrace,\lbrace\lbrace\rbrace\rbrace\rbrace$
* $3=\lbrace0,1,2\rbrace=\lbrace\lbrace\rbrace,\lbrace\lbrace\rbrace\rbrace,\lbrace\lbrace\rbrace,\lbrace\lbrace\rbrace\rbrace\rbrace\rbrace$
* $\vdots$

In general, we recursively define:

* $n+1=n\cup\lbrace n\rbrace$

We have already used this idea when we introduced $X^n$. At that time we said that we were using $n$ as a symbol representing the set $\set{0,\ldots,n-1}$. We now see that this was not an abuse of notation nor a convenience, it is actually von Neumann's true definition.

From the above definition we see that natural numbers are all elements of HF.

**Definition** The set of von Neumann natural numbers $\mathbb N$ consists of all sets which can be constructed from the empty set and the operation $n\mapsto n\cup\{n\}$.

We remark that because the definition of von Neumann natural number is recursive, we have to be a little careful when we apply the Separation axiom to show $\mathbb N$ exists. In the exercises we introduce the *principle of recursion*, which follows from the axioms, and allows definitions such as the one above.

In order to continue defining number systems, it is necessary to define ordered pairs $(a,b)$. In the previous section we took ordered pairs as basic and used them to define relations and functions. Now that everything is a set, we will need ordered pairs to also be a set.

**Definition** The ordered pair $(a,b)$ is defined as the set $\{\{a\},\{a,b\}\}$.

We invite the reader to verify that with this definition, $(a,b)=(c,d)$ if and only if $a=c$ and $b=d$. This allows the construction of Cartesian products $A\times B$, binary relations, functions, powers $B^A$ and $B^n$, and $n$-ary relations, as we did in the previous section.

So far we have constructed the set $\mathbb N$, but not the number system $\mathbb N$, because we still need to define its arithmetic operations $+$ and $\times$. We can think of $+$ as a function from $\mathbb N\times\mathbb N\to\mathbb N$, or alternatively, as the set of ordered triples $(m,n,s)\in\mathbb N^3$ where $s$ is the sum of $m$ and $n$. It is again possible to construct $+$ using the principle of recursion. For instance, we can say that if $(m,n,s)\in\mathord{+}$ then $(m\cup\{m\},n,s\cup\{s\})\in\mathord{+}$ and $(m,n\cup\{n\},s\cup\{s\})\in\mathord{+}$. This is elaborated in the exercises. Once $+$ has been constructed, it is possible to construct $\times$ by a simple recursion as well.

Now that we have constructed the number system $\mathbb N$ with $+$ and $\times$, it is possible to construct further number systems.

**Definition** $\mathbb Q$ is the set of ordered triples $(i,m,n)$ in $2\times\mathbb N\times\mathbb N$ satisfying $n\neq0$ and $\mathrm{gcd}(m,n)=1$.

Of course, we think of $(0,m,n)$ as representing $\frac mn$ and $(1,m,n)$ as representing $-\frac mn$. (Or vice versa if you like.) Using several cases, it is an exercise to define $+$, $\times$, and $<$ on $\mathbb Q$. For instance $(0,m,n)\times(0,m',n')=$ the result of canceling common factors from $(0,mm',nn')$.

**Definition** $\mathbb Z$ is the set of all $(i,m,n)\in\mathbb Q$ satisfying $n=1$.

With these definitions, $\mathbb Z\subset\mathbb Q$ as one would expect, but unfortunately it is not technically the case that $\mathbb N\subset\mathbb Z$. We invite the reader to write a bijection from $\mathbb N$ to a corresponding subset of $\mathbb Z$, showing that we can think of $\mathbb N$ as a subset of $\mathbb Z$ if we wish.

So far, all the numbers we have constructed are elements of HF and the number systems are elements of $\mathcal P(HF)$. We are now ready to construct the real numbers. Each real number will be a subset of HF, so the set of real numbers itself will be an element of $\mathcal P(\mathcal P(HF))$.

**Definition** $\mathbb R$ is the set of *Dedekind cuts* of $\mathbb Q$. Here $C\subset\mathbb Q$ is a Dedekind cut if:

> * $C\neq\emptyset$, $\mathbb Q$
> * $C$ is closed downwards
> * $C$ has no last element

Once again, with these definitions $\mathbb Q$ is not officially a subset of $\mathbb R$, but using a bijection we can identify $\mathbb Q$ with a corresponding subset of $\mathbb R$. We may also use our definition of $+,\times,<$ on $\mathbb Q$ to define $+,\times,<$ on $\mathbb R$. For instance, we can define $C+C'=\set{q+q':q\in C,q'\in C'}$.

Having defined the real numbers, we can now continue to define nearly all familiar objects in mathematics.

**Definition**

* $\mathbb C$ is the set $\mathbb R\times\mathbb R$. Each ordered pair $(x,y)$ is interpreted as the complex number $x+iy$.
* $\mathbb R[x]$ is the set $\mathbb R^{<\mathbb N}$. Each sequence $a_0,\ldots,a_n$ is interpreted as the polynomial $a_0+a_1x+\cdots+a_nx^n$.
* $\mathbb R[[x]]$ is the set $\mathbb R^{\mathbb N}$. Each sequence $a_0,a_1,\ldots$ is interpreted as the formal power series $\sum a_nx^n$.
* $C(\mathbb R)$ is the subset of $\mathbb R^{\mathbb R}$ consisting of the functions which are continuous (use the $\epsilon,\delta$ definition!)
* $D(\mathbb R)$ is the subset of $\mathbb R^{\mathbb R}$ consisting of the functions which are differentiable (use the limit definition!)

In our constructions, we have made a few arbitrary decisions. In fact there are a wide variety of approaches to constructing the number systems. For instance it's possible to construct $\mathbb R$ using Cauchy sequences, or to construct $\mathbb C$ as the algebraic closure of $\mathbb R$. The key is to check that the construction satisfies the desired properties, and that any two such constructions are isomorphic.

Another area that can be formalised in set theory is logic itself. Indeed, we have said that mathematical logic is just another area of mathematics, so for set theory to be an appropriate foundation it should include logic too. Once again there is an initial portion of logic which can be carried out using the metatheory, but it will also be mirrored in the formal theory.

We begin by encoding the alphabet of propositional logic $P_1,P_2,\ldots$ and $\neg,\wedge,\vee,\rightarrow,\leftrightarrow$ as natural numbers. For example we can use even numbers $0,2,4,$ to represent propositional variable symbols $P_1,x_2,\ldots$, and odd numbers $1,3,5,7,9$ for the logical connectives. Next, we encode an expression as a finite sequence of natural numbers, or element of $\mathbb N^{<\mathbb N}$. The well-formed formulas correspond to a subset of $\mathbb N^{<\mathbb N}$ arising from our recursive definition. Finally, we encode a deduction using a sequence of logical expressions, and thus an element of $(\mathbb N^{<\mathbb N})^{<\mathbb N}$. Thus even a deduction is an element of HF!

#### Infinity

We close this section with a discussion of the infinite. Set theory is not only appropriate as a foundation of "real-world" mathematics like calculus and analysis. It is also appropriate as a foundation for the study of the infinite. The key is that the axiom of infinity not only opens the door to infinite sets like $\mathbb Q$ and $\mathbb R$, but also to infinite sets of much larger cardinality.

The starting observation is that we can extend the von Neumann natural numbers into transfinite counting numbers. Recalling that every von Neumann natural number is equal to the collection of numbers that came before it, we can continue the pattern by setting $\omega=\set{0,1,2,3,\ldots}$ (infinity?) and continuing with $\omega+1=\set{0,1,2,3,\ldots,\omega}$ (infinity plus one?). The resulting objects are called the *ordinal numbers*:

* $0$
* $1$
* $\vdots$
* $n$
* $\omega=\bigcup_{n\in\mathbb N}n$
* $\omega+1=\omega\bigcup\lbrace\omega\rbrace$
* $\omega+2=(\omega+1)\cup\lbrace\omega+1\rbrace$
* $\vdots$
* $\omega+\omega=\bigcup_{n\in\mathbb N}(\omega+n)$
* $\omega+\omega+1=(\omega+\omega)\cup\lbrace\omega+\omega\rbrace$
* $\vdots$

Each ordinal in the sequence falls into one of two types. The *successor* ordinals are those $\alpha$ of the form $\beta\cup\lbrace\beta\rbrace$ for some ordinal $\beta$. We sometimes use the notation $S(\beta)$ or $\beta+1$ for the set $\beta\cup\lbrace\beta\rbrace$ because it is the successor of $\beta$. The *limit* ordinals are those $\lambda$ which are not the successor of any ordinal, such as $\omega$ and $\omega+\omega$. Instead a limit ordinal $\lambda$ is the union of all ordinals that came before, that is, $\lambda=\bigcup\set{\beta:\beta<\lambda}$.

(This last equation is a fact and not a definition or construction. It isn't suitable as a definition because it is circular with $\lambda$ on both sides. To construct ordinals properly, somewhat more work is needed: an ordinal is a transitive set whose elements are linearly ordered by the $\in$ relation.)

With ordinals it is possible to count as far into the transfinite as we can imagine. It follows from the axioms (AC is necessary here) that every set $A$ can be enumerated using some ordinal $\alpha$ as the set of indices. That is, it is possible to write $A=\set{a_\beta:\beta<\alpha}$. When the set $A$ is countable, the ordinal $\alpha$ can simply be taken to be $\omega$. When $A$ is uncountable, a larger ordinal is needed. So for instance even though $\mathcal P(\mathbb N)$ is uncountable, there exists an ordinal $\alpha$ (also uncountable) such that $\mathcal P(\mathbb N)$ can be enumerated $\set{x_\beta:\beta<\alpha}$.

## Part II: First order logic and completeness

#### Introduction

The propositional logic we studied in the first part is a mathematical language that captures some portion of the reasoning that we do as mathematicians. It was enough reasoning to give meaningful applications including about graph colouring and Konig's lemma.

However the propositional language with its boolean connectives still leaves much of mathematical reasoning out. For example it is hard to imagine capturing real analysis, abstract algebra, set theory, and so on using propositional logic alone.

The key concepts that we still need are the *quantifiers* "for all" and "there exists". For example, the definition of limit begins "for all $\epsilon$...". Similarly the axiom of Infinity begins "there exists a set HF such that...". 

In this part we introduce and elaborate on first order logic, which is logic with boolean connectives and quantifiers. The term "first order" means the quantifiers range over elements of a given universe. We will not study "second order" logic, but in case you're curious it means the quantifiers may range over sets and functions as well.

We will see that first order logic is powerful enough to express nearly all mathematical concepts. But it strikes a balance, because it is also simple enough that we can reason and prove theorems about it.

### 4. First order syntax, models

At the start of the course section we introduced syntax suitable for propositional logic. In this section we will expand the syntax for first order logic. This time there are more kinds of symbols, so we will begin with a very general approach.

**Definition** 

* An *alphabet* is a collection of symbols.
* An *expression* in the alphabet $A$ is a finite sequence of symbols from $A$.

Our intension is to let the alphabet include logical symbols as before, in addition to operation symbols (relations or functions) such as $+$, $\times$, and $<$.

In mathematics there are several notations for expressing an operation with one or more inputs. In *prefix* notation, the operation goes first, for instance $\neg P$, $f(x)$, $-3$. In *infix* notation, the operation goes in the middle, for instance $P\rightarrow Q$, $x+y$, $x>y$. In *postfix* notation the operation goes at the end, for instance $n!$, $f'$, $x^\ast$. (There are of course other notations such as $\bar x$.)

To avoid difficulties caused by brackets, we officially adopt prefix notation for everything. For instance we can write $P\rightarrow (Q\rightarrow R)$ without brackets as $\mathord{\rightarrow}P\mathord{\rightarrow}QR$. And we can write $(P\rightarrow Q)\rightarrow R$ without brackets as $\mathord{\rightarrow}\mathord{\rightarrow}PQR$.

We will also do this with operations and relations. For example, $n!+n>5$ will be written $\mathord{>}\mathord{+}!nn5$. It is worth spending a minute think about this!

While prefix expressions are the official language, we will often *write* infix expressions for readability, with the understanding that they can in principle be converted to prefix when necessary (such as in algorithms or proofs about expressions).

In order to interpret prefix expressions, a person would need to know that the factorial operation $!$ takes just one input, while $>$ and $+$ each take two inputs. The number of inputs for a given symbol is called its *arity*. The next definition incorporates arity into our language.

**Definition** A *lexicon* consists of an alphabet $A$ together with an arity function $a\colon A\to\mathbb N$.

For example, a lexicon for expressing polynomials with coefficients $1$–$4$ consists of alphabet $\set{1,2,3,4,x,+,\cdot}$ with arity function $a(1),\ldots,a(4),a(x)=0$ and $a(+)=a(\cdot)=2$. Then the expression $\mathord{+}\mathord{\cdot}3\mathord{\cdot}xx\mathord{+}\mathord{\cdot}2x1$ is one way to represent the polynomial $3x^2+2x+1$. (There are several other representations which are equivalent because of associativity and commutativity.)

**Definition** An expression is *well-formed* if it is of the form $s\tau_1\cdots\tau_n$ where $a(s)=n$ and $\tau_1,\ldots,\tau_n$ are well-formed expressions.

**Example** In lectures we will give examples of will-formed and non well-formed expressions. One example is the expression above, which begins with $s=\mathord{+}$ and is followed by $\tau_1=\mathord{\cdot}3\mathord{\cdot}xx$ and $\tau_2=\mathord{+}\mathord{\cdot}2x1$. Each of these may then be further broken down in a tree-like fashion. The expression $\mathord{+}\mathord{\cdot}xx$ is not well-formed.

Considering the example $\mathord{+}\mathord{\cdot}3\mathord{\cdot}xx\mathord{+}\mathord{\cdot}2x1$, it is natural to ask, can this string of symbols be read in two different ways? We know the first $+$ symbol should be followed by two arguments, but is there only one way to break the rest of the expression up into two arguments? This is a subtle but important question, and the next theorem tells us the answer is Yes.

**Theorem** (Unique readability) Let $\alpha$ be a well-formed expression.

1. No proper initial segment of $\alpha$ is well-formed.
2. If $\alpha$ starts with the symbol $s$, and $s$ is of arity $n$, then there exist unique well-formed expressions $\tau_1,\ldots,\tau_n$ such that $\alpha=s\tau_1\cdots\tau_n$.

*Proof*: Assume (1) and (2) are true for all expressions which are shorter than $\alpha$. By definition of well-formed, there exist well-formed $\tau_i$ such that $\alpha=s\tau_1\cdots\tau_n$. Let $\alpha'$ be a well-formed initial segment of $\alpha$ (not necessarily proper), and let $\tau'_1,\ldots\tau'_n$ be well-formed such that $\alpha'=s\tau'_1\cdots\tau'_n$. Then $\tau_1=\tau'_1$ since otherwise one would be an initial segment of the other, contradicting the inductive hypothesis. Similarly we can argue $\tau_i=\tau'_i$ for all $i$. Thus $\alpha'=\alpha$ and the $\tau_i$ are unique, establishing both (1) and (2). $\blacksquare$

**Corollary** If $\alpha$ is well-formed, then every symbol of $\alpha$ is the beginning of a unique well-formed subexpression. We call this subexpression the *scope* of the occurrence of the symbol.

*Proof*: Assume the theorem is true for expressions shorter than $\alpha$. By the previous theorem, the first symbol of $\alpha$ has scope $\alpha$. Any other symbol of $\alpha$ appears in some $\tau_i$. Since $\tau_i$ is shorter than $\alpha$, we can apply the inductive hypothesis. $\blacksquare$

In lectures, we will give examples of the scope of several symbols in an expression.

#### First order syntax

We now apply our knowledge of syntax to first order logic. The *basic lexicon* of first order logic consists of the alphabet $A=\set{\neg,\wedge,\vee,\rightarrow,\leftrightarrow,\forall,\exists,=}\cup\set{x_n:n\in\omega}$. The arity of the symbols are defined by $a(x_i)=0$, $a(\neg)=1$, and all the rest have arity $2$.

In a given context, we will extend the lexicon to include additional function and relation symbols with given arity. The most important examples include $+,\cdot,<,\in$ and so forth.

**Definition** A *signature* $\mathcal L$ of first order logic consists of a set of function symbols $\lbrace f_i\rbrace$, a set of relation symbols $\set{R_j}$, and the arities $a(f_i)$ and $a(R_j)$ for all $i,j$.

Given a signature $\mathcal L$, the corresponding *first order lexicon* consists of $\mathcal L$ together with the basic lexicon described above. A first order lexicon is sometimes also called a *language*.

For example, if we are studying group theory then our signature should include a $\cdot$ symbol of arity $2$, if we are studying order theory then our signature should include a $<$ symbol of arity $2$, etc.

With the lexicon established, we naturally wish to focus on just the well-formed expressions in that lexicon, and assign meaning to these well-formed expressions. Unfortunately this is still not always possible. To see this, consider the well-formed expression $+x\forall yz$, which in infix notation translates to $x+(\forall yz)$. Although this is meaningless, you may check that it uses each symbol's arity correctly. (Contrast this with the simpler situation in propositional logic.)

**Definition** Let $\mathcal L=(\lbrace f_i\rbrace,\lbrace R_j\rbrace)$ be a signature of first order logic.

* The *terms* of $\mathcal L$ are the well-formed expressions in the lexicon consisting of just the symbols $f_i$ and $x_n$.
* The *atomic formulas* of $\mathcal L$ are the expressions of the form:  
(1) $R\tau_1\cdots\tau_n$, where $R$ is an $n$-ary relation symbol and $\tau_i$ are terms;  
(2) $\mathord{=}\tau_1\tau_2$ where $\tau_i$ are terms.
* The *well-formed formulas* of $\mathcal L$ are the expressions of the form:  
(1) an atomic formula;  
(2) $\neg\phi$, $\wedge\phi\psi$, $\vee\phi\psi$, $\mathord{\rightarrow}\phi\psi$, or $\mathord{\leftrightarrow}\phi\psi$, where $\phi,\psi$ are well-formed formulas;  
(3) $\forall x\phi$ or $\exists x\phi$ where $x$ is a variable and $\phi$ is a well-formed formula.

Like the definition of well-formed expression, this definition is recursive. The recursive rules serve to place further limitations on precisely which expressions are legal. Our goal is to show that we can assign meaning to the well-formed formulas.

**Example** In lectures we will give several examples of terms, atomic formulas, and more general well-formed formulas. One example would be $\forall x\forall y\mathord{\wedge}\mathord{=}\mathord{+}\mathord{+}xy\mathord{\cdot}\mathord{\cdot} zzw\mathord{\cdot}3x\mathord{>}\mathord{\cdot}xy\mathord{\cdot}xz$, which in infix translates to $(\forall x)(\forall y)(((x+y)+z^2w=3x)\wedge(xy>xz))$. We will analyse which parts are terms, atomic formulas, and well-formed formulas.

In well-formed formulas, as in mathematical statements generally, some of the variables act as parameters while others act as dummy variables. For example consider the statement $(\forall x) x^2\geq y$. This statement is true if $y=0$ and false if $y=1$. But we wouldn't ask what $x$ is, it's just a dummy variable because it's bound by a quantifier.

**Definition** Let $\phi$ be a well-formed formula.

* An occurrence of $x$ in $\phi$ is said to be *bound* if it lies inside the scope of a $\forall x$ or $\exists x$, and *free* otherwise.
* $\phi$ is called a *sentence* if none of the occurrences of variables in $\phi$ are free.

The sentences are the well-formed formulas for which we can conceivably assign a truth value. But as the next examples show, some further context is still needed.

**Example** Consider the (standard infix) sentence $(\exists y)(\forall x)x\leq y$. This sentence is false of real numbers but true of the unit interval $[0,1]$. The sentence says something like, "the universe as it is ordered has an upper bound". But what is the universe, and what is its ordering?

**Example** Consider the (standard infix) sentence $(\forall x)x\geq0\rightarrow(\exists y)y^2=x$. This is true of real numbers but false of rational numbers. This example says "every element of the universe has a square root", but what is the universe and what is a square number?

In order to decide the truth value of a sentence, we still need to know the context of the variables and the behavior of the function and relation symbols in the signature. This package of information is called a *structure* or *model*. A structure is a special type of set which forms one possible universe for sentences in a given signature.

**Definition** Let $\mathcal L$ be a signature of first order logic. An *$\mathcal L$-structure* $\mathcal A$ consists of:

* A nonempty set $A$, the *domain* or *universe* of the structure
* For each $n$-ary function symbol $f$ a function $f^{\mathcal A}\colon A^n\to A$
* For each $n$-ary relation symbol $R$ a relation $R^{\mathcal A}\subset A^n$
* For each $0$-ary function symbol $c$ an element $c^{\mathcal A}\in A$
* For each $0$-ary relation symbol $P$ a truth value $P^{\mathcal A}\in\set{T,F}$

Note that the $0$-ary function symbols are called *constant symbols*, and the $0$-ary relation symbols are called *proposition symbols*.

**Example** Let $\mathcal L=\lbrace<\rbrace$ be the signature with one binary relation symbol. Then the rational ordering $(\mathbb Q;<)$ is an $\mathcal L$-structure.

**Example** Let $\mathcal L=\lbrace\cdot\rbrace$ be the signature with one binary function symbol. Then any group $(G;\cdot^G)$, where $G$ is a set and $\cdot^G$ is the group operation, is an $\mathcal L$-structure.

**Example** Let $\mathcal L=\set{0,1,+,\cdot,<}$ be the signature with two constant symbols, two binary function symbols, and one binary relation symbol. Then the real ordered field $(\mathbb R;0,1,+,\cdot,<)$ is an $\mathcal L$-structure.

If $\mathcal L$ is a signature, $\alpha$ is an $\mathcal L$-sentence, and $\mathcal A$ is an $\mathcal L$-structure, we can decide whether $\alpha$ is true or false in $\mathcal A$. Thus structures play the same role in first order logic that truth assignments played in propositional logic. We will even use the same symbol $\mathcal A\models\alpha$ when $\alpha$ is true in $\mathcal A$.

The formal definition of $\models$ is somewhat involved, but it will work the way you might expect. For example, returning to the example sentence $\alpha$ defined by $(\forall x)x\geq0\rightarrow(\exists y)y\cdot y=x$, we will have that $(\mathbb R;+,\cdot,0,1)\models\alpha$ and $(\mathbb Q;+,\cdot,0,1)\not\models\alpha$.

### 5. First order semantics, deductions

In this section we will formally define the satisfaction relation $\mathcal A\models\sigma$ for an $\mathcal L$-structure $\mathcal A$ and a sentence $\sigma$. The definition will be done by induction on the subformulas of the sentence $\sigma$. Unfortunately the subformulas of $\sigma$ will not necessarily be sentences! So we will need to address $\mathcal A\models\phi$ in some way even when $\phi$ has free variables.

To get an idea of how this should work, let $\mathcal A$ be the structure $(\mathbb N;+,\cdot,0,1)$ and let $\phi$ be the formula $x^2<10$. We shouldn't define $\mathcal A\models\phi$ to be true or false, because it should depend on the unknown and unquantified value of $x$. We instead define satisfaction with substitutions $\mathcal A\models\phi(a)$, for any $a\in A$. So for instance it should be true that $\mathcal A\models\phi(3)$, and $\mathcal A\not\models\phi(4)$.

To begin this formally, we first introduce notation for evaluating the terms with substitutions. If $\tau$ is a term whose variables are among $x_1,\ldots,x_n$, we will sometimes write $\tau$ as $\tau(x_1,\ldots,x_n)$. When the list of variables is clear, for brevity we may write $\tau$ as $\tau(\bar x)$. Here we are not adding brackets to our language, but instead using them informally to identify the names of the variables in $\tau$. If $\mathcal A$ is an $\mathcal L$-structure, a tuple of elements $(a_1,\ldots,a_n)\in A^n$ may be denoted $\bar a$.

**Definition** Let $\mathcal L$ be a signature of first order logic and $\mathcal A$ be an $\mathcal L$-structure. Let $\tau(\bar x)$ be a term and let $\bar a\in A^n$. Then:

* If $\tau(\bar x)$ is a variable $x_i$, define $\tau^{\mathcal A}(\bar a)=a_i$
* If $\tau(\bar x)$ is a constant symbol $c$, define $\tau^{\mathcal A}(\bar a)=c^{\mathcal A}$
* If $\tau=f\tau_1,\ldots,\tau_n$ where $\tau_i$ are terms, define $\tau^{\mathcal A}(\bar a)=f^{\mathcal A}(\tau_1^{\mathcal A}(\bar a),\ldots,\tau_n^{\mathcal A}(\bar a))$.

**Example** Let $\mathcal A$ be the model $(\mathbb N,+,\cdot,0,1)$ and let $\tau(x,y)$ be the term $x\cdot y$. Then:

$$\begin{aligned}
  \tau^{\mathcal A}(3,4)
  &=(x\cdot y)^{\mathcal A}(3,4)\\
  &=x^{\mathcal A}(3,4)\cdot y^{\mathcal A}(3,4)\\
  &=3\cdot 4\\
  &=12
\end{aligned}$$

When $\phi$ is a formula whose variables are among $x_1,\ldots,x_n$, we may write $\phi$ as $\phi(x_1,\ldots,x_n)$. Again we may also write $\phi(\bar x)$ for brevity. We next define satisfaction with substitutions for atomic formulas.

**Definition** Let $\mathcal L$ be a signature of first order logic and $\mathcal A$ be an $\mathcal L$-structure. Let $\phi(\bar x)$ be an atomic formula and let $\bar a\in A^n$. Then:

* If $\phi$ is $\mathord{=}\tau_1\tau_2$ then let $\mathcal A\models\phi(\bar a)$ if and only if $\tau_1^{\mathcal A}(\bar a)=\tau_2^{\mathcal A}(\bar a)$.
* If $\phi$ is $P$ (a relation symbol of arity $0$), then let $\mathcal A\models\phi(\bar a)$ if and only if $P^{\mathcal A}=T$.
* If $\phi$ is $R\tau_1\cdots\tau_n$, then $\mathcal A\models\phi(\bar a)$ if and only if $(\tau_1^{\mathcal A}(\bar a),\ldots,\tau_n^{\mathcal A}(\bar a))\in R^{\mathcal A}$.

Note that in this definition the equality relation is treated specially. This guarantees that the equality relation always represents true equality, and not some alternative model-defined notion of equality.

We finally define satisfaction for general formulas.

**Definition** Let $\mathcal L$ be a signature of first order logic and $\mathcal A$ be an $\mathcal L$-structure. Let $\phi(\bar x)$ be a well-formed formula and let $\bar a\in A^n$. Then:

* If $\phi$ is $\neg\alpha$, then let $\mathcal A\models\phi(\bar a)$ if and only if $\mathcal A\not\models\alpha(\bar a)$
* If $\phi$ is $\alpha\wedge\beta$, then let $\mathcal A\models\phi(\bar a)$ if and only if $\mathcal A\models\alpha(\bar a)$ and $\mathcal A\models\beta(\bar a)$
* Similarly, use the truth tables for $\vee,\to,\leftrightarrow$
* If $\phi$ is $\exists x_{n+1}\alpha$, then let $\mathcal A\models\phi(\bar a)$ if and only if there is some $b\in A$ such that $\mathcal A\models\alpha(\bar a,b)$
* If $\phi$ is $\forall x_{n+1}\alpha$, then let $\mathcal A\models\phi(\bar a)$ if and only if for all $b\in A$ we have $\mathcal A\models\alpha(\bar a,b)$

Special note must be taken if the formula quantifies over one of the variables being substituted: $\exists x_i$. In this case the $b$ should *replace* $a_i$.

Observe that if $\sigma$ is a sentence, we do not need to start with any substitutions and can simply ask whether $\mathcal A\models\sigma$ or $\mathcal A\not\models\sigma$. Substitutions will only begin as we work through the quantifiers.

**Example** Let $\mathcal A$ be the structure $(\mathbb Q;<)$ and let $\sigma$ be the sentence $(\forall x)(\forall y)(\exists z)x<y\rightarrow x<z<y$. We begin by letting $\phi(x,y,z)$ be the subformula $x<y\rightarrow x<z<y$. Then the definition of satisfaction gives that $\mathcal A\models\sigma$ if and only if for all $a\in\mathbb Q$ and for all $b\in\mathbb Q$ we have that there exists $c\in\mathbb Q$ such that $\mathcal A\models\phi(a,b,c)$. The definition further implies that this will be true if and only if for all $a\in\mathbb Q$ and for all $b\in\mathbb Q$ there exists $c\in\mathbb Q$ such that if $a<b$ then $a<c<b$. Finally, this is true since given $a,b$ we can always take $c$ to be $(a+b)/2$.

We often apply the satisfaction relation to a set of sentences.

**Definition** If $\mathcal L$ is a signature of first order logic, then an *$\mathcal L$-theory* is any set of $\mathcal L$-sentences.

**Example** (Group theory) Let $\mathcal L$ consist of one binary function symbol $\cdot$, and let $T$ consist of the following two sentences:

> * $(\forall x)(\forall y)(\forall z)(x\cdot y)\cdot z=x\cdot(y\cdot z)$
> * $(\exists u)(\forall x)x\cdot u=x\wedge u\cdot x=x\wedge(\exists y)x\cdot y=u$

**Example** (The theory of linear orders) Let $\mathcal L$ consist of one binary relation symbol $<$, and let $T$ consist of the following sentences:

> * $(\forall x)x\not<x$
> * $(\forall x)(\forall y)x<y\rightarrow y\not<x$
> * $(\forall x)(\forall y)x=y\vee x<y\vee y<x$
> * $(\forall x)(\forall y)(\forall z)x<y\wedge y<z\rightarrow x<z$

**Example** (Peano arithmetic) Let $\mathcal L$ consist of binary function symbols $+,\cdot$, binary relation symbol $<$, and constant symbols $0,1$. Let $T$ consist of the usual arithmetic axioms such as commutativity, associativity, distributivity, identity, and so on, together with the *induction scheme*:

* For any well-formed formula $\phi(x)$ with free variable $x$, the following is an axiom: $(\phi(0)\wedge((\forall x)\phi(x)\to\phi(x+1)))\to(\forall x)\phi(x)$.

Note that Peano arithmetic is an infinite theory, because the induction scheme includes a separate axiom for every well-formed formula $\phi(x)$.

**Example** (Set theory) Let $\mathcal L$ consist of one binary relation symbol $\in$. Let $T$ consist of the axioms of set theory described in Section 3. Then $T$ is what we mean when we talk about ZFC. Note that the Separation axiom is a scheme, just like the induction axiom in Peano arithmetic.

**Definition** Let $T$ be an $\mathcal L$-theory and let $\mathcal A$ be an $\mathcal L$-structure. We say $\mathcal A$ *satisfies* $T$, written $\mathcal A\models T$, if for every $\sigma\in T$ we have $\mathcal A\models\sigma$. (We also say that $\mathcal A$ *models* $T$ or $\mathcal A$ is a model of $T$.)

For example if $T$ is the theory of groups, the models of $T$ are the groups. If $T$ is the theory of linear orders, the models of $T$ are the linear orders. If $T$ is ZFC, the models of $T$ are the possible universes of set theory. This fulfills the notion that model theory provides the universes where a given collection of axioms is true. 

With the concept of first order satisfaction in hand, we can now define several key semantic notions:

**Definition**

* A sentence $\sigma$ is *semantically valid* if for every structure $\mathcal A$ we have $\mathcal A\models\sigma$.
* A theory $T$ *semantically implies* a sentence $\sigma$ if for every structure $\mathcal A$ we have $\mathcal A\models T$ implies $\mathcal A\models\sigma$.
* A theory $T$ is *semantically consistent* if there exists a structure $\mathcal A$ such that $\mathcal A\models T$ (a *model* of $T$).

In propositional logic we defined tautologies, which are analogous to valid sentences. In fact, they are a special case. If $\alpha$ is a propositional tautology in $n$ propositional variables, then we can make a signature $\mathcal L=\lbrace P_1,\ldots,P_n\rbrace$ where for all $n$, $P_n$ is a relation symbol of arity $0$. Then $\alpha$ is equally a sentence of first order logic, and it is clearly valid.

More generally, we can start with a propositional tautology $\alpha$, and replace each propositional variable symbol with any first order sentence, and the result will be a semantically valid sentence. For example $((\forall x)(\forall y)x^2<y)\vee\neg((\forall x)(\forall y)x^2<y)$ is a valid sentence because it is of the *form* $P\vee\neg P$.

There are also sentences which are semantically valid in a genuinely first order way, that is, they do not arise from propositional tautologies with sentences plugged in. For example, all of the following are semantically valid: $(\forall x)x=x$; $((\forall x)R(x))\to\neg(\exists x)\neg R(x)$; $((\forall x)\phi(x))\to\phi(\tau)$.

We next give an example of semantic implication. Let $T$ be the theory of groups, and let $\sigma$ be the sentence $(\forall x)(\forall y)(\forall z)xy=xz\rightarrow y=z$. We can recognise $\sigma$ as something that is true in every group. Therefore $T\models\sigma$.

Finally we give examples of consistent and inconsistent theories. The theory of groups is consistent, because we can construct a group and prove that it satisfies the sentences in the theory. Similarly the theory of linear orders is consistent. On the other hand, the theory of non-abelian groups with 5 elements (can you write out this theory formally?) is inconsistent, because no such group exists! 

#### First order deductions

Since we have defined semantic implication using satisfaction, you may expect that we will next define syntactic implication using deductions. This means it's time to define deductions or proofs in first order logic. The first order deductions are similar in spirit to the propositional deductions, with the only difference being that the propositional tautologies are replaced by a longer list of valid sentence templates.

**Definition** Let $T$ be a theory, and let $\sigma$ be a sentence. We define $T\vdash\sigma$, read *syntactically implies* $\sigma$, if there exists a sequence of sentences $\sigma_1,\ldots,\sigma_n$ such that $\sigma_n$ is $\sigma$, and for every $i\leq n$ at least one of the following is true:

> (a) $\sigma_i$ is a hypothesis, that is, an element of $T$  
> (b) $\sigma_i$ is an instance of a deductive axiom (described below)  
> (c) $\sigma_i$ follows from two of the previous sentences in $\sigma_1,\ldots,\sigma_{i-1}$ by modus ponens

Next we must state what it means for a sentence to be a deductive axiom. Given our discussion of valid sentences, it might seem natural to allow the deductive axioms to include all the valid sentences. However this has some disadvantages, since it can be difficult to know whether a given sentence is valid or not. Instead we define the deductive axioms to be a selection of the valid sentences which is simultaneously powerful and simple to describe explicitly.

**Definition** A sentence $\sigma$ is a *logical axiom* if it is of one of the following types, plus universal quantifiers at the front.

* A propositional tautology
* Universal instantiation (UI): $\forall x\phi(x)\rightarrow\phi(\tau)$, where $x$ does not occur in $\tau$
* Existential generalization (EG): $\phi(\tau)\to\exists x\phi(x)$, where $x$ does not occur in $\tau$
* Properties of equality: $\forall x\forall y\forall z (x=x)\wedge(x=y\leftrightarrow y=x)\wedge(x=y\wedge y=z\rightarrow x=z)$, and $\forall x\forall y x=y\to f(x)=f(y)$, and $\forall x\forall y x=y\to R(x)\leftrightarrow R(y)$, and the same for symbols of higher arity
* Quantifier duality: $\forall x\neg\phi\leftrightarrow \neg\exists x\phi$
* Quantifier distribution: $\forall x(\phi\to\psi)\to(\forall x\phi\to\forall x\psi)$
* Extra quantifier: $\phi\to\forall x\phi$, where $x$ does not occur free in $\phi$

To explain the statement about additional universal quantifiers at the front, consider the following formula: $((\forall x)(\exists y) x\cdot y=z)\rightarrow((\exists y) 5\cdot y=z)$. This looks like a formula of type UI, but it isn't a sentence. The definition then says that the following is a sentence of type UI: $(\forall z)(((\forall x)(\exists y) x\cdot y=z)\rightarrow((\exists y) 5\cdot y=z))$.

It is easy to see that each of these logical axioms is a valid sentence. While there are vastly more valid sentences not included in the list, we will eventually show that they are all consequences of the ones in the list! Indeed, the list of axioms was selected with this result in mind.

In the following definition, we make syntactic analogs of the three semantic notions of validity, implication, and consistency:

**Definition**

* A sentence $\sigma$ is *syntactically valid* if $\emptyset\vdash\sigma$.
* A theory $T$ *syntactically implies* a sentence $\sigma$ if $T\vdash\sigma$.
* A theory $T$ is *syntactically consistent* if $T\nvdash\sigma\wedge\neg\sigma$. (Any tautological falsehood may be used here.)

We now give examples of deductions and some methods of finding deductions.

**Example** Let $\sigma$ be the sentence $(\forall x)(\exists y)x=y$. We will show that $\sigma$ is syntactically valid, that is, $\emptyset\vdash\sigma$. 

> 1. $(\forall x)x=x$ — (Equality)
> 2. $(\forall x)(x=x\to (\exists y)x=y)$ — (EG)
> 3. $[(\forall x)(x=x\to (\exists y)x=y)]\to [((\forall x) x=x)\rightarrow ((\forall x)(\exists y)x=y)]$ — (Quantifier distribution)
> 4. $((\forall x) x=x)\rightarrow ((\forall x)(\exists y)x=y)$ — (MP 2,3)
> 5. $(\forall x)(\exists y)x=y$ — (MP 1,4)

The definition of deduction that we have given is of theoretical value, but not of great practical value. It can be very difficult to take substantial mathematical results and formalize them in this system. In the rest of the section we mention a few tactics for making the work of finding deductions at least somewhat more accessible.

**Theorem** (Deduction theorem) $T\vdash\alpha\to\beta$ if and only if $T\cup\set{\alpha}\vdash\beta$.

*Proof*: The forward implication is just modus ponens. For the reverse implication, assume that $T\cup\set{\alpha}\vdash\beta$ and let $\sigma_1,\ldots\sigma_n$ be a deduction. We will show by induction that for all $i$ we have $T\vdash\alpha\to\sigma_i$.

Assume that $T\vdash\alpha\to\sigma_j$ for all $j<i$. If $\sigma_i$ lies in $T\cup\lbrace\alpha\rbrace$, or is a logical axiom, then it is clear that $T\vdash\alpha\to\sigma_i$. Otherwise $\sigma_i$ followed from earlier items by modus ponens. By inductive hypothesis, we then have $T\vdash\alpha\to\sigma_j$ and $T\vdash\alpha\to(\sigma_j\to\sigma_i)$. It follows using easy tautologies and modus ponens that $T\vdash\alpha\to\sigma_i$. This completes the induction. $\blacksquare$

**Theorem** (Proofs by contradiction) If $T\cup\lbrace\neg\alpha\rbrace\vdash\sigma\wedge\neg\sigma$, then $T\vdash\alpha$.

*Proof*: If $T\cup\lbrace\neg\alpha\rbrace\vdash\sigma\wedge\neg\sigma$, then using propositional tautologies we have $T\cup\lbrace\neg\alpha\rbrace\vdash\alpha$. By the deduction theorem, $T\vdash\neg\alpha\rightarrow\alpha$. By a tautology, $T\vdash\alpha\vee\alpha$ and therefore $T\vdash\alpha$. $\blacksquare$

We invite the reader to verify that the converse of the Proofs by contradiction theorem is also true.

**Theorem** (Universal generalization and existential instantiation) Let $\mathcal L$ be a given signature, and let $c$ be a constant symbol such that $c\notin\mathcal L$.

* (UG) If $T\vdash\phi(c)$, then $T\vdash\forall x\phi(x)$.
* (EI) If $T\cup\set{\phi(c)}\vdash\alpha$, then $T\cup\set{\exists x\phi(x)}\vdash\alpha$.

The UG rule is for proofs that end "... since $c$ was arbitrary, the result holds for all values". The EI rule is for proofs that begin "Since we know one exists, fix a constant $c$ with this property". The proof of the theorem is tedious but not conceptually difficult, we invite you to find it in a reference such as Kunen's book.

**Example** Let $\sigma$ be the sentence $\forall x P(x)\wedge Q(x)\to \forall y P(y)$. We will show that $\sigma$ is syntactically valid, that is, $\emptyset\vdash\sigma$. However rather than providing an explicit deduction, we will mix deduction steps with the results above to show that a deduction exists.

1. We first prove that $\forall x P(x)\wedge Q(x)\vdash\forall y P(y)$ — (Start of Deduction theorem)  
    a. $\forall x P(x)\wedge Q(x)$ — (Hypothesis)  
    b. $P(c)\wedge Q(c)$ — (UI)  
    c. $P(c)\wedge Q(c)\to P(c)$ — (Tautology)  
    d. $P(c)$ — (MP b,c)  
    e. $\forall y P(y)$ — (UG)  
2. $\forall x P(x)\wedge Q(x)\to \forall y P(y)$ — (Deduction theorem, 1)

### 6. Completeness and compactness

Recall from propositional logic the soundness and completeness theorems, which linked semantic implication and syntactic implication. We now present the analogous result for first order logic.

**Theorem** (Soundness and completeness theorems, version I) Let $T$ be a theory and let $\sigma$ be a sentence. Then $T\models\sigma$ if and only if $T\vdash\sigma$.

The right-to-left implication is the soundness theorem and says anything we can deduce is true, meaning deductions are *sound* reasoning. The proof is just the same as the proof in the case of propositional logic, and simply involves checking that the logical axioms and modus ponens are semantically valid. The left-to-right implication is the completeness theorem.

We will actually study the completeness theorem in another form. Recall that a theory $T$ is syntactically consistent if $T\nvdash\sigma\wedge\neg\sigma$. Recall also that $T$ is semantically consistent if there exists a model of $T$. 

**Theorem** (Soundness and completeness theorems, version II) $T$ is syntactically consistent if and only if $T$ is semantically consistent.

To see version II implies version I, assume version II is true. Then $T\models\sigma$ if and only if there does not exist a model of $T\cup\lbrace\neg\sigma\rbrace$, which means $T\cup\lbrace\neg\sigma\rbrace$ is semantically inconsistent, which is true if and only if $T\cup\lbrace\neg\sigma\rbrace$ is syntactically inconsistent, which is equivalent to $T\vdash\sigma$ (see the proposition on proofs by contradiction). Thus version I is true. We invite the reader to prove that version I implies version II in a similar fashion.

Thus, proving the completeness theorem is really about building a model. If $T$ is reasonable in the sense that we can't use the sentences of $T$ to deduce a contradiction, then it should be possible to *construct* a model of $T$, that is, a universe in which the sentences of $T$ hold true.

Maybe this makes some intuitive sense to you, but at the same time it should seem like a challenging request. How will we begin to build the model of $T$? The BIG IDEA is to build the model using the terms of the language. In order to illustrate this consider the following.

**Example** Let $\mathcal L=\set{+,<,0,1}$ and let $T$ be the standard axioms of arithmetic of the natural numbers (associativity, commutativity, identity, and so on). Our model will include the terms $0$, $1$, $1+1$, $(1+1)+1$, etc. These terms are pretty good substitutes for the genuine natural numbers $0$, $1$, $2$, $3$, etc!

Of course there are many other terms such as $(1+1)+0$; should our model include these also? Yes and no. Our theory $T$ `knows' that $(1+1)+0$ is really equivalent to $1+1$. In other words, there is an equivalence relation on the terms given by $\tau_1\sim\tau_2$ if and only if $T\vdash\tau_1=\tau_2$. We will need to work with *equivalence classes* of the terms.

This idea is called a *Henkin construction* or the *Herbrand construction*, named for two mathematicians who contributed to this strategy. In order to begin, we first make a structure from terms.

**Definition** Let $T$ be a theory. The *Henkin structure* $\mathcal H=\mathcal H(T)$ is defined as follows.

* The domain of $\mathcal H$ consists of the equivalence classes $[\tau]$ of $L$-terms $\tau$, with respect to the equivalence relation defined by $\tau_1\sim\tau_2$ if and only if $T\vdash\tau_1=\tau_2$.
* If $f$ is a function symbol, then define $f^{\mathcal H}([\tau_1],\ldots,[\tau_n])$ to be the equivalence class $[f\tau_1\cdots\tau_n]$.
* If $R$ is a relation symbol, then define $([\tau_1],\ldots,[\tau_n])\in R^{\mathcal H}$ if and only if $T\vdash R\tau_1\cdots\tau_n$.

We invite the reader to check that this definition is well-defined, that is, the function values and relation tuples are independent of the equivalence class representatives. This will use the logical proof axioms about equality. We remark that the Henkin structure could equally have been called the Herbrand structure.

The Henkin structure works smoothly for the previous example. The universe will consist of $[0]$, $[1]$, $[1+1]$, $[(1+1)+1]$, etc. Each of these equivalence classes includes infinitely many terms that the theory $T$ `knows' are equal to each other. For instance, $[1+1]$ includes $(1+1)+0$, $(1+0)+1$, etc. In the structure, $+$ and $\times$ behave as one would expect. So for instance $[1]+[1]=[1+1]$, and more generally all the axioms of $T$ will be true. Thus we have constructed a model of $T$ from the terms of the language.

But the next example shows that things aren't always this successful.

**Example** Let $\mathcal L_2=\set{+,<,0}$ and let $T_2$ be the standard axioms of arithmetic of the natural numbers. (Whenever an axiom of $T$ says something about the constant $1$, we can write an equivalent axiom of $T_2$ that says it about "the least natural number greater than $0$".) In this language the only terms are $0$, $0+0$, etc. These are all equivalent to each other, so $\mathcal H$ consists of just one element, which is $[0]$. Thus $\mathcal H(T_2)$ isn't a model of $T_2$.

In order to make examples like this one work, we will have to use terms of an *expanded* language, where constant symbols have been added for every conceivable definition.

**Definition** A theory $T$ is said to have *witnessing terms* if whenever $\phi(x)$ is a formula with one free variable $x$, there exists a term $\tau$ such that $T\vdash\exists x\phi(x)\to\phi(\tau)$.

For example consider the structure $(\mathbb R;+,\cdot,<,0,1)$. If $\phi(x)$ is $(\forall y) xy=y+y$ then a witnessing term would be $1+1$. If $\phi(x)$ is $x\cdot x=1+1$ then there is no witnessing term so we will need to add one. The following is the next key to Henkin/Herbrand construction.

**Lemma** If $T$ is a syntactically consistent theory, then there exists a syntactically consistent theory $T'$ in an expanded language such that $T\subset T'$ and $T'$ has witnessing terms.

*Proof*: We first show how to add a witnessing term for a single formula $\exists x\phi(x)$. To do this, we let $\mathcal L'=\mathcal L\cup\set{c}$, and let $T'=T\cup\set{\exists x\phi(x)\to\phi(c)}$.

We claim that $T'$ is syntactically consistent. If it isn't, then there is a proof from $T'$ of a contradictory sentence $\alpha\wedge\neg\alpha$. By the proof-by-contradiction theorem, there is a proof from $T$ of $\neg(\exists x\phi(x)\to\phi(c))$. Using a tautology, there is a proof from $T$ of $\exists x\phi(x)$ and a proof from $T$ of $\neg\phi(c)$. By UG, there is a proof from $T$ of $\forall x\neg\phi(x)$. This is clearly a contradiction (quantifier duality), establishing the claim.

Now to add witnessing terms for all formulas, we inductively define $\mathcal L^{(n)},T^{(n)}$ as follows. First let $\mathcal L^{(0)}=\mathcal L$ and $T^{(0)}=T$. If $\mathcal L^{(n)},T^{(n)}$ have been defined, we let $\mathcal L^{(n+1)}$ include new constant symbols for each existential formula of $\mathcal L^{(n)}$, and let $T^{(n+1)}$ include corresponding sentences for each. Then by an argument similar to the above, each $T^{(n)}$ is syntactically consistent, and it follows that $T'=\bigcup T^{(n)}$ is syntactically consistent. Moreover with $T'$ we have "caught our tail" meaning that $T'$ has witnessing terms. $\blacksquare$

In the last example with $0$ in the language but not $1$, the theory $T_2$ proves that there exists a least element greater than $0$, so when we go to $T_2'$ we will get a new constant symbol for $1$. For that matter we will get constant symbols for $2$, $3$, etc. When we construct $\mathcal H(T_2')$ we will indeed get a model of $T_2$.

But the next motivating example shows that there is still one last issue to consider.

**Example** Let $\mathcal L=\set{<,a,b}$, where $a,b$ are constant symbols, and let $T$ be the theory of linear orders, together with the sentence $a\neq b$. Then $\mathcal H$ has domain $\set{a,b}$. The theory doesn't prove either $a<b$ or $b<a$, so $\mathcal H$ won't satisfy either of these. Thus $\mathcal H$ is not a model of $T$, because it doesn't satisfy the axiom which says $\forall x\forall y\ x=y\vee x<y\vee y<x$.

The problem in this example is that the theory $T$ doesn't say much about its terms. To fix this last issue, we will work with theories that say as much as they can.

**Definition** A theory $T$ is *complete* if for every sentence $\sigma$ we have either $\sigma\in T$ or $\neg\sigma\in T$.

A complete theory $T$ is maximal in the sense that if you add any more sentences to $T$ you will make it inconsistent.

The next result says that an incomplete theory can always be *extended* to a complete theory. This is done by making a bunch of arbitrary decisions about what sentences to add, in a process similar to the proof of the propositional compactness theorem.

**Lemma** If $T$ is a syntactically consistent theory, there exists a complete syntactically consistent theory $\bar T$ such that $T\subset\bar T$.

*Proof*: We first say how to extend $T$ by one more sentence. Let $\sigma$ be a sentence such that both $\sigma$ and $\neg\sigma$ are not elements of $T$. If $T\vdash\sigma$, then $T\cup\lbrace\sigma\rbrace$ is clearly syntactically consistent. If $T\nvdash\sigma$, then $T\cup\lbrace\neg\sigma\rbrace$ will be syntactically consistent (check this!).

Now iterate the procedure until there are no more sentences $\sigma$ such that both $\sigma$ and $\neg\sigma$ are not elements of $T$. The resulting theory $\bar T$ will be consistent and complete. $\blacksquare$

Referring back to the last example, if we extend $T$ to $\bar T$ then we must add one of the sentences $a<b$ or $b<a$ to $\bar T$. Thus the resulting Henkin structure of $\bar T$ will be a linear order and in particular a model of $T$.

We are finally ready to use the Henkin construction to prove the completeness theorem.

**Theorem** (Completeness Theorem, version II) If $T$ is syntactically consistent, then $T$ has a model.

*Proof*: We apply the lemmas we have proved in sequence. Given $T$, we first extend it to a theory with witnessing terms in an expanded language, and then further extend it to a complete theory $T^\ast$ in the expanded language. We then let $\mathcal H$ be the Henkin structure of $T^\ast$. 

We claim that for all sentences $\sigma$ we have $\sigma\in T^\ast$ if and only if $\mathcal H\models\sigma$, so that $\mathcal H$ really is a model of $T^\ast$ and therefore of $T$. We will proceed by induction on the *complexity* of $\sigma$. For this we can assume that the only connectives in $\sigma$ are $\wedge,\neg,\exists$, and proceed by induction on the number of occurrences of these symbols.

First assume $\sigma$ is an atomic sentence $R\tau_1\cdots\tau_n$. Then the desired result follows from the definition of the relations of $\mathcal H$. (There is actually a subtle point that we must check $\tau^{\mathcal H}=[\tau]$ for all terms $\tau$. This is an induction on the construction of $\tau$ using the definition of $\mathcal H$ for the base case.)

Next if $\sigma$ is of the form $\neg\alpha$, then the result follows from the inductive hypothesis for $\alpha$ and the completeness of $T^\ast$. Indeed, we have $\neg\alpha\in T^\ast$ iff $\alpha\notin T^\ast$ iff $\mathcal H\not\models\alpha$ iff $\mathcal H\models\neg\alpha$. Similarly if $\sigma$ is of the form $\alpha\wedge\beta$ then the result is immediate from the inductive hypothesis for $\alpha$ and $\beta$ and the completeness of $T^\ast$. (Check this!)

Finally if $\sigma$ is of the form $\exists x\phi(x)$ then since $T^\ast$ has witnessing terms there is a term $\tau$ in the expanded language such that the sentence $\exists x\phi(x)\to\phi(\tau)$ is in $T^\ast$. Now:

$$\begin{aligned}
  \exists x\phi(x)\in T^\ast
  &\implies \phi(\tau)\in T^\ast        & \text{completeness of $T^\ast$}\\
  &\implies \mathcal H\models\phi(\tau) & \text{inductive hypothesis}\\
  &\implies \mathcal H\models\exists x\phi(x)
\end{aligned}$$

And conversely:

$$\begin{aligned}
  \mathcal H\models\exists x\phi(x)
  &\implies \mathcal H\models\phi(\tau)  &\text{for some term $\tau$ :)}\\
  &\implies \phi(\tau)\in T^\ast         &\text{inductive hypothesis}\\
  &\implies T^\ast\vdash\exists x\phi(x) &\text{EG}\\
  &\implies \exists x\phi(x)\in T^\ast   &\text{completeness of $T^\ast$}
\end{aligned}$$

This completes the proof. $\blacksquare$.

We remark that the :) follows from the definition of the Henkin structure. Since we don't have control over the length of the term $\tau$, we had to do our induction over the complexity of $\sigma$ instead of the length of $\sigma$.

The completeness theorem has many consequences, as we shall soon see. But the most obvious consequence is that it greatly simplifies our terminology:

* Semantic validity is equivalent to syntactic validity.
* Semantic implication is equivalent to syntactic implication.
* Semantic consistency is equivalent to syntactic consistency.

As a result we rarely need to discern between the semantic and syntactic concepts.

#### Compactness

To further explore the consequences of the completeness theorem, we now introduce the compactness theorem for first order logic.

**Theorem** (Compactness theorem) If every finite subset of $T$ has a model, then $T$ has a model.

We invite the reader to verify that the completeness theorem implies the compactness theorem. The proof is short and identical to the proof that the propositional completeness theorem implies the propositional compactness theorem.

As we have seen, the propositional compactness theorem is useful for passing from statements about finite objects which are arbitrarily large, to statements about infinite objects. The first order compactness theorem has applications of a similar nature. The following corollary was stated in Section 1; here we give a first order version of the same argument.

**Corollary** Let $G$ be a combinatorial graph with adjacency relation $\sim$. Suppose that every finite subgraph $G_0\subset G$ has a proper coloring with $n$ colors. Then $G$ has a proper coloring with $n$ colors.

*Proof*: Let the language $\mathcal L$ consist of a binary relation $\sim$, constant symbols $c_v$ for every $v\in G$, and unary relation symbols $P_1,\ldots,P_n$. Let the theory $T$ consist of the following axioms:

* $c_v\neq c_{v'}$ whenever $v\neq v'$
* $c_v\sim c_{v'}$ whenever $v\sim v'$
* $c_v\not\sim c_{v'}$ whenever $v\not\sim v'$
* $\forall x P_1(x)\vee\cdots\vee P_n(x)$
* $\forall x \bigwedge_{i\neq j} \neg (P_i(x)\wedge P_j(x))$
* $\forall x\forall y x\sim y\to \bigwedge_i\neg (P_i(x)\wedge P_i(y))$

Then every finite subset of $T$ is consistent. Indeed, if $T_0$ is a finite subset of $T$, then $T_0$ mentions a certain subset $G_0\subset G$. The induced subgraph corresponding to $G_0$ has a proper coloring with $n$ colors, and thus gives rise to a model of $T_0$.

By the compactness theorem, $T$ has a model, $G'$. Observe that $G$ is a subgraph of $G'$ via the function which sends any $v\in G$ to the interpretation of $c_v$ in $G'$. Since $G'$ has a proper coloring with $n$ colors, it follows that $G$ has a proper coloring with $n$ colors. $\blacksquare$

### 7. Applications of compactness, model theory

We have just seen that the compactness theorem for first order logic has similar applications to the compactness theorem for propositional logic. In this section we begin by exploring some of the more distinctly first order applications of the first order compactness theorem.

**Corollary** Suppose $T$ has arbitrarily large finite models. Then $T$ has infinite models.

*Proof*: Let $\sigma_n$ be the sentence which says that there exist $n$ distinct elements of the universe. That is, $\sigma_n$ says that $\exists x_1\cdots\exists x_n\bigwedge_{i<j\leq n} x_i\neq x_j$. Let $T'$ be the theory $T\cup\set{\sigma_n:n\in\mathbb N}$. Then every finite subset of $T'$ is consistent by our hypothesis. As a consequence $T'$ is consistent. Any model of $T'$ is a model of $T$ and is infinite. $\blacksquare$

In other words, while there is a first order theory that says "my models are linear orders" and another theory that says "my models are groups", there is no first order theory that says "my models are finite".

We will say that a class $\mathcal C$ of structures is *axiomatisable* if there exists a first order theory $T$ such that the models of $T$ are precisely the elements of $\mathcal C$.

In this terminology, the class of linear orders is axiomatisable, as is the class of groups, the class of equivalence relations, etc. But the last result says that the class of finite structures is not axiomatisable. We next present several further examples.

Recall that a graph is *connected* if for any two vertices $x,y$, there exists a path from $x$ to $y$. That is, for any $x,y$ there is a sequence of vertices $x_1,\ldots,x_n$ such that $x\sim x_1\sim x_2\sim\cdots\sim x_n=y$.

**Corollary** The class of connected graphs is not axiomatisable.

*Proof*: Suppose there exists a theory $T$ such that the models of $T$ are exactly the connected graphs. Expand the language with two new constant symbols $a,b$. Let $\sigma_n$ be the sentence which says there is no path from $a$ to $b$ of length $n$. Let $T'$ be the theory $T\cup\set{\sigma_n:n\in\omega}$. Then any finite subset $T_0\subset T'$ is consistent. Indeed, if $N$ is the largest number such that $\sigma_N$ occurs in $T_0$, then a graph consisting of a single path of length $N+1$ from $a$ to $b$ gives a model of $T_0$. It follows from the compactness theorem that $T'$ is consistent and hence has a model. But any model of $T'$ is disconnected, because there cannot be a path from $a$ to $b$. Hence we have shown that there is a disconnected model of $T$, a contradiction. $\blacksquare$

Next recall that a linear order $L$ is called a *well-order* if there is no infinite descending sequence in $L$.

**Corollary** The class of well-orders is not axiomatisable.

*Proof*: Suppose there exists a theory $T$ such that the models of $T$ are exactly the well-orders. Expand the language with new constant symbols $c_n$ for $n\in\omega$. Let $\sigma_n$ be the sentence which says that $c_n<\cdots<c_0$. Let $T'$ be the theory $T\cup\set{\sigma_n:n\in\omega}$. Then any finite subset $T_0\subset T'$ is consistent. Indeed, if $N$ is the largest number such that $\sigma_N$ occurs in $T_0$, then the structure $(\omega,<)$ together with a decreasing sequence of interpretations of $c_0,\ldots,c_n$ is a model of $T_0$. It follows from the compactness theorem that $T'$ is consistent and hence has a model. But any model of $T'$ is ill-founded, because the interpretations of the $c_n$ form an infinite decreasing sequence. Hence we have shown that there is an ill-founded model of $T$, a contradiction. $\blacksquare$

In all the results in this section, the proofs use compactness to show that if something continues unboundedly then it continues infinitely. This simple idea can be used to derive many further consequences. First we need the following.

**Definition**. Let $\mathcal A$ be any structure. The *theory* of $A$, written $\mathrm{Th}(\mathcal A)$, is the set of sentences $\sigma$ such that $\mathcal A\models\sigma$.

For example, if $\mathcal A=(\mathbb N;+,\times,<,0,1)$, then $\mathrm{Th}(\mathcal A)$ is the set of all first order sentences about arithmetic which are true. (In other words, the number theorist's dream is to find what is in this theory and what is not.)

Clearly $\mathrm{Th}(\mathcal{A})$ has one model, which is $\mathcal A$, but does it have any other models? Could there be a structure that isn't the natural numbers but shares all first order properties of the natural numbers? Intuitively, this should be quite unexpected. But the following result states that in fact there are "nonstandard" models of arithmetic with "infinite" elements.

**Corollary** Let $T=\mathrm{Th}(\mathbb N;+,\times,<,0,1)$. There is a model of $T$ with an element $N$ such that $n<N$ for all $n\in\mathbb N$.

The proof is a very simple application of the compactness theorem, and we invite the reader to provide it.

Similarly, the next result states that there are "nonstandard" models of real analysis with "infinitesimal" elements.

**Corollary** Let $T=\mathrm{Th}(\mathbb R;+,\times,<,0,1)$. There is a model of $T$ which contains $\mathbb R$ and an element $\epsilon$ such that for all $0<r\in\mathbb R$ we have $0<\epsilon<r$.

Once again, we invite the reader to prove this result.

#### Cardinalities of models

For the next series of results, we need a brief refresher on cardinality from set theory. Before starting in on cardinality, first recall that the von Neumann natural numbers $0,1,2,\ldots$ may be followed up by von Neumann ordinal numbers $\omega,\omega+1,\ldots,\omega+\omega,\omega+\omega+1,\ldots$.

The von Neumann natural numbers have the property that each $n$ is not in bijection with any $m<n$, that is, its cardinality is larger. However $\omega+1$ is in bijection with $\omega$, and so are many more ordinals after it. How long will the sequence of ordinals continue until we reach an ordinal so large that it isn't in bijection with $\omega$? It's unclear but it must happen.

We say that an ordinal $\kappa$ is a *cardinal number* if $\kappa$ is not in bijection with any ordinal $\alpha<\kappa$. The cardinal numbers are thus very special ordinals that occur unboundedly but in some sense rarely.

It is not difficult to prove using AC that for any set $A$, there exists an ordinal $\alpha$ such that $\alpha$ is in bijection with $A$. The *cardinality* of $A$ is the least ordinal $\kappa$ that is in bijection with $A$. We sometimes write $\vert A\vert=\kappa$. Thus if $A$ is infinite and countable we have $\vert A\vert=\omega$. But if $A$ is uncountable then there will be some larger cardinal $\kappa$ such that $\vert A\vert=\kappa$.

When talking about $\omega$ in the context of cardinality, we give it the special name $\aleph_0$, because it is the first in the sequence of infinite cardinals. We let $\aleph_1$ denote the second infinite cardinal, $\aleph_2$ the third, and so on.

We say that a set $A$ is *countable* if $\vert A\vert\leq\aleph_0$, and *uncountable* if $\aleph_1\leq\vert A\vert$. (Sometimes people use the term countable to mean $\vert A\vert=\aleph_0$.)

Cardinal numbers $\kappa,\lambda$ may be added and multiplied: $\kappa+\lambda=\vert(\{0\}\times\kappa)\cup(\{1\}\times\lambda)\vert$ and $\kappa\cdot\lambda=\vert\kappa\times\lambda\vert$. One should check that for finite cardinals (natural numbers), these formulas give the expected results. But if one of the two cardinals is infinite, then $\kappa+\lambda$ and $\kappa\cdot\lambda$ will always be $\max(\kappa,\lambda)$.

Returning to theories in logic, we have already that theories with arbitrarily large finite models have infinite models. It is natural to ask what infinite cardinalities could occur. The next result addresses this question with a simple answer: all of them.

**Theorem** (Lowenheim–Skolem theorem) Suppose $\mathcal L$ is a finite or countable signature, $T$ is an $\mathcal L$-theory, and $T$ has an infinite model. Then for any infinite cardinal $\kappa$, $T$ has a model of cardinality $\kappa$.

*Proof*. Assume $T$ has an infinite model and let $\kappa$ be given. Expand the signature to include $\kappa$ many constant symbols $c_\alpha$ for $\alpha<\kappa$. Let $T'=T\cup\set{c_\alpha\neq c_\beta:\alpha\neq\beta}$. Then any finite subset $T_0\subset T'$ is consistent. Indeed, $T_0$ mentions just finitely many of the constant symbols $c_\alpha$, and we can interpret them as arbitrary elements of the given model of $T$. It follows that $T'$ is consistent, and therefore by the compactness theorem $T'$ has a model. Clearly this model will have size at least $\kappa$.

But we want it to have size exactly $\kappa$. Now that we know $T'$ is consistent, build its Henkin structure $\mathcal H$. With the constant terms $c_\alpha$, there will be exactly $\kappa$ many terms. Since the $c_\alpha$ will be in distinct equivalence classes, the structure has exactly $\kappa$ many elements. Thus $\mathcal H$ is a model of $T$ of cardinality $\kappa$. $\blacksquare$

The Lowenheim–Skolem theorem has the mind-bending consequence that if ZFC is consistent, then ZFC has a countable model. Since we know that ZFC implies there exist uncountable sets, we appear to have reached a paradox: an uncountable object is contained in a countable object. The resolution to this apparent contradiction is that the countable model only believes its sets are uncountable because it lacks the bijections to prove they are countable. These bijections do exist but externally to the model.

#### Complete theories

Recall that a theory $T$ is *complete* if it is consistent, and for every sentence $\sigma$ either $\sigma\in T$ or $\neg\sigma\in T$.

For example, given any structure $\mathcal A$ the theory $\mathrm{Th}(\mathcal A)$ is always a complete theory. For instance the theory of natural numbers $\mathrm{Th}(\mathbb N;+,\times,<,0,1)$ and the theory of real numbers $\mathrm{Th}(\mathbb R;+,\times,<,0,1)$ are complete theories.

We sometimes extend the definition of complete a little bit and say that $T$ is *complete* if for every sentence $\sigma$ either $T\vdash\sigma$ or $T\vdash\neg\sigma$. In other words, we sometimes say $T$ is complete if the deductive closure of $T$ is complete in the original sense.

For example, if $T$ is the theory of linear orders with exactly $3$ elements, then $T$ is complete. This is because there is only one such linear order up to isomorphism $\mathcal A=(\{1,2,3\};<)$. Thus while $T$ isn't precisely $\mathrm{Th}(\mathcal A)$, it does entail $\mathrm{Th}(\mathcal A)$.

On the other hand, most theories are not complete. For example, if $T$ is the theory of infinite linear orders then $T$ is not complete. (Is there a last element? Consider $(0,1)$ versus $(0,1]$.) For another example, if $T$ is the theory of infinite abelian groups then $T$ is not complete. (Are all elements of the group divisible by 2? consider $\mathbb Z$ versus $\mathbb Q$.) These theories are not meant to be complete because the point is to study the diversity of models.

Generally we can show $T$ is not complete by finding sentences $\sigma$ such that $T\cup\set{\sigma}$ has a model, so $\neg\sigma$ is not a consequence of $T$, and $T\cup\set{\neg\sigma}$ has a model, so $\sigma$ is not a consequence of $T$.

But how can one show that a given theory $T$ *is* complete? In general this can be a challenging problem, but in the rest of this section, we discuss one relatively easy tool to prove that a theory is complete. We first need several new definitions.

**Definition** Structures $\mathcal A,\mathcal B$ are *isomorphic* if there is a bijection $\phi\colon A\to B$ such that for every function symbol $f$ we have $f^{\mathcal A}(a)=b\iff f^{\mathcal B}(\phi(a))=\phi(b)$ and for every relation symbol $R$ we have $R^{\mathcal A}(a)\iff R^{\mathcal B}(\phi(a))$.

**Definition** Structures $\mathcal A,\mathcal B$ are *elementarily equivalent* if they satisfy the same sentences: $\mathcal A\models\sigma\iff\mathcal B\models\sigma$. In other words, $\mathrm{Th}(\mathcal A)=\mathrm{Th}(\mathcal B)$.

Since isomorphisms preserve every property of the structure, it is clear that if $\mathcal A,\mathcal B$ are isomorphic then they are elementarily equivalent. We also know that the converse is false as we have seen several examples of properties of a structure which cannot be described in logic. Of course, if $T$ is a complete theory with infinite models, then by Lowenheim--Skolem $T$ will have models of two different cardinalities, which must be non-isomorphic.

This example suggests we should confine ourselves to looking at two different models of $T$ of the same cardinality, and ask whether they must be isomorphic to each other. This leads to the following definition.

**Definition** Let $T$ be a theory and let $\kappa$ be an infinite cardinal. Then $T$ is called *$\kappa$-categorical* if all models of $T$ of cardinality $\kappa$ are isomorphic to one another.

Most complete theories $T$ will not be $\kappa$-categorical for most $\kappa$. For example, we have seen the natural numbers and the "nonstandard" natural numbers are two models of the theory of natural numbers with very different structural properties.

But some theories are categorical in one cardinality or another. The following is the most famous example of a categorical theory. The theory of *dense linear orders without endpoints* consists of the theory of linear orders plus the axioms: $(\forall x)(\forall y)(\exists z)x<y\rightarrow x<z<y$, and $(\forall x)(\exists y)(\exists z)y<x<z$. Thus the rational order $(\mathbb Q;<)$ is an example of a dense linear order without endpoints.

**Proposition** The theory $T$ of dense linear orders without endpoints is $\aleph_0$-categorical.

*Proof sketch*: Let $\mathcal A,\mathcal B$ be countable models $T$. Let $a_n$ enumerate $A$ and let $b_n$ enumerate $B$. We can recursively construct an isomorphism using the "back-and-forth" method. Initially let $\phi(a_0)=b_0$. Next assume $\phi$ has been defined on $a_0,\ldots,a_n$ and $\phi^{-1}$ has been defined on $b_0,\ldots,b_n$. We then define $\phi(a_{n+1})$ by choosing an element of an appropriate interval. For example, if $a_{n+1}$ is between $a_3$ and $a_5$, then we should choose $\phi(a_{n+1})$ between $\phi(a_3)$ and $\phi(a_5)$. Similarly we define $\phi^{-1}(b_{n+1})$ by choosing an element of an appropriate interval. This process ends with an order preserving bijection $\phi$. $\blacksquare$

Note that the theory of dense linear orders without endpoints is not $\kappa$-categorical for $\kappa=2^{\aleph_0}$. For example $\mathbb R$ and $\mathbb R\setminus\set{0}$ are dense linear orders without endpoints that are not isomorphic to one another.

Next we describe an example of a theory that is $\kappa$-categorical for some uncountable $\kappa$. Let $\mathcal L$ be the signature of vector spaces over $\mathbb Q$. This consists of $+$, $0$, and unary functions $m_q$ for every $q\in\mathbb Q$. The unary functions represent scalar multiplication for every possible scalar. Let $T$ be the theory of vector spaces over $\mathbb Q$, that is, the familiar laws of vector spaces (commutativity, associativity, distributivity of scalar multiplication, etc).

**Proposition.** The theory $T$ of vector spaces over $\mathbb Q$ is $\aleph_1$-categorical.

*Proof*: Any two vector spaces of cardinality $\aleph_1$ over a field of cardinality $\aleph_0$ must have dimension $\aleph_1$, and therefore they are isomorphic to one another. $\blacksquare$

The following result shows the connection between categorical and complete theories.

**Theorem** (Vaught test) Let $\mathcal L$ be a finite signature, and let $T$ be a consistent theory with no finite models. If $T$ is $\kappa$-categorical for some $\kappa$, then $T$ is complete.

*Proof*: Suppose that $T$ is $\kappa$-categorical but not complete. Then there is a sentence $\sigma$ such that both $T\cup\lbrace\sigma\rbrace$ and $T\cup\lbrace\neg\sigma\rbrace$ are consistent. By the Lowenheim–Skolem theorem, there are models $\mathcal A,\mathcal B$ of $T\cup\lbrace\sigma\rbrace,T\cup\lbrace\neg\sigma\rbrace$ respectively, of cardinality $\kappa$. This contradicts that $T$ is $\kappa$-categorical. $\blacksquare$

**Corollary** The theory of dense linear orders without endpoints is complete. In particular, $(\mathbb Q,<)$ and $(\mathbb R,<)$ are elementarily equivalent.

**Corollary** The theory of vector spaces over $\mathbb Q$ is complete. In particular, the abelian groups $(\mathbb Q,+)$ and $(\mathbb R,+)$ are elementarily equivalent.

A famous result called Morley's theorem states that a theory $T$ is $\kappa$-categorical for some $\kappa\geq\aleph_1$ if and only if $T$ is $\aleph_1$-categorical. This means that there are just two types of categoricity, countable and uncountable.

## Part III: Computability theory and incompleteness

#### Introduction

In Part II we said that most theories $T$ are incomplete, like the theory of linear orders and the theory of groups. In these examples the incompleteness is a feature and not a bug, because in these examples we wish to study the diversity of models.

On the other hand, when a theory is foundational, it may be desirable for it to be complete. Some important theories in mathematics that are complete include the laws of addition of natural numbers, the theory of "real closed" fields (like $\mathbb R$), and the theory of algebraically closed fields of characteristic zero (like $\mathbb C$). (We won't prove these results here).

But the most powerful foundational theories like Peano arithmetic and ZFC both turn out to be incomplete. In this part we give a brief introduction to Godel's Incompleteness Theorem, which is a very general result that explains why this must be the case.

### 8. Definability, absoluteness, and decidability

Before we can discuss the incompleteness theorem, we need to introduce the notions of definability and decidability.

Beginning with definability, we first recall the following definition.

**Definition** Let $\mathcal A$ be a structure.

* A subset $B\subset A$ is *definable* if there is a formula $\phi(x)$ such that $b\in B\iff\mathcal A\models\phi(b)$.
* An $n$-ary relation $R\subset A^n$ is *definable* if there is a formula $\phi(x_1,\ldots,x_n)$ such that $(a_1,\ldots,a_n)\in R\iff\mathcal A\models\phi(a_1,\ldots,a_n)$.
* An $n$-ary function $f\colon A^n\to A$ is *definable* there is a formula $\phi(x_1,\ldots,x_n,y)$ such that $f(a_1,\ldots,a_n)=b\iff\mathcal A\models\phi(a_1,\ldots,a_n,b)$.
* An element $a\in A$ is *definable* if $\{a\}$ is definable.

**Example** Let $\mathcal A=(\mathbb N;+)$. Then $0$ is definable using the formula $x+x=x$, and $<$ is definable using the formula $(\exists z)x+z=y$. We invite the reader to show that $1$ is definable and in fact every element of $\mathbb N$ is definable. (It's also worth thinking about the harder question: is $\times$ definable?)

**Definition** Let $T$ be an $\mathcal L$-theory, and $\phi$ a formula with free variables $x_1,\ldots,x_n$. Let $\mathcal L'=\mathcal L\cup\lbrace R\rbrace$, where $R$ is a new relation symbol. The *expansion by definitions* of $T$ with $\phi$ is the $\mathcal L'$-theory $T'=T\cup\set{\phi(x_1,\ldots,x_n)\iff R(x_1,\ldots,x_n)}$.

It is not difficult to show using a kind of surgery on deductions that if $T'$ is an expansion by definitions of $T$, then $T,T'$ prove exactly the same $\mathcal L$-sentences. Moreover if $\phi'$ is any $\mathcal L'$-formula then $T'$ proves that $\phi'$ equivalent to an $\mathcal L$-formula $\phi$. Finally, if $\mathcal A$ is any model of $T$ then $\mathcal A$ can be made into a model of $T'$ by interpreting the symbols of $\mathcal L'$ according to their definitions.

**Example** Continuing the example above, the structure $(\mathbb N;+,<,0,1)$ is an expansion of the structure $(\mathbb N;+)$ using the definitions provided. In this sense it contains no more information than $(\mathbb N;+)$.

In the rest of this section we study definability in models of set theory. That is, we will return to our favorite theory ZFC and its sub-theories. Something potentially confusing happens when we study models of set theory that doesn't happen with other theories: we can try to use a set with its true $\epsilon$ relation as a model of set theory.

**Definition** Let $A$ be any set. Then $A$ gives rise to a *set model* $(A;\epsilon)$ with domain $A$ and binary relation $\epsilon$.

When we work with set models, we skip the structure notation $\mathcal A=(A;\epsilon)$ and simply write $A$. Of course most set models will not satisfy all of ZFC, but some sub-theory of ZFC.

As Extensionality is perhaps the most important axiom of ZFC, we would like our set models to satisfy Extensionality. We invite the reader to check that $A$ satisfies Extensionality if and only if it is a transitive set. (Recall that $A$ is a *transitive set* if whenever $x\in y\in A$ we have $x\in A$.)

Other axioms of ZFC are still far from guaranteed. For instance the transitive set $\omega$ doesn't satisfy Pairing, because for instance the pair $\lbrace1,2\rbrace$ isn't in $\omega$.

One of the most useful set models is HF, the set of hereditarily finite sets. (In references, this may also be denoted as $V_\omega$ or $\mathcal R_\omega$.) It is an exercise to check that HF satisfies all the axioms of ZFC except Infinity. Similarly the set model HC consisting of the hereditarily countable sets satisfies all the axioms of ZFC except Power Set.

When $A,B$ are set models and $A\subset B$, both models believe they are talking about some of the same objects (they share the elements of $A$ in common), but they may disagree about properties of these objects. For example consider $\mathbb N$ and HF. We have $\mathbb N\subset HF$. Both these set models agree on which object is the empty set, but they disagree on whether $\epsilon$ is a linear order or not. An even worse example is $\set{3,4,5,\ldots}$, which disagrees with $\mathbb N$ and HF about which object is the empty set!

**Definition** Let $A,B$ be sets such that $A\subset B$. A formula $\phi(x_1,\ldots,x_n)$ is *absolute* between $A$ and $B$ if for all $(a_1,\ldots,a_n)\in A^n$ we have $A\models\phi(a_1,\ldots,a_n)\iff B\models\phi(a_1,\ldots,a_n)$.

Which formulas are absolute between which set models? This is a complicated question in general, but there is a large class of formulas that is absolute between any two set models which are transitive.

**Definition** A formula $\phi$ is called a *$\Delta_0$-formula* if its quantifiers are bounded, that is, every occurrence of $\exists$ is of the form $\exists y\in z$ and every occurrence of $\forall$ is of the form $\forall y\in z$.

The notation $\exists y\in z$ and $\forall y\in z$ aren't technically part of our first order logic. Instead these are abbreviations: $(\exists y\in z)\cdots$ is short for $(\exists y)y\in z\wedge\cdots$, and $(\forall y\in z)\cdots$ is short for $(\forall y)y\in z\rightarrow\cdots$.

**Example** The statement that $x$ is an ordered pair may be expressed as a $\Delta_0$-formula. One needs to say something like $(\exists a)(\exists b) x=(a,b)$, but these quantifiers are not bounded. In fact $a,b$ are found somewhere inside the structure of $x$: $(\exists y\in x)(\exists z\in x)(\exists a\in z)(\exists b\in z)x=\lbrace y,z\rbrace\wedge y=\lbrace a\rbrace\wedge z=\lbrace a,b\rbrace$.

On the other hand, the proposition that $x$ is a power set of another set cannot (apparently) be expressed as a $\Delta_0$-formula. Here one wishes to let $\phi(x)$ say $(\exists y)(\forall z)(z\in y\leftrightarrow z\subset x)$ but these quantifiers are unbounded and in fact cannot be replaced by bounded quantifiers.

**Theorem** If $A,B$ are transitive sets and $A\subset B$, then for any $\Delta_0$-formula $\phi$ we have that $\phi$ is absolute between $A$ and $B$.

*Proof*: We use induction on the complexity of $\phi$. If $\phi$ is atomic then it is of the form $x=y$ or $x\in y$. In each case the absoluteness holds because both $A$ and $B$ are using the true equality and element relations.

If $\phi$ is $\neg\alpha$ then the inductive hypothesis for $\alpha$ clearly gives the corresponding statement for $\phi$. A similar argument holds for the binary connectives.

If $\phi$ is $(\exists x\in y)\alpha(x,y)$ and the statement is true of $\alpha$ then we have:

$$\begin{aligned}
A\models (\exists x\in a)\ \alpha(x,a)
  &\iff A\models (\exists x)\ x\in a\wedge\alpha(x,a)\\
  &\iff (\exists a'\in A)\ A\models a'\in a\wedge\alpha(a',a)\\
  &\iff (\exists a'\in B)\ B\models a'\in a\wedge\alpha(a',a)\\
  &\iff B\models (\exists x)\ x\in a\wedge\alpha(x,a)\\
  &\iff B\models (\exists x\in a)\ \alpha(x,a)
\end{aligned}$$

Here in the backwards direction we are using transitivity to say that if $a'\in B$ and we require $a'\in a\in A$, then $a'\in A$. $\blacksquare$

#### Decidability

Let us now work with the set model HF. Informally, we say that $A$ is *decidable* if there is a procedure that decides for any given $a\in HF$ whether $x\in A$ or $x\notin A$. In other words, there should be an algorithm or computer program which takes input $x$ and halts and outputs Yes if $x\in A$ and halts and outputs No if $x\notin A$.

For example, if $\phi(x)$ is a $\Delta_0$-formula, let $A=\set{a\in HF:A\models\phi(a)}$ be the set corresponding $\Delta_0$-definable subset. Then $A$ is very simple in the sense that there is a natural decision procedure to decide whether or not $a\in A$. One simply steps through the formula testing its conditions, and each time one encounters a bounded quantifier, one must initiate a finite search. Note that this wouldn't work for unbounded quantifiers, because a naive infinite search will never terminate.

On the other hand, there are sets that are intuitively decidable but not $\Delta_0$-definable. For example, let $A$ be the set of even natural numbers. Then there is clearly a decision procedure for $A$: given $a$ first check whether $a\in\mathbb N$ (that is, $a$ is totally ordered by $\in$ and a transitive set). Then mark off elements in pairs until you have $0$ or $1$ elements left over. But $A$ is not $\Delta_0$-definable. To show this, note that if it were, then since $\mathbb N\subset HF$ is transitive, $A$ would be definable in $\mathbb N$ using only $\in$.

But this is impossible. We have seen using compactness that $\mathrm{Th}(\mathbb N)$ has a model $\mathcal N$ with "nonstandard" elements. In such a model, $A^{\mathcal N}$ still occupies "every other" standard and nonstandard element. But the model has an automorphism $f$ that shifts every non-standard element one unit to the right. Since $f(A^{\mathcal N})\neq A^{\mathcal N}$, we must have that $A^{\mathcal N}$ is not definable and finally that $A$ is not definable.

The next definition helps us go beyond $\Delta_0$ to further levels of definability.

**Definition** A formula $\phi$ is $\Sigma_1$ if it is of the form $\exists y\alpha$, where $\alpha$ is $\Delta_0$. A formula $\phi$ is $\Pi_1$ if it is of the form $\forall y\alpha$, where $\alpha$ is $\Delta_0$.

We remark that it is also permitted to use several quantifiers of the same type, so if $\alpha$ is $\Delta_0$ then $\exists y\exists z\alpha$ is $\Sigma_1$ too. But it's technically not necessary because we can always replace a double quantifier with a single quantifier over a pair $(y,z)$. We invite the reader to elaborate these details.

**Definition** A subset $A$ of HF is *$\Delta_1$-definable* if it is both $\Sigma_1$-definable and $\Pi_1$-definable.

In fact there is a whole hierarchy of $\Sigma_n$, $\Pi_n$, and $\Delta_n$ definability called the arithmetical hierarchy, but we don't need to pursue this any further.

**Example** Let $E$ be the set of even natural numbers. Then $E$ is a $\Delta_1$-definable subset of HF. To see this, first we have already said that the property of being a natural number is $\Delta_0$-definable in HF. Then $E$ is $\Sigma_1$-definable since $n\in E$ iff there exists an equivalence relation on $n$ such that every class has cardinality $2$. Furthermore the set of odd natural numbers $\mathbb N\setminus E$ is $\Sigma_1$-definable using a similar technique. It follows using complements that $E$ is $\Pi_1$-definable, and therefore $\Delta_1$-definable.

Like the $\Delta_0$-formulas, the $\Delta_1$-definable formulas enjoy a degree of absoluteness.

**Proposition** Let $A,B$ be transitive sets and $A\subset B$. If $\phi$ is a $\Sigma_1$ sentence and $A\models\phi$ then $B\models\phi$. If $\phi$ is a $\Pi_1$ sentence and $B\models\phi$ then $A\models\phi$. If $\phi$ is $\Sigma_1$, $\psi$ is $\Pi_1$, and both $A,B$ satisfy $\phi\leftrightarrow\psi$, then $\phi,\psi$ are absolute between $A$ and $B$.

We invite the reader to complete the details of this proposition.

Like the $\Delta_0$-definable sets, the $\Delta_1$-definable sets are decidable in the informal sense, but using the following more complex procedure. Suppose that $A$ is defined both by $\exists y\alpha(x,y)$ and by $\forall y\beta(x,y)$, where $\alpha,\beta$ are $\Delta_0$-formulas. The second definition means that $A^c$ is defined by $\exists y\neg\beta(x,y)$. Our procedure takes an input element $a\in HF$, and runs through all possible values of $b$. Each time it uses the procedure for $\Delta_0$-formulas to check whether $HF\models\alpha(a,b)$ and whether $HF\models\neg\beta(a,b)$. Since $A$ and $A^c$ are complementary, one of these possibilities must eventually be true, at which point we can halt and output Yes or No depending on whether it was $\alpha$ or $\neg\beta$. Note that this procedure will have to terminate, but our description provides no insight as to when it will do so.

Conversely, if a set $A$ is decidable by some procedure, then $A$ should be $\Delta_1$-definable. To see this, we observe that any run of the procedure should leave a finite record of its steps and its state at every step. Such a record can be coded as an element of HF. Thus we can say that $a\in A$ iff there exists a code for a run of the procedure such that the input was $a$ and the output was Yes. And we can say that $a\in A$ iff for all codes for a run of the procedure, if the input was $a$, then the output was Yes.

This informal argument leads to the following historical statement.

**Church–Turing Thesis** A subset of the natural numbers (or for us, HF) is decidable by a finitary procedure if and only if it is $\Delta_1$-definable.

In other words, all "reasonable" notions of a finitary procedure should be equivalent to one another. The list of equivalent notions is long and includes: decidable by a Turing machine, decidable by a python program, definable by recursion, and $\Delta_1$-definability. Since all these choices lead to the same concept, the notion of decidable must be very important!

For this class we make the thesis into our formal definition.

**Definition** A subset $A$ of HF is *decidable* if it is $\Delta_1$-definable.

We close with the following useful properties of the class of decidable sets.

**Proposition** The decidable sets of HF are closed under boolean operations and bounded quantification.

*Proof*: It suffices to show that $\Delta_1$-definitions are closed under negation, conjunction, disjunction, and bounded quantification.

Complementation is clear because $\Sigma_1$ and $\Pi_1$ are dual to one another. For disjunctions observe that $\exists x\alpha(x)\wedge\exists x\beta(x)$ is equivalent to $\exists x\exists y\alpha(x)\wedge\beta(y)$, and similarly for $\forall$. Yet another similar argument holds for conjunctions.

For bounded quantification, we will show that $\Sigma_1$ is closed under bounded quantification. The argument for $\Pi_1$ is similar, and the fact for $\Delta_1$ follows. For this, first observe that $\exists x\in y\exists z\alpha$ is equivalent to $\exists z\exists x\in y\alpha$ which is clearly $\Sigma_1$. Next we claim that $\forall x\in y\exists z\alpha$ is equivalent to $\exists u\forall x\in y\exists z\in u\alpha$. The backward implication is trivial. For the forward implication we create a set $u$ which contains a witness $z_x$ for all possible $x\in y$. $\blacksquare$

### 9. Computable functions, recursion, and undecidable sets

In the previous section we introduced decidability for sets. The next logical step is to study functions.

**Definition** A function $f\colon HF\to HF$ is *computable* if and only if it is decidable, that is, $\Delta_1$-definable when considered as a set of pairs.

In practice the terms decidable and computable are often interchanged, but we will typically say decidable when speaking of sets, and computable when speaking of functions. Both terms are correct.

This may lead one to ask whether studying computable functions is any different from studying decidable sets. The following shows computable functions are a nice special case.

**Proposition** If $f$ is a $\Sigma_1$-definable function with domain HF, then $f$ is computable.

*Proof*: Suppose $f$ is $\Sigma_1$ definable. Then there exists a $\Delta_0$-formula $\alpha(x,y,z)$ such that $f(a)=b$ iff $HF\models(\exists z)\alpha(a,b,z)$. Then using the property that on any input $a$, a function always has a unique output $b$, we also have $f(a)=b$ iff $HF\models(\forall z)(\forall y)(\alpha(a,y,z)\to y=b)$. $\blacksquare$

We have studied the informal statement that the decidable sets are those $A$ such that there exists a procedure which on input $a$ decides whether $a\in A$. We now make the informal statement that the computable functions are those $f$ such that there exists a procedure which on input $a$ outputs $f(a)$.

To see this equivalence, first suppose $f$ is computable. Then we can create a procedure which, on input $a$ (in the domain of $f$), searches through all possible values $b$ and uses the $\Delta_1$-definability of $f$ to test whether $(a,b)\in f$. Since $f$ is a function, we know that such a $b$ will eventually be found, upon which the procedure halts with output $b$.

Conversely, suppose there is a procedure for evaluating $f(a)$. Then $f$ is $\Sigma_1$ because $(a,b)\in f$ if and only if there exists a code for a run of the procedure such that the input is $a$ and the output is $b$. Since any $\Sigma_1$ function is automatically $\Delta_1$, we conclude $f$ is computable.

**Example** Suppose $A$ is a decidable set. Then the *characteristic function* $\chi_A$ of $A$ is a computable function. Indeed $(x,i)\in\chi_A$ if and only if $i=1$ and $x\in A$ or else $i=0$ and $x\notin A$. This statement is a boolean combination of $\Delta_1$-formulas.

We invite the reader to check that the converse is true, that is, if some characteristic function $\chi_A$ is computable then $A$ is decidable.

**Example** Let $f$ be the cardinality function $f(x)=\vert x\vert$. Then $f$ is computable. Indeed, $f$ is $\Sigma_1$-definable because $\vert a\vert=n$ iff $n\in\omega$ and there exists a bijection between $a$ and $n$. We invite to the reader to check that these statements can be formalised in a $\Sigma_1$ fashion. Since $f$ is a function, it is automatically computable by the previous proposition.

More substantial examples of computable functions are usually defined by recursion. For instance, we have seen how $+$ can be defined by iteratively adding $1$, and $\times$ can be defined by iteratively adding. The set theory recursion theorem simply states that these functions exist. The computable recursion theorem states that if the recursive definition is computable, then the result is computable too.

**Theorem** (The basic computable recursion theorem) If $G\colon\mathbb N^{<\omega}\to\mathbb N$ is computable, then there exists a computable function $F\colon\mathbb N\to\mathbb N$ such that $F(n)=G(F\restriction n)$.

*Proof idea*: For the set theory recursion theorem, we prove $F$ exists using the Separation axiom: $F$ is the set of pairs $(n,m)$ such that there exists a natural number $N$ and a function $f$ with domain $N$ such that $f(i)=G(f\restriction i)$ for all $i<N$ and $f(n)=m$. One checks that this defines a function whose domain is all of $\mathbb N$. Moreover $F$ is unique.

For the present proof, we need only observe that the definition of $F$ from the previous paragraph is in fact a $\Sigma_1$ definition. Then, since any $\Sigma_1$ function is $\Delta_1$, we conclude that $F$ is computable. $\blacksquare$

Similarly, there is a recursion theorem for functions of two variables. That is, we can show a function $F(m,n)$ is computable by defining it in terms of its earlier values $F(i,j)$ where $i\leq m$, $j\leq n$, and $(i,j)\neq(m,n)$. In particular it's possible to show the functions $+$ and $\times$ are computable.

There is also a recursion theorem along $\in$. Here we can show a function $F:HF\to HF$ is computable by defining $F(x)$ in terms of $F(y)$ for $y\in x$. For example the *rank function* on HF defined by $\mathrm{rk}(x)=\max_{y\in x}\mathrm{rk}(y)+1$ is a computable function.

Lastly, there is a version of the recursion theorem along well-formed formulas. Here we regard well-formed formulas as elements of HF. To do this we can fix numerical codes for every logical symbol and for any finite signature $\mathcal L$. We code an expression by an ordered tuple of codes for symbols.

Let $W\subset HF$ consisting of just the codes for the well-formed formulas. Then $W$ is decidable using a version of the recursion theorem.

Next let $S$ (for "satisfaction") consist al all ordered pairs $(p,a)$ where $p$ is a code for a $\Delta_0$-formula $\phi(x)$, $a\in HF$, and $HF\models\phi(a)$. Then $S$ is once again decidable using a version of the recursion theorem. Here we are constructing a function $F$ from pairs $(p,a)$ to $\lbrace T,F\rbrace$ (coded as $\lbrace1,0\rbrace$) in terms of the sub-formulas of $p$ by formalising the definition of $\models$.

#### Undecidable sets

We have now given much thought to what is decidable, and what is computable, and how to construct decidable sets and computable functions. What kinds of sets are not decidable? We first begin with the following.

**Theorem** There exists a set which is $\Sigma_1$-definable but not $\Delta_1$-definable.

This of course justifies giving different names to $\Delta_1$ and $\Sigma_1$ in the first place. To prove it, we will first show that there is a $\Sigma_1$-definable set which is *universal* in the sense that all other $\Sigma_1$-definable sets can be obtained from that one. We will then prove that a universal $\Sigma_1$-definable set cannot be $\Delta_1$-definable.

**Lemma** There exists a $\Sigma_1$-definable set $U\subset HF\times HF$ such that for every $\Sigma_1$-definable set $A\subset HF$ there exists $r\in HF$ such that $A=\set{a:(r,a)\in U}$.

*Proof of Lemma*: Let $V$ be the set of all triples $(p,a,b)$ such that $p$ is a code for a $\Delta_0$-formula $\phi(x,y)$ and $HF\models\phi(a,b)$. Then $V$ is $\Delta_1$-definable by the recursion argument from the previous section. Next let $U$ be the set of all pairs $(p,a)$ such that $(\exists b)(p,a,b)\in V$. Then $U$ is clearly $\Sigma_1$-definable.

Now if $A$ is any $\Sigma_1$-definable set, then $A$ is definable by some formula $\exists y\phi(x,y)$ where $\phi$ is a $\Delta_0$-formula. Letting $p$ be a code for $\phi$, we have that $A$ is precisely equal to $\set{a:(p,a)\in U}$, as desired. $\blacksquare$

Intuitively, we can think of $U$ as a $2$-dimensional set where the $\Sigma_1$-definable sets make up the columns of $U$.

To prove the theorem, we once again return to the diagonalization idea of Russell and Cantor.

*Proof of Theorem*. Let $U$ be the universal $\Sigma_1$ set constructed in the Lemma. Let $D=\set{a\in HF:(a,a)\notin U}$. Then the definition of $D$ is clearly $\Pi_1$-definable, due to the negation and the $U$. On the other hand, due to its definition, $D$ cannot appear as a column of $U$. Since all the $\Sigma_1$-definable sets appear as columns of $U$, we must conclude that $D$ is not $\Sigma_1$-definable.

Letting $A=HF\setminus D$, we have that $A$ is $\Sigma_1$-definable and not $\Pi_1$-definable. In particular, $A$ is $\Sigma_1$-definable but not $\Delta_1$-definable, as desired. $\blacksquare$

While a universal set is usually the first place one would look for an example of an undecidable set, it is not very natural in the sense that it would not arise in practice. We next conclude this section with one of the most famous and naturally occurring examples of an undecidable set.

In the following result, fix any model of computation you prefer, and fix some way of coding procedures in that model as elements of HF. For example if you like python programs, you can code the python tokens (if, then, for, etc) and other symbols (x, y, etc) as natural numbers, and code a python program as a tuple of natural numbers. For this discussion assume the program has no inputs or outputs, it simply runs its instructions until it reaches a halt command. Some python programs reach a halt command, while other progrms never reach a halt command and end up running forever. We let $H\subset HF$ consist of the set of codes for python programs that halt.

**Theorem** The set $H$ of codes for halting programs is undecidable.

*Proof*: Let $A\subset HF$ be a set which is $\Sigma_1$-definable but not $\Delta_1$-definable. Let $\phi$ be a $\Delta_0$-formula such that $a\in A$ iff $\exists y\phi(a,y)$. For each $a$ let $h_a$ be a code for the program which searches through all possible $b\in HF$ until it finds one such that $HF\models\phi(a,b)$. Then the function $a\mapsto h_a$ is computable (for example we can write general such program $h_z$, and given any $a$, substitute $a$ for $z$ in the program code). Now we have $a\in A$ iff $h_a\in H$. Thus if $H$ were $\Delta_1$, then $A$ would be $\Delta_1$ too, a contradiction. $\blacksquare$

In this proof, we defined a function $r\colon HF\to HF$ with the property that $a\in A\iff r(a)\in H$. Such a function is called a *reduction* from $A$ to $H$. When there exists a computable reduction from $A$ to $B$ we sometimes write $A\leq B$ because it says in some sense that the complexity of $A$ is bounded above by the complexity of $B$. In general, if one wishes to prove that a given set $B$ is undecidable, the most common technique is to find a computable reduction function from some known undecidable set $A$ to $B$.

### 10. Decidability in logic and incompleteness

In this section we apply our understanding of diagonalization and undecidability in the setting of theories and deductions. The result will be Godel's incompleteness theorems.

We have said that if $\phi$ is a well-formed formula we can view it as an element of HF using any standard coding method. Thus if $T$ is a theory, we can view it as a subset of HF, and ask whether $T$ is decidable or not. Most of the theories that we have discussed in this course are decidable theories, because we listed the axioms in a straightforward way. But exceptions may occur when we use indirect constructions to define $T$, such as $T=\mathrm{Th}(\mathcal A)$ or $T=\bar {T_0}$. Another indirect construction is the following:

**Definition** For any theory $T$ we let $T^\vdash=\set{\sigma:T\vdash\sigma}$. We say $T^\vdash$ is the *deductive closure* of $T$.

If $T$ is decidable, then $T^\vdash$ is $\Sigma_1$, because $\sigma\in T^\vdash$ iff there exists a code for a deduction from $T$ of $\sigma$. We invite the reader to carry out the details of this justification. However in general it is a question whether $T^\vdash$ is decidable.

For example, ZFC is a decidable theory. Most of the axioms of ZFC are single sentences. The Separation and Replacement axioms are axiom schemes, which say that for any formula $\phi(x)$ a certain sentence $\sigma_\phi$ involving $\phi(x)$ is true. Nevertheless these axiom schemes are templates that are easy to recognise. That is, given a sentence $\sigma$, we can imagine a simple procedure to decide whether $\sigma$ is an instance of the Separation or Replacement axiom or not.

But it is much more difficult to decide whether $\sigma$ is in $\mathrm{ZFC}^\vdash$ (that is, $\sigma$ is a *theorem* of ZFC), because this appears to require an unbounded search over all possible deductions. In fact, we will show that $\mathrm{ZFC}^\vdash$ is *undecidable*. Whether that's surprising to you or not depends on your point of view. ZFC is powerful enough to settle nearly all open problems in classical mathematics. Thus if $\mathrm{ZFC}^\vdash$ were decidable, that would mean humans and our automated theorem provers should be able to settle nearly all open problems in mathematics.

Of course you may feel that studying ZFC is rather specific, since we could always debate, add, and subtract some of the axioms. In the rest of the section, it will be sufficient to work with the following much more basic theory.

**Definition** The theory CST, or *core set theory*, consists of Extensionality, Pairing, Union, Separation, and Foundation.

This theory is weak compared with ZFC, particularly because it doesn't imply the existence of infinite sets. CST is strong enough to do finite set theory, including establishing most properties of HF and of the natural numbers. The strength of CST is similar to that of Peano Arithmetic, which we recall is the usual axioms of the natural numbers with $+,\cdot$ including induction.

**Theorem** (First incompleteness theorem) Let $T$ be a consistent extension of CST. Then $T^\vdash$ is undecidable.

The proof of the first incompleteness theorem consists of two lemmas. The first lemma will show that we can "represent" decidable subsets of HF inside the theory $T$ itself. The second lemma will use a diagonalization argument similar to the ones used in Russell's paradox, Cantor's uncountability theorem, and the undecidability of the halting problem.

To begin with the first part, we first recall that every element $a\in HF$ is $\Delta_0$-definable. That is, for any $a\in HF$ there exists a $\Delta_0$-formula $\delta_a(x)$ such that $b=a$ iff $HF\models\delta_a(b)$. This may be proved by induction on the construction of $a$, and we invite the reader to carry out the details.

Thus we can write formulas about elements of HF without needing to add constant symbols to our theory. The situation is similar to that of arithmetic where we can write formulas about natural numbers by referring to $n$ as the $n^\textrm{th}$ least element of the structure.

**Definition** Let $T$ be a theory as above.

* Given a formula $\phi(x)$, and an element $a\in HF$, we write $T\vdash\phi(\langle a\rangle)$ if $T\vdash\exists x\delta_a(x)\wedge\phi(x)$.

* Given a subset $A\subset HF$, we say $A$ is *representable* in $T$ if there exists a formula $\phi$ such that $a\in A$ if and only if $T\vdash\phi(\langle a\rangle)$.

We are now ready to state the first lemma.

**Lemma** Let $T$ be a consistent extension of CST. Then every $\Delta_1$-definable set is representable in $T$.

*Proof*: We start with the $\Delta_0$-definable sets. Let $A$ be a $\Delta_0$-definable set and let $\alpha(x)$ be a $\Delta_0$-formula such that $a\in A$ iff $HF\models\phi(a)$. We claim that $HF\models\phi(a)$ iff $CST\vdash\phi(\langle a\rangle)$. (This means $A$ is represented in any such theory $T$ by the same formula $\alpha$ that was used to define it.)

To prove this claim we begin with the atomic and negated atomic formulas. The following four statements may be proved by simultaneous induction on the construction of $a,b$:

* $a\in b$ iff $CST\vdash\langle a\rangle\in\langle b\rangle$
* $\neg a\in b$ iff $CST\vdash\neg\langle a\rangle\in\langle b\rangle$
* $a=b$ iff $CST\vdash\langle a\rangle=\langle b\rangle$
* $\neg a=b$ iff $CST\vdash\neg\langle a\rangle=\langle b\rangle$

For a general $\Delta_0$-formula $\alpha$ we use induction on the complexity of $\alpha$. The boolean combinations are not a problem. The bounded quantifiers $\forall x\in\langle a\rangle$ and $\exists x\in\langle a\rangle$ are also not difficult because for specific $a,b\in HF$, these always reduce to finite conjunctions and disjunctions.

<!-- Note that the equivalence $CST\vdash\sigma$ if and only if $HF\models\sigma$ is not true in general! For example, let $\sigma$ be the negation of the axiom of Infinity. Then $\sigma$ is true in HF, but CST has models of $\sigma$ and of $\neg\sigma$, so $\sigma$ is not provable from CST. -->

Now let $A$ be a $\Delta_1$-definable subset of HF, and let $\alpha,\beta$ be $\Delta_0$-formulas such that $a\in A$ iff $HF\models\exists y\alpha(a,y)$, and $a\in A$ iff $HF\models\forall z\beta(a,z)$. To represent $A$ in $T$, we cannot directly use either of the two formulas $\alpha,\beta$, because they may be consequences of $T$ without being witnessed in HF. (Another way to think of this is that they may be witnessed by nonstandard elements.) Instead we let $\psi(x)$ be the formula below:

$$\exists y\left[\alpha(x,y)\wedge\forall z((\mathrm{rk}(z)<\mathrm{rk}(y))\rightarrow\beta(x,z))\right].$$

Here we recall that the rank is defined by $\mathrm{rk}(x)=\max_{y\in x}\mathrm{rk}(y)+1$; thus $\mathrm{rk}(a)$ is a measure of the depth of the $\{\}$ symbols in $a$.

We claim that $a\in A$ iff $T\vdash\psi(\langle a\rangle)$. First assume that $a\in A$. Then there is $b\in HF$ such that $HF\models\alpha(a,b)$, and for all $c\in HF$ we have $HF\models\beta(a,c)$. Since $\alpha,\beta$ are $\Delta_0$, the previous proposition implies $CST\vdash\alpha(\langle a\rangle,\langle b\rangle)$ and $CST\vdash\beta(\langle a\rangle,\langle c\rangle)$. The requirement that $\mathrm{rk}(z)<\mathrm{rk}(y)$ amounts to a finite disjunction over all $c$ of rank less than that of $b$. Thus $CST\vdash\psi(\langle a\rangle)$, and so $T\vdash\psi(\langle a\rangle)$.

Conversely assume that $a\notin A$. We claim that $CST\vdash\neg\psi(\langle a\rangle)$, that is:

$$\forall y\left[\neg\alpha(\langle a\rangle,y)\vee\exists z((\mathrm{rk}(z)<\mathrm{rk}(y))\wedge\neg\beta(\langle a\rangle,z))\right].$$

For this, first find $c\in HF$ such that $CST\vdash\neg\beta(\langle a\rangle,\langle c\rangle)$. Next for any $y$, if $y=b\in HF$ then the first clause holds for $y$, and if not then the second clause holds with $z=c$. Now since $T$ is a consistent extension of CST, we conclude $T\nvdash\psi(\langle a\rangle)$. $\blacksquare$

We now continue to the second lemma.

**Lemma** Let $T$ be a theory such that every $\Delta_1$-definable subset of HF is representable in $T$. Then $T^\vdash$ is undecidable.

*Proof*: Assume towards a contradiction that $T^\vdash$ is decidable. Consider the set:

$$U=\set{(p,a):p\text{ is a code for a formula }\phi\text{ and }T\vdash\phi(\langle a\rangle)}.$$

Then $U$ is decidable, and since every $\Delta_1$-definable set is representable in $T$, every $\Delta_1$-definable set appears as a column of $U$. (We may say that $U$ is universal for $\Delta_1$-definable sets.) Let $D$ be the diagonal set:

$$D=\set{p:(p,p)\notin U}$$

Then due to its definition, $D$ cannot appear as a column of $U$. But  $D$ is also decidable, i.e., $D$ is $\Delta_1$-definable, and so it must appear as a column of $U$. This is a contradiction! $\blacksquare$

The two lemmas together complete the proof of the first incompleteness theorem. The following is an immediate consequence of the first incompleteness theorem, and it helps explain the name of the theorem.

**Corollary** Let $T$ be a consistent extension of CST, and assume $T$ is decidable. Then $T^\vdash$ is incomplete.

*Proof*: Since $T$ is decidable, $T^\vdash$ is $\Sigma_1$-definable, because $\sigma\in T^\vdash$ iff there exists a deduction etc. If $T^\vdash$ is complete, we have $T\vdash\sigma$ iff $T\nvdash\neg\sigma$, which shows $T^\vdash$ is $\Pi_1$-definable as well. It follows that $T^\vdash$ is decidable, but this contradicts the first incompleteness theorem. $\blacksquare$

The corollary is rather stunning, since it implies mathematicians and humanity will never know all the theorems about sets, about arithmetic or about mathematics generally. We can't simply add axioms to ZFC (such as CH etc) to obtain a decidable collection of axioms that is strong enough to prove or disprove everything.

#### The second incompleteness theorem

The corollary to the first incompleteness theorem provides conditions under which there exists a sentence that is neither provable nor disprovable from $T$. However it does not provide an example of such a sentence $\sigma$. The second incompleteness theorem helps give an explicit and relevant example of such a sentence $\sigma$ which concerns the consistency of the theory $T$ itself.

Note that we haven't yet said whether ZFC is consistent or not. We said it is an excellent foundation of mathematics, and we said it has the necessary limitation that *if* it is consistent, then the set of ZFC-theorems is undecidable. But is it consistent?

Maybe we can prove that ZFC is consistent. In fact for any theory $T$ which is decidable, $T$ is coded as a $\Delta_1$-definable subset of HF, and it is possible to construct a sentence $\mathrm{con}_T$ which asserts that there does not exist a deduction from $T$ of $\alpha\wedge\neg\alpha$. Then $\mathrm{con}_T$ asserts that $T$ is consistent.

**Theorem** (Second incompleteness theorem) Let $T$ be a consistent extension of CST, and assume $T$ is  decidable. Then $T\mathbin{\nvdash}\mathrm{con}_T$.

The theorem thus implies that if ZFC is consistent, it is not possible for ZFC to prove the sentence $\mathrm{con}_{ZFC}$. We can consider proving $\mathrm{con}_{ZFC}$ from some stronger theory $ZFC^+$, but this theory would not be able to prove $\mathrm{con}_{ZFC^+}$. Essentially, we will have to accept that we can never satisfyingly prove that our foundational theory is consistent. Even though we have used ZFC as a foundation for 100 years without encountering a contradiction, one may yet be found!

The key to the proof of the second incompleteness theorem is once again a diagonalisation lemma.

**Lemma** There exists a "diagonal" sentence $\gamma$ which is equivalent to the assertion, "there does not exist a deduction from $T$ of $\gamma$".

That is, $\gamma$ says in a self-referential way, "this sentence is not provable". It is similar the sentence from the liar paradox, which says "this sentence is false". But here, truth is replaced by deductive provability.

*Proof sketch of lemma*: We will be a little bit informal here, but give the general idea. We first claim there is a formula $\sigma(p,x)$ which is equivaent to: $p$ is a code for a formula $\phi(x)$, and there exists a deduction from $T$ of $\phi(\langle x\rangle)$. This is possible because the coding of formulas, the coding of deductions, and $T$ itself are all definable.

Now let $\psi(x)$ be the formula $\neg\sigma(x,x)$. Then we have:

$$\begin{aligned}
  \psi(\langle\psi\rangle)
  &\iff\neg\sigma(\langle\psi\rangle,\langle\psi\rangle)\\
  &\iff\text{there does not exist a deduction from $T$ of $\psi(\langle\psi\rangle)$}.
\end{aligned}$$

Letting $\gamma$ be $\psi(\langle\psi\rangle)$, we have $\gamma$ satisfies the desired property. $\blacksquare$

Observe the proof is like our previous diagonal arguments. This time, $\psi(x)$ does not appear as a "vertical section" of $\sigma(p,x)$.

*Proof of Theorem* Assume towards a contradiction that $T\vdash\mathrm{con}_T$. Let $\gamma$ be the diagonal sentence from the lemma.

We first claim that the following conditional statement is true: If $T$ is consistent, then $T\nvdash\gamma$. (That is, $\gamma$ is correct about itself!) Working by contrapositive, we wish to show: If $T\vdash\gamma$, then $T$ is inconsistent.

So suppose there exists a deduction from $T$ of $\gamma$. Then this fact can be formalised in CST, in other words, we can formulate the statement in logic that the deduction exists and is correct, and CST is strong enough to prove this statement. Therefore $CST\vdash$ "there exists a deduction from $T$ of $\gamma$". But this means precisely that $CST\vdash\neg\gamma$. Since $T$ extends CST, we conclude that $T$ is inconsistent, as desired.

Now the entire conditional from the previous paragraph (if $T$ is consistent, then $T\nvdash\gamma$) can be formalised in CST. That is, we can write a first order sentence which asserts this, and CST is strong enough to prove it. Thus $CST\vdash\mathrm{con}_T\rightarrow$ "there does not exist a deduction from $T$ of $\gamma$". This says precisely that $CST\vdash\mathrm{con}_T\rightarrow\gamma$.

Since we are assuming $T\vdash\mathrm{con}_T$, we can use modus ponens to conclude $T\vdash\gamma$. But again using the conditional from the second paragraph, this implies $T$ is inconsistent. This contradicts our hypothesis, and completes the proof. $\blacksquare$

The proof of the second incompleteness theorem gives us another method to prove the corollary to the first incompleteness theorem. If $T$ is a consistent extension of CST, and $T$ is decidable, then $\mathrm{con}_T$ is an example of a statement such that $T\nvdash\mathrm{con}_T$ and $T\nvdash\neg\mathrm{con}_T$. Thus $T^\vdash$ is incomplete.

<script>
  MathJax = {
    tex: {
      inlineMath: [['$', '$'], ['\\(', '\\)']]
    },
    macros: {
      set: ["\\{\\,#1\\,\\}",1]
    }
  };
</script>
<script id="MathJax-script" async
    src="https://cdn.jsdelivr.net/npm/mathjax@4/tex-chtml.js">
</script>
