# Source transcription — "An optimization view on tensor geometry"

## Provenance

- **Title:** An optimization view on tensor geometry
- **Author:** Muhammad Maaz
- **URL:** https://www.mmaaz.ca/writings/tensorgeometry.html
- **Page date:** December 25, 2026 (as printed on the page)
- **Fetched:** 2026-12-26
- **Source file:** `page.html`, 77,213 bytes
- **SHA-256 of `page.html`:** `0035b6dbfa432996cb72a07239400a0a3b899363654c82eb046c2a087d131ee2`
- **Transcription method:** manual transcription from the extracted page
  text, with mathematics restored to the TeX used by the page and code
  blocks preserved verbatim. Wording follows the page; only formatting
  (heading levels, display-math delimiters) has been regularized.

### Not transcribed verbatim

- **One image:** `media/tensorgeometry/implication_diagram.png`, alt text
  "Implication diagram from Ryan Williams" — a dependency/implication
  diagram reproduced from a Ryan Williams X post [10], shown in the
  Overview. It carries no argument beyond displaying claimed implications
  between the headline results; its content is not reproduced here.
- **Four inline SVG figures**, whose text labels do appear in the page
  text and are transcribed in place: (1) the weighted graph on axes
  $A, B, C$ with edge weights $1, 1, 0$ (flattening example); (2) the
  equilateral-triangle placement for the feasibility example, with
  $a = b = c = 2/3$; (3) the optimal tripod with leg lengths
  $3/8, 3/8, 3/8$ and centre $O$; (4) the Goemans–Williamson / tensor
  geometry correspondence figure (unit vectors at $120^\circ$, endpoint
  distance $\sqrt 3$, versus the tripod with legs $3/8$). None of the
  figures contains data beyond the labels transcribed.
- Page furniture (site navigation, styling) is omitted.

---

# An optimization view on tensor geometry

**Muhammad Maaz — December 25, 2026**

## Overview

Recent significant advances in mathematics have been made through a new
field of mathematics developed by an OpenAI model [1], called *tensor
geometry* [2], [3]. It is in some sense a grand unifying framework of
mathematics, as it has been used to solve several famous open problems,
including the matrix multiplication exponent [4], [5], the sunflower
conjecture [6], VP vs VNP [7], [8], and the Riemann hypothesis [9]. See
the following diagram from Ryan Williams [10]:

*[Image: implication diagram from Ryan Williams — see provenance note.]*

It seems like a very similar theory was arrived at by Levent Alpöge using
an internal Anthropic model. Before the OpenAI release of the tensor
geometry theory, Alpöge claims to have solved several problems in number
theory, but did not give a proof [11]. Later, after the OpenAI release,
he noted in a follow-up post: "yes same, strassen" [12], likely alluding
to the Strassen duality that is a key foundation for tensor geometry,
which we will discuss in this post.

Mathematicians are now attempting to understand the theory. The OpenAI
papers are not well-written, in my opinion, and the analogies seem
strained. I personally did not find them very helpful (e.g., the
analogies to communicating bits of information). I believe I have
developed a more natural understanding of the theory through the lens of
optimization (which, I admit, I am biased towards). A key concept in the
theory is the idea of a "price" of a tensor. This reminded me of the
concept of a "price" in linear programming. I then came to realize that
the theory is tightly linked to conic programming.

The overall relationship is roughly as follows. Strassen, while studying
matrix multiplication, developed a more general theory of the asymptotic
rank of tensors. His key result is a duality theorem, which I will show
is an application of conic duality. Analogous to the well-known (conic)
Farkas' lemma from optimization, we can exhibit a certificate in the dual
space to establish lower bounds on the asymptotic rank of a tensor.
OpenAI then takes this further by developing a correspondence between
dual certificates and Euclidean geometry. Namely, we can construct a dual
certificate simply by placing points in Euclidean space. Then, the
brilliant idea is that many problems have a certain tensor encoding, and
so to prove/disprove them, we can simply exhibit an appropriate dual
certificate. Of course, much machinery is involved in developing this
tensor encoding, which I will often skip over in this post. Along the
way, I also try to connect tensors to how people in AI think of tensors,
by showing code snippets using things like Einstein summation notation.

## Strassen duality

### Basics of tensors

Let's begin by fixing notation. We work over a field $\mathbb{F}$. A
tensor of order $k$ can be thought of as an array with $k$ indices. For
example, a vector is a tensor of order 1 and a matrix is a tensor of
order 2. An order-$k$ tensor can be identified with a $(k-1)$-linear map,
so a matrix encodes a linear map and an order-3 tensor encodes a bilinear
map. The shape of a tensor is the list of its dimensions, as in
$(n_1, n_2, \ldots, n_k)$. Programmers will note that this is all
analogous to NumPy arrays or PyTorch tensors.

Denote by $e_i$ the standard basis vector, with all entries $0$ except
for the $i$-th entry, which is $1$. For vectors $v_1, \ldots, v_k$,
their tensor product is defined entrywise as:

$$(v_1 \otimes \cdots \otimes v_k)_{i_1, \ldots, i_k} = (v_1)_{i_1} \cdots (v_k)_{i_k}.$$

Since the tensor $e_{i_1} \otimes \cdots \otimes e_{i_k}$ has all entries
$0$ except for a $1$ in the $(i_1, \ldots, i_k)$ entry, any tensor $T$
can be written as $T = \sum_{i_1,\ldots,i_k} T_{i_1,\ldots,i_k}
e_{i_1}\otimes\cdots\otimes e_{i_k}$.

For two order-$k$ tensors $T$ and $S$ of shapes
$(n_1, \ldots, n_k)$ and $(m_1, \ldots, m_k)$, respectively, we define
two key operations: the *direct sum* $T \oplus S$ and the *Kronecker
product* $T \otimes S$. The direct sum $T \oplus S$ is an order-$k$
tensor of shape $(n_1 + m_1, \ldots, n_k + m_k)$ obtained by placing $T$
and $S$ on disjoint index ranges:

$$
(T \oplus S)_{i_1, \ldots, i_k} = \begin{cases}
T_{i_1, \ldots, i_k} & \text{if } i_j \le n_j \text{ for all } j, \\
S_{i_1 - n_1, \ldots, i_k - n_k} & \text{if } i_j > n_j \text{ for all } j, \\
0 & \text{otherwise.}
\end{cases}
$$

The Kronecker product $T \otimes S$ is an order-$k$ tensor of shape
$(n_1 m_1, \ldots, n_k m_k)$ whose $j$-th index ranges over pairs
$(i_j, i'_j) \in \{1, \ldots, n_j\} \times \{1, \ldots, m_j\}$, defined
entrywise by

$$
(T \otimes S)_{(i_1, i'_1), \ldots, (i_k, i'_k)} = T_{i_1, \ldots, i_k} \, S_{i'_1, \ldots, i'_k}.
$$

For matrices (order-2 tensors), $T \oplus S$ is just the block-diagonal
matrix $\text{diag}(T, S)$, and $T \otimes S$ is the standard Kronecker
product of matrices. In NumPy, the Kronecker product is already built in
via `np.kron` (for tensors of any order), while the direct sum can be
implemented easily:

```python
# Kronecker product (built into NumPy for arbitrary order-k tensors)
T_kron_S = np.kron(T, S)

# Direct sum (not built in for arbitrary order)
def direct_sum(T, S):
    out = np.zeros(tuple(n + m for n, m in zip(T.shape, S.shape)), dtype=np.result_type(T, S))
    out[tuple(slice(0, n) for n in T.shape)] = T
    out[tuple(slice(n, None) for n in T.shape)] = S
    return out
```

In this post, we identify tensors that differ only by a permutation of
their coordinates within each dimension, since such permutations do not
affect tensor rank, so I will simply use the equals sign to identify
them.

We can now define the rank of a tensor. If a tensor $T$ can be written as
the tensor product of $k$ vectors, it is said to have rank $1$. Denote
the rank of a tensor by $R(T)$. We define it as the minimum number of
rank-1 tensors whose sum is $T$.

Note that in the order-2 case, i.e., for matrices, this coincides with
the usual definition of a rank of a matrix: the minimum number of rank-1
matrices whose sum is the matrix, or, in other words, the minimum number
of outer products of vectors needed to construct the matrix.

For example, if $T$ is order-3 and rank-$r$, then it can be written as
$T = \sum_{i=1}^r u_i \otimes v_i \otimes w_i$ for some vectors
$u_i, v_i, w_i$, and no such decomposition with fewer than $r$ terms
exists. Note that each of the summands is a rank-1 tensor.

### Motivation via matrix multiplication

Recall that a tensor represents a multilinear map. Indeed, since matrix
multiplication is a bilinear map (i.e., it is a map from
$\mathbb{F}^{n \times n} \times \mathbb{F}^{n \times n}$ to
$\mathbb{F}^{n \times n}$), it can be represented by an order-3 tensor.
It can also be thought of as a map from $\mathbb{F}^{n^2} \times
\mathbb{F}^{n^2}$ to $\mathbb{F}^{n^2}$ by flattening the matrices into
vectors. We define the tensor $M(n)$ as the order-3 tensor that encodes
matrix multiplication between two $n \times n$ matrices. For example,
$M(2)$ is the tensor that encodes the matrix multiplication of two
$2 \times 2$ matrices. We can actually write it out explicitly as:

$$
\begin{aligned}
M(2) ={} & e_1 \otimes e_1 \otimes e_1 \\
& + e_1 \otimes e_2 \otimes e_2 \\
& + e_2 \otimes e_3 \otimes e_1 \\
& + e_2 \otimes e_4 \otimes e_2 \\
& + e_3 \otimes e_1 \otimes e_3 \\
& + e_3 \otimes e_2 \otimes e_4 \\
& + e_4 \otimes e_3 \otimes e_3 \\
& + e_4 \otimes e_4 \otimes e_4.
\end{aligned}
$$

Even more explicitly, we can write it out in NumPy:

```python
M_2 = np.array([
    [
        [1, 0, 0, 0],
        [0, 1, 0, 0],
        [0, 0, 0, 0],
        [0, 0, 0, 0]
    ],
    [
        [0, 0, 0, 0],
        [0, 0, 0, 0],
        [1, 0, 0, 0],
        [0, 1, 0, 0]
    ],
    [
        [0, 0, 1, 0],
        [0, 0, 0, 1],
        [0, 0, 0, 0],
        [0, 0, 0, 0]
    ],
    [
        [0, 0, 0, 0],
        [0, 0, 0, 0],
        [0, 0, 1, 0],
        [0, 0, 0, 1]
    ]
])
```

This is a $4 \times 4 \times 4$ tensor. This tensor should be read as
follows: if the entry in $(i,j,k)$ is $1$, then it tells us to take the
product of the $i$-th entry of the first vector and the $j$-th entry of
the second vector, and then add it to the $k$-th entry of the result.
Recall that I said vectors here, but the vectors can just as easily be
flattenings of matrices. More explicitly, the above tensor can be used
to compute matrix multiplication for two $2 \times 2$ matrices as
follows:

```python
def matmul_2x2(A, B):
    return np.einsum("ijk,i,j->k", M_2, A.flatten(), B.flatten()).reshape(2,2)
```

In general, the tensor $M(n)$ can be constructed in NumPy as follows:

```python
def M(n):
    T = np.zeros((n**2, n**2, n**2), dtype=int)
    for i in range(n):
        for j in range(n):
            for k in range(n):
                T[i*n + j, j*n + k, i*n + k] = 1
    return T
```

Matrix multiplication of two $n \times n$ matrices can then be computed
as:

```python
def matmul(A, B, n):
    return np.einsum("ijk,i,j->k", M(n), A.flatten(), B.flatten()).reshape(n,n)
```

The way we wrote out $M(2)$ above shows that it can be written as the
sum of $8$ rank-1 tensors. This is not necessarily minimal: this only
shows that $R(M(2)) \le 8$. The breakthrough result of Strassen was that
the rank of $M(2)$ is actually $7$, which led to his famous algorithm
for matrix multiplication [13]. This was a major breakthrough, as it was
the first time that a sub-cubic algorithm for matrix multiplication was
discovered.

We can view the rank of a tensor as the amount of computational work
needed to compute the tensor. In this computational model, "linear" work
is free, so we don't care about adding tensors or multiplying them by
scalars. However, we wish to minimize the amount of bilinear work (i.e.,
computations involving two inputs) needed to compute the tensor.
Strassen showed the following decomposition of $M(2)$:

$$
\begin{aligned}
M(2) ={} & (e_1 + e_4) \otimes (e_1 + e_4) \otimes (e_1 + e_4) \\
& + (e_3 + e_4) \otimes e_1 \otimes (e_3 - e_4) \\
& + e_1 \otimes (e_2 - e_4) \otimes (e_2 + e_4) \\
& + e_4 \otimes (e_3 - e_1) \otimes (e_1 + e_3) \\
& + (e_1 + e_2) \otimes e_4 \otimes (e_2 - e_1) \\
& + (e_3 - e_1) \otimes (e_1 + e_2) \otimes e_4 \\
& + (e_2 - e_4) \otimes (e_3 + e_4) \otimes e_1.
\end{aligned}
$$

Observe that each of the 7 rank-1 terms requires only a single scalar
multiplication, so we only need 7 multiplications to compute $M(2)$.
This gave Strassen $R(M(2)) \leq 7$ — later, Hopcroft and Kerr [14] and
Winograd [15] showed that $R(M(2)) \geq 7$, establishing that
$R(M(2)) = 7$.

We will now make concrete the connection to the complexity of matrix
multiplication, which we denote as $O(n^\omega)$ (more precisely,
$O(n^{\omega + \epsilon})$ for every $\epsilon > 0$), where $\omega$ is
the matrix multiplication exponent. Though the name only refers to
matrix multiplication, it is actually a highly general concept as,
through various reductions, this same complexity applies to several
other computations in linear algebra, including matrix inversion,
solving linear systems, and computing determinants. Since Strassen
showed that we can multiply two $2 \times 2$ matrices with 7 operations,
then, for any $n \times n$ matrices (where $n$ is a power of 2), we can
partition the matrix into blocks of size $n/2 \times n/2$, reducing it to
seven smaller matrix multiplication problems. By applying the master
theorem, we get that $\omega \leq \log_2 7$.

Now, what if we looked at $M(4)$, or $M(8)$, or $M(16)$, etc.? We can
either recurse and write them out in terms of $M(2)$ (e.g., note that
$M(4) = M(2) \otimes M(2)$), or perhaps there is a more efficient method,
with lower rank, at some higher $n$. If we did find such a method for
any $n$, then, for all sizes larger than it, we could recurse and use
that faster method to get a better algorithm for matrix multiplication.
In general, applying the same recursive argument as with $M(2)$, we get
that $\omega \leq \log_n R(M(n))$.

Restricting ourselves to powers of 2, we can write that: $\omega \leq
\log_{2^m} R(M(2^m)) = \frac{1}{m} \log_2 R(M(2^m))$. Since $M(2^m) =
M(2)^{\otimes m}$, we get that $\omega\leq\frac{1}{m}\log_2
R(M(2)^{\otimes m})$. An important property of tensor rank is that it is
submultiplicative, i.e., $R(T \otimes S) \leq R(T) R(S)$, so that
$R(T^{\otimes m}) \leq R(T)^m$, and we can write $\omega \leq \log_2
\left( R(M(2)^{\otimes m})^{1/m} \right)$. This motivates the definition
of the *asymptotic rank* of a tensor, which is the limit:

$$
\widetilde{R}(T) = \lim_{m \to \infty} R(T^{\otimes m})^{1/m}.
$$

From this, we get $\omega \leq \log_2 \widetilde{R}(M(2))$. (I've
skipped over some analytic details here, like applying Fekete's lemma.)
There is also a reverse argument to establish the other side of the
inequality, so we conclude that:

$$
\omega = \log_2 \widetilde{R}(M(2)).
$$

This is a great result! It shows that the base-2 logarithm of the
asymptotic rank of $M(2)$ is exactly equal to the matrix multiplication
exponent. If we could compute the asymptotic rank of $M(2)$ exactly,
then we could compute the matrix multiplication exponent exactly. And
$M(2)$ is a very simple tensor, so surely this can't be that hard,
right? We shall return to this point later, after a short detour into
optimization theory, as the answer to this ends up being an optimization
problem.

### A detour into linear and conic programming

Linear programming is the classic problem of minimizing a linear
objective function subject to linear constraints, which appears in a
wide variety of applications, like network flow and resource allocation.

$$
\begin{aligned}
\min_{x \in \mathbb{R}^n} \quad & c^T x \\
\text{s.t.} \quad & Ax = b \\
\quad & x \geq 0
\end{aligned}
$$

It can be solved by noting that an optimal solution exists at a vertex
of the polyhedron when it exists, so we can traverse the vertices of the
polyhedron (Dantzig's simplex algorithm).

One of the most important features of linear programs is that with every
linear program, there is an associated linear program called the *dual*
(and the original program is called the primal). The dual of the above
linear program is:

$$
\begin{aligned}
\max_{y \in \mathbb{R}^m} \quad & b^T y \\
\text{s.t.} \quad & A^T y \leq c
\end{aligned}
$$

The dual has some remarkable properties. For one, any feasible solution
to the dual provides a lower bound on the optimal value of the primal.
This is called *weak duality*, and it motivates some industrial-grade
algorithms for solving linear programs. Furthermore, if we find primal
and dual feasible solutions with the same objective value, then we have
found an optimal solution to the primal and dual, which is called
*strong duality*. Hence, this provides a way of certifying the
optimality of a solution to the primal.

Dual variables can be interpreted as prices, sometimes called "shadow
prices". Suppose that the primal was a production problem, where we want
to minimize the cost of producing a given amount of goods. In the dual
formulation, we instead assign prices to each good, and the constraint
$A^T y \leq c$ means that the total value of the goods produced should
not exceed the cost of that production activity. Strong duality then
tells us that there always exists a valid pricing system that gives the
exact minimum production cost. The primal and dual hence give two
different views on the same production problem: one is minimizing the
cost of production, the other is maximizing the value of the production.
I point out the pricing interpretation as OpenAI's papers use the
concept of the "price" of a tensor, which we will later see is quite
analogous.

An important consequence of duality is the famous *Farkas' lemma*, which
states that exactly one of the following two systems is feasible:

$$
\begin{aligned}
Ax &= b\\
x &\geq 0
\end{aligned}
\qquad\text{or}\qquad
\begin{aligned}
A^T y &\geq 0\\
b^T y &< 0.
\end{aligned}
$$

Hence, to *certify* that the primal is infeasible, it suffices to exhibit
such a dual solution, which we call the Farkas certificate.

Conic programming is a big generalization of linear programming:

$$
\begin{aligned}
\min_{x \in \mathbb{R}^n} \quad & c^T x \\
\text{s.t.} \quad & Ax = b \\
\quad & x \in K
\end{aligned},
$$

where $K$ is a closed convex cone. A convex cone is a set that is closed
under addition and nonnegative scalar multiplication. When we set
$K = \mathbb{R}^n_+$ (the non-negative orthant), we get back linear
programming. For other choices of $K$, we get other well-known
optimization problems: e.g., when $K$ is the positive semidefinite cone,
we get semidefinite programming.

Just as in linear programming, there is a dual for conic programming.
Define the dual cone of $K$ as the set:

$$
K^* = \{ z \in \mathbb{R}^n \mid z^T x \geq 0 \text{ for all } x \in K \}.
$$

In other words, it is the set of all vectors that have a non-negative
inner product with every vector in $K$. For example, if $K$ is the
non-negative orthant, then $K^*$ is also the non-negative orthant (we
say that the non-negative orthant is self-dual). Then, the dual of the
conic program is:

$$
\begin{aligned}
\max_{y \in \mathbb{R}^m} \quad & b^T y \\
\text{s.t.} \quad & c-A^T y \in K^*
\end{aligned}
$$

Note that if we set $K=\mathbb{R}^n_+$, the dual constraint becomes
$c-A^Ty\geq0$, or equivalently $A^Ty\leq c$, recovering the dual of the
linear program introduced earlier.

There is now also a generalization of Farkas' lemma for conic
programming (assuming $A(K)$ is closed, which holds automatically when
$K$ is polyhedral or $A = I$). Exactly one of the following two systems
is feasible:

$$
\begin{aligned}
Ax &= b\\
x &\in K
\end{aligned}
\qquad\text{or}\qquad
\begin{aligned}
A^T y &\in K^*\\
b^T y &< 0.
\end{aligned}
$$

Observe again that setting $K=\mathbb{R}^n_+$ recovers Farkas' lemma for
linear programming.

A useful special case is when $A = I$, the identity matrix. Then,
Farkas' lemma gives us a dual characterization of membership in the cone
$K$:

$$
x \notin K \iff \exists y\in K^* : y^T x < 0
$$

For example, consider the non-negative orthant, and the vector
$x = (1, -1)$. Clearly, by inspection, $x \notin \mathbb{R}^2_+$. To
provide a certificate of this, we can exhibit $y = (0, 1)$, which is in
the dual cone (the non-negative orthant is self-dual). By definition of
the dual cone, every vector $x \in K$ must have $y^T x \geq 0$, but
$y^T x = -1$, so $x \notin K$.

The key takeaway here, which will be used later when we return to
asymptotic ranks, is that whenever a vector lies outside a cone, we can
find a dual certificate of this fact.

### Asymptotic tensor restriction as a conic program

We now return to studying the asymptotic rank of tensors, which we were
motivated to study due to the connection to the matrix multiplication
exponent. We first define the diagonal tensor of order-$k$ and dimension
$r$: $D_k(r) = \sum_{i=1}^r e_i^{\otimes k}$. It is the tensor of shape
$(r, \ldots, r)$ whose diagonal entries are one and zero elsewhere. For
example, $D_2(r)$ is the usual $r \times r$ identity matrix. In NumPy,
this can be constructed as:

```python
def D(k, r):
    T = np.zeros((r,) * k)
    i = np.arange(r)
    T[(i,) * k] = 1
    return T
```

We say that a tensor $S$ is a *restriction* of a tensor $T$, denoted
$S \preceq T$, if there exist linear maps $A_1, \ldots, A_k$ such that
$S = (A_1 \otimes \ldots \otimes A_k) T$. In other words, $S$ can be
obtained from $T$ by applying a linear map along each axis (for an
order-3 tensor in NumPy, this is just
`np.einsum("ijk,ai,bj,ck->abc", T, A1, A2, A3)`). To recall our earlier
discussion of computational resources needed to construct a tensor, this
means that if $S \preceq T$, then the computational cost of constructing
$S$ is at most the computational cost of constructing $T$, because we
can just construct $T$ and then apply the linear maps, which are "free"
in our computational model.

Indeed, we can define the tensor rank in terms of restrictions: the rank
of a tensor $R(T) = \min \{ r: T \preceq D_k(r) \}$. In this way, rank is
a special case of restriction, where the comparison is to the diagonal
tensor. We similarly get another definition of asymptotic rank by
plugging this into the previous definition: $\widetilde{R}(T) =
\lim_{m \to \infty} \min \{ r: T^{\otimes m} \preceq D_k(r)\}^{1/m}$.

There is a more general notion of *asymptotic restriction*. Rather than
requiring $S \preceq T$, we ask if we can obtain $S^{\otimes m}$ from
$T^{\otimes m}$, while allowing for some additional copies of
$T^{\otimes m}$. Formally, we say that $S$ is an asymptotic restriction
of $T$, denoted by $S \lesssim T$, if there exists a sequence of
positive integers $r_m$ such that: $S^{\otimes m} \preceq T^{\otimes m}
\otimes D_k(r_m)$, and $\lim_{m\to\infty} r_m^{1/m} = 1$. The diagonal
tensor $D_k(r_m)$ is a convenient way of writing that we take $r_m$
copies of $T^{\otimes m}$ and put them on the diagonal (literally the
direct sum of $r_m$ copies of $T^{\otimes m}$), and by requiring that
$\lim_{m\to\infty} r_m^{1/m} = 1$, we ensure that the number of copies of
$T^{\otimes m}$ grows subexponentially.

Asymptotic restriction satisfies several useful algebraic properties:

- *Reflexivity:* $T \lesssim T$.
- *Transitivity:* If $S \lesssim T$ and $T \lesssim U$, then $S \lesssim U$.
- *Additive monotonicity:* If $S \lesssim T$, then $S \oplus U \lesssim T \oplus U$.
- *Multiplicative monotonicity:* If $S \lesssim T$, then $S \otimes U \lesssim T \otimes U$.
- *Additive cancellation:* If $S \oplus U \lesssim T \oplus U$, then $S \lesssim T$.
- *Multiplicative cancellation:* If $S \otimes U \lesssim T \otimes U$ and $U \neq 0$, then $S \lesssim T$.

The key next step is that asymptotic restriction can be written as a
conic program: more precisely, determining if $S \lesssim T$ is
equivalent to a cone membership problem. Since asymptotic restriction is
a preorder, we can associate a cone with it. Consider for example two
vectors in Euclidean space, $x$ and $y$. The preorder $x \preceq y$
means that every coordinate of $x$ is less than or equal to the
corresponding coordinate of $y$. This can be written as the cone
membership problem: $y-x \in \mathbb{R}^n_+$, which is a cone. Another
example is the well-known Loewner order on matrices: $X \preceq Y$ means
that $Y-X$ is positive semidefinite, i.e., that $Y-X$ is in the positive
semidefinite cone. Vice versa, a cone defines a preorder.

We wish to construct an appropriate cone for asymptotic restriction. I
will skip some of the construction details here, but the essence is that
we can associate with every tensor $T$ a formal vector $[T]$, such that
the direct sum corresponds to vector addition. Formally, this is
achieved by taking an appropriate quotient space. Now, for every valid
restriction $S \lesssim T$, consider the vector $[T] - [S]$. Construct
the conical hull of all such vectors (the conical hull of a set is the
set of all finite non-negative linear combinations of its elements; if
we restrict the coefficients to sum to $1$, we get the convex hull, and
if we relax the coefficients to be any real number, we get the linear
span). Using the algebraic properties of asymptotic restriction,
including its Archimedean property, we can establish that the
appropriate closure of this conical hull, $K$, exactly characterizes the
asymptotic restriction relation:

$$
S \lesssim T \iff [T] - [S] \in K.
$$

What is the dual cone in this case? We are now working in an abstract
vector space. The dual cone $K^*$ is the set of all linear functionals
$\phi$ such that $\phi(x) \geq 0$ for all $x \in K$ (equivalently,
$\phi([S]) \leq \phi([T])$ whenever $S \lesssim T$). In the previous cone
programming section, we set the dual variables as vectors, but note that
a dual vector $y$ is itself a linear functional $y: x \mapsto y^T x$.
Similar to how the dual variables in a linear program are interpreted as
prices, we can interpret the functionals here as assigning prices to
tensors. We can summarize the analogies between general conic
programming and asymptotic restriction:

| Conic programming | Tensor restriction |
|---|---|
| Objects: Vectors $x,z\in\mathbb{R}^n$ | Tensors $S,T\in\mathcal{T}_k$ |
| Cone: $K\subseteq\mathbb{R}^n$ | $K\subseteq V$ |
| Preorder: $x\preceq_K z\iff z-x\in K$ | $S\lesssim T\iff[T]-[S]\in K$ |
| Dual variable: $y\in\mathbb{R}^n$ | $\phi:V\to\mathbb{R}$ |
| Dual feasibility: $y^Tx\geq0,\ \forall x\in K$ | $\phi(x)\geq0,\ \forall x\in K$ |
| Infeasibility certificate: $y^Tx>y^Tz$ | $\phi([S])>\phi([T])$ |

We can derive the following chain of equivalences for determining if
$S \not\lesssim T$:

$$
\begin{aligned}
S \not\lesssim T
&\iff [T] - [S] \notin K \\
&\iff \exists \phi \in K^* : \phi([T] - [S]) < 0 \\
&\iff \exists \phi \in K^* : \phi([S]) > \phi([T]).
\end{aligned}
$$

In plain words, if we want to show that $S \not\lesssim T$, we need only
find a single linear functional $\phi$ that belongs to the dual cone
$K^*$ such that it assigns a higher value to $S$ than to $T$. This is
indeed a Farkas-type certificate!

Next, we should understand what $\phi$ belong to the dual cone $K^*$. We
can show that all the functionals in $K^*$ we need to consider have the
following properties:

- *Monotonicity:* $S \preceq T \implies \phi(S) \leq \phi(T)$.
- *Additivity:* $\phi(S \oplus T) = \phi(S) + \phi(T)$.
- *Multiplicativity:* $\phi(S \otimes T) = \phi(S)\phi(T)$.
- *Normalization:* $\phi(D_k(1)) = 1$.

Notice that in the first property, monotonicity under ordinary
restriction $\preceq$ is actually enough (together with additivity and
multiplicativity, it implies monotonicity under $\lesssim$). The third
property is important, as it does not immediately follow from our prior
development, and requires some additional algebraic arguments. While not
every dual functional satisfies multiplicativity, we can show that it
suffices to consider only those that do (this is analogous to how we can
restrict our attention in a linear program to only the vertices of the
feasible region).

Strassen defines the *asymptotic spectrum* (I don't know why it is
called this exactly, and don't know if it has a connection to, e.g.,
eigenvalues), denoted by $\Delta_k$, as the set of all functions
$\phi : \mathcal{T}_k \to\mathbb{R}_{\geq0}$ satisfying the four
properties above. Each element of the spectrum is called a *spectral
point* (but recall, this is a "point" in this dual space, you should
still think of it as a function). After all this work, we arrive at the
following key result:

> **(Strassen's duality theorem)** For any two order-$k$ tensors
> $S, T \in \mathcal{T}_k$,
> $$S \lesssim T \iff \phi(S) \leq \phi(T) \quad \forall \phi \in \Delta_k.$$
> Or, equivalently,
> $$S \not\lesssim T \iff \exists \phi \in \Delta_k : \phi(S) > \phi(T).$$

For concreteness, let's consider an example of a spectral point: the
rank of the flattening of a tensor. Given a tensor $T$ of shape
$(n_1,\ldots,n_k)$, we can flatten it into a matrix of shape
$(n_1,n_2\cdots n_k)$, which we denote by $\operatorname{Flat}_1(T)$.
Define $\phi(T) = R(\operatorname{Flat}_1(T))$. It is easy to verify
that this is in the spectrum, i.e., it is monotone under linear
transformations, additive under direct sum, multiplicative under
Kronecker product, and assigns 1 to $D_k(1)$. In NumPy, we can write
this spectral point as:

```python
def rank_flattening(T):
    return np.linalg.matrix_rank(
        T.reshape(T.shape[0], -1)
    )
```

We can even use this to prove that a tensor is not an asymptotic
restriction of another. Consider the following tensors:

```python
S = np.array([
    [[1, 0],
     [0, 0]],
    [[0, 0],
     [1, 0]]
])
T = np.array([
    [[1, 0],
     [0, 1]],
    [[0, 0],
     [0, 0]]
])
```

Both tensors have ordinary and asymptotic tensor rank $2$. However, we
can show that $S \not\lesssim T$. Take the spectral point we just
defined, and evaluate it on $S$ and $T$: we get, respectively, $2$ and
$1$. So, we have exhibited a single $\phi \in \Delta_k$ such that
$\phi(S) > \phi(T)$, and therefore $S \not\lesssim T$.

To recap, asymptotic restriction is a conic feasibility problem, and so
there is a Farkas-type certificate we can use to show that a tensor is
not an asymptotic restriction of another. Similarly, asymptotic rank is
a conic optimization problem: we want the minimum value of $t$ such that
$t [D_k(1)] - [T] \in K$. Its optimum is exactly the asymptotic rank
$\widetilde{R}(T)$. Since every $\phi \in \Delta_k$ satisfies
$\phi(D_k(1)) = 1$, Strassen's duality turns the constraint
$t [D_k(1)] - [T] \in K$ into $t \geq \phi(T)$ for all
$\phi \in \Delta_k$, so the minimum $t$ is just
$\max_{\phi \in \Delta_k} \phi(T)$. Going back to our matrix
multiplication exponent, we can state that
$\omega = \max_{\phi \in \Delta_3} \log_2 \phi(M(2))$.

The natural next question is: how can we actually construct a desired
$\phi$? In the example above, we started with a spectral point, and then
post-hoc constructed an example of two tensors such that $\phi$
distinguishes them. What if we start with two tensors, and want to
search for a spectral point that distinguishes them? For this, we
explore the additional geometric structure of the asymptotic spectrum
developed by OpenAI.

## Geometrization

### Wires and logarithmic tensor prices

We are already well-familiar with the diagonal tensor $D_k(r)$, which is
the tensor of shape $(r, \ldots, r)$ whose diagonal entries are one and
zero elsewhere. We can generalize this to a diagonal tensor $D_J(r)$,
where $J$ is a set of indices, which has dimension $r$ for indices in
$J$ and dimension $1$ otherwise, and whose entries are one on the
diagonal indexed by $J$ and zero elsewhere. For example, suppose we are
working with order-3 tensors, and we call the axes $A, B, C$. Then,
$D_{\{A,B\}}(r)$ is the tensor of shape $(r, r, 1)$, where the $C$ axis
is singleton. We can write some of them out:

| Subset $J$ | Tensor | Shape |
|---|---|---|
| $\{A,B\}$ | $D_{\{A,B\}}(3)$ | $(3,3,1)$ |
| $\{A,C\}$ | $D_{\{A,C\}}(3)$ | $(3,1,3)$ |
| $\{B,C\}$ | $D_{\{B,C\}}(3)$ | $(1,3,3)$ |
| $\{A,B,C\}$ | $D_{\{A,B,C\}}(3)$ | $(3,3,3)$ |

When $J$ consists of exactly two axes, we call the resulting tensor a
*wire* between those axes.

Recall that a spectral point $\phi \in \Delta_k$ assigns a value to each
tensor. OpenAI instead works with the scaled logarithm of these values,
which it calls the *spectral price* of the tensor:
$H_\phi(T) = \gamma \log_2 \phi(T)$ where $\gamma>0$ is a constant.
Multiplicativity of spectral points then becomes additivity,
$H_\phi(S\otimes T)=H_\phi(S)+H_\phi(T)$. Also, since log is increasing,
spectral prices are monotonic under restriction. We can now define a
distance between two axes $A$ and $B$ as the price of the wire between
them of dimension 2: $d(A,B) = H_\phi(D_{\{A,B\}}(2))$.

Let me pause here for a second. What does it mean to assign a distance
to two *axes*? I had a rather hard time wrapping my head around this.
Axes are not points, they are typically drawn as infinite rays. What is
the distance between these? The answer is that you should just think of
them as abstract objects, and we are imposing a metric on them. The way
that axes are used here is just as labels, they are not coordinate axes
in a Euclidean space. This isn't necessarily something you can draw, per
se, although I have found it useful to draw them as nodes on a graph,
with edge weights corresponding to the prices of the binary wires.
Different spectral points give us different edge weights on this graph.

For concreteness, let's return to our example of a spectral point from
the previous section: the rank of the flattening along the first axis.
Consider three axes $A,B,C$, and evaluate this spectral point on their
three binary wires:

```python
D_AB = np.eye(2).reshape(2, 2, 1)
D_AC = np.eye(2).reshape(2, 1, 2)
D_BC = np.eye(2).reshape(1, 2, 2)
rank_flattening(D_AB)  # 2
rank_flattening(D_AC)  # 2
rank_flattening(D_BC)  # 1
```

Taking $\gamma=1$ and applying the base-2 logarithm, we obtain the
distances $d(A,B)=1$, $d(A,C)=1$, and $d(B,C)=0$. In this particular
geometry, axes $B$ and $C$ are at distance zero, and can therefore be
identified as the same point. Or, as I mentioned above, we can draw this
as a weighted graph:

*[Figure: weighted graph on $A, B, C$ with edge weights $d(A,B)=1$,
$d(A,C)=1$, $d(B,C)=0$.]*

We can show that this definition of distance is indeed a pseudometric (a
metric after identifying axes at distance zero): it is non-negative,
symmetric, and satisfies the triangle inequality (this can be shown by
showing $D_{\{A,C\}}(2)\preceq D_{\{A,B\}}(2)\otimes D_{\{B,C\}}(2)$ and
using the monotonicity of spectral prices). Hence, we have obtained a
metric space.

So far, we have only developed the price of wires between two axes. We
are interested in extending this to prices of diagonal tensors over
arbitrary subsets of axes. To do this, we need to understand the
geometry of the asymptotic spectrum. For a subset $J$ of tensor axes,
define $w_\phi(J) = H_\phi(D_J(2))$. When $J=\{A,B\}$, this is simply
the distance $d(A,B)$. But when $J=\{A,B,C\}$, it is a joint price
associated with all three axes. For example,
$w_\phi(\{A,B,C\}) = H_\phi(D_{\{A,B,C\}}(2))$. Are these joint prices
related to the pairwise prices? To study this relationship, we will now
develop some further geometric structure on the metric space we have
constructed.

### CAT(0) geometry

Suppose we begin with a spectral point $\phi \in \Delta_k$. We know we
can construct a metric space over $k$ points (corresponding to the
axes). The key result from OpenAI here is that this metric space can be
embedded into a *CAT(0) space*. A CAT(0) space is a generalization of
Euclidean geometry. Let a point $M$ be the midpoint of two points $A$
and $B$ on a geodesic, i.e., $d(A,M)=d(B,M)=\frac{1}{2}d(A,B)$. For any
third point $C$, the CAT(0) property gives us the following inequality:
$d(C,M)^2 \leq \frac{d(C,A)^2+d(C,B)^2}{2} - \frac{d(A,B)^2}{4}$. In
Euclidean space, this holds with equality (it is referred to as
Apollonius's theorem, and is a result of the law of cosines). In a
CAT(0) space, the distance from $C$ to the midpoint $M$ can be smaller.
CAT(0) spaces include other non-Euclidean geometries, such as hyperbolic
geometry.

The useful implication here is that we started with an arbitrary
$\phi \in \Delta_k$, and now have a CAT(0) space. This means that we can
use tools for CAT(0) spaces to derive properties of all
$\phi \in \Delta_k$. Recall our discussion on conic duality: dual
feasible solutions provide bounds on the primal problem. So, by using
the CAT(0) structure, we can pass through to proving properties of the
primal problem, as we will do.

### Euclidean geometry

Even more remarkably, in the opposite direction, OpenAI establishes a
result that says we can start with a geometry, and yield a spectral
point. Consider $k$ tensor axes and associate with each axis a point
$x_i\in\mathbb{R}^p$. We are free to choose these points, and the
dimension $p$ of the Euclidean space is entirely independent of the order
and dimensions of our tensors.

For any such placement of distinct points, there exists a spectral point
$\phi$ and $\gamma > 0$ such that
$H_\phi(D_{\{i,j\}}(2))=\|x_i-x_j\|_2$, i.e., the prices of wires between
axes $i$ and $j$ are exactly the Euclidean distances between the points.
Even more than just characterizing pairwise prices, it also applies to
arbitrary subsets $J$ of tensor axes: $w_\phi(J)=W(J)$, where $W(J)$ is
the normalized mean width of the convex hull of the points corresponding
to the axes in $J$. In particular, for three axes $A,B,C$, we obtain
$w_\phi(\{A,B,C\}) = \frac{d(A,B)+d(B,C)+d(C,A)}{2}$.

The Euclidean geometry result is useful because it allows us to
parameterize the set of spectral points. Instead of searching over an
infinite-dimensional space, we can choose carefully a finite set of
points (in some arbitrary Euclidean space, even a plane might do), and
we can ensure that a spectral point exists that matches it. This
parameterization is not complete, however, in the sense that failure to
find a Euclidean certificate does not establish feasibility of the
primal. In this sense, it is similar to sum-of-squares certificates: to
establish that a polynomial is non-negative, we can search for a
sum-of-squares decomposition, but, since every non-negative polynomial
is not necessarily a sum-of-squares, failure to find one does not
establish that the polynomial takes negative values. Another limitation
to note is that the theorem only establishes the existence of a spectral
point; it does not actually tell us how to construct it.

We can work through an explicit example of constructing a spectral point
from a Euclidean geometry. Suppose we have three axes $A,B,C$, and let
$S=D_{\{A,B,C\}}(64)$ and
$T=D_{\{A,B\}}(64)\oplus D_{\{A,C\}}(64)\oplus D_{\{B,C\}}(64)$. Our goal
is to determine whether $S \lesssim T$ by exhibiting a spectral point
such that $\phi(S) > \phi(T)$. We can construct these tensors in NumPy:

```python
r = 64
S = D(3, r)
D_AB = np.eye(r).reshape(r, r, 1)
D_AC = np.eye(r).reshape(r, 1, r)
D_BC = np.eye(r).reshape(1, r, r)
T = direct_sum(direct_sum(D_AB, D_AC), D_BC)
```

Recall that a specific example of a spectral point is the rank of the
flattening along the first axis. In fact, we can choose any axis to
flatten along, so we actually get three possible spectral points like
this. We can write them down in NumPy as follows:

```python
def rank_flattening(X, axis):
    X = np.moveaxis(X, axis, 0)
    return np.linalg.matrix_rank(X.reshape(X.shape[0], -1))
```

Let us evaluate these spectral points on $S$ and $T$:

```python
for axis in range(3):
    print(rank_flattening(S, axis),
          rank_flattening(T, axis))
# Expected output:
# 64 129
# 64 129
# 64 129
```

So, none of these can establish that $S \not\lesssim T$. Let's instead
try to use Euclidean geometry. Place the three axes at points $A,B,C$ in
$\mathbb{R}^2$, and denote their pairwise distances by $a=d(A,B)$,
$b=d(B,C)$, $c=d(A,C)$, and normalize the placement such that its
perimeter is $2$ (with $\gamma = 1$). By the Euclidean mean-width
formula, the joint price of the three axes is
$w(\{A,B,C\}) = \frac{a+b+c}{2} = 1$. Since $64 = 2^6$, we have
$D_J(64) = D_J(2)^{\otimes 6}$, and by multiplicativity
$\phi(D_J(64)) = \phi(D_J(2))^6 = 2^{6 w(J)}$. Plugging this into $S$ and
$T$ gives $\phi(S)=2^6=64$ and $\phi(T)=2^{6a}+2^{6b}+2^{6c}$. To find
$a,b,c$ such that $\phi(S) > \phi(T)$, we formulate the following
feasibility problem:

$$
\begin{aligned}
\text{find}\quad &a,b,c\geq0\\
\text{s.t.}\quad
&2^{6a}+2^{6b}+2^{6c}<64,\\
&a+b+c=2,\\
&a\leq b+c,\\
&b\leq a+c,\\
&c\leq a+b.
\end{aligned}
$$

The last three constraints are simply the triangle inequality
constraints. A feasible solution to this problem is
$a = b = c = \frac{2}{3}$. This gives us $\phi(T) = 48$.

*[Figure: triangle on $A, B, C$ with $a = 2/3$, $b = 2/3$, $c = 2/3$.]*

Let's recall what we have done here. We started with solving a
continuous feasibility problem over 3 real numbers (in fact, it is
convex). By OpenAI's Euclidean geometrization theorem, this solution
guarantees the existence of a spectral point such that
$\phi(S) > \phi(T)$. Hence, by Strassen's duality theorem, we have
established that $S \not\lesssim T$. We used a 3-variable convex
feasibility problem to solve an infinite-dimensional problem over
functionals! This is why this result is so powerful.

## The matrix multiplication exponent is $9/4$

We can now return to our initial goal: obtaining the optimal matrix
multiplication exponent. Recall the matrix multiplication tensor $M(2)$;
we want its asymptotic rank. In matrix multiplication
$C_{ik} = \sum_j A_{ij} B_{jk}$, each pair of matrices shares one index:
$j$ between $A$ and $B$, $k$ between $B$ and $C$, and $i$ between $A$
and $C$. Each shared index of size $2$ is simply a binary wire between
those two axes, so $M(2)$ is actually the Kronecker product of three
binary wires: $M(2) = D_{\{A,B\}}(2) \otimes D_{\{B,C\}}(2) \otimes
D_{\{A,C\}}(2)$. By additivity of spectral prices, $H_\phi(M(2)) =
d(A,B)+d(B,C)+d(A,C)$. In other words, the spectral price of the matrix
multiplication tensor is the perimeter of the triangle formed by the
three axes. Recall by Strassen's duality theorem, $\omega =
\max_{\phi\in\Delta_3}\log_2\phi(M(2))$, and since spectral prices are
defined as $H_\phi(T)=\gamma\log_2\phi(T)$, for some scaling constant
$\gamma>0$, and since $\phi(D_{\{A,B,C\}}(2))=2$, we have
$H_\phi(D_{\{A,B,C\}}(2))=\gamma$. Substituting this into our expression
for $\omega$, we obtain $\omega = \max_{\phi\in\Delta_3}
\frac{d(A,B)+d(B,C)+d(A,C)}{H_\phi(D_{\{A,B,C\}}(2))}$. Note that the
scaling constant cancels out.

We will attempt to establish an upper bound first. Since the primal
problem (computing rank) is a minimization problem, by weak duality,
dual feasible solutions provide lower bounds. However, by strong
duality, an upper bound on the optimum of the dual also provides an
upper bound on the optimum of the primal. If we can characterize some
properties of all dual feasible solutions, we establish an upper bound
on the rank. Take an arbitrary $\phi \in \Delta_3$. By the triangle
inequality, the pairwise distances can be written as $d(A,B) = a + b$,
$d(B,C) = b + c$, and $d(A,C) = a + c$ for three non-negative parameters
$a = \frac{d(A,B)+d(A,C)-d(B,C)}{2}$,
$b = \frac{d(A,B)+d(B,C)-d(A,C)}{2}$, and
$c = \frac{d(A,C)+d(B,C)-d(A,B)}{2}$. We can visualize these points as
lying on a tripod with leg lengths $a, b, c$ (so that the perimeter is
$2(a+b+c)$). Notice that a tripod is a tree — the simplest kind of
CAT(0) space — and this is where the CAT(0) structure from earlier pays
off: combined with some additional results from polynomial
multiplication, OpenAI uses it to establish the *tripod principle*,
which includes, among other things, the following inequality, which
holds for any $\phi \in \Delta_3$:

$$
H_\phi(D_{\{A,B,C\}}(2))
\geq a+b+c-
\left(\frac{1}{a}+\frac{1}{b}+\frac{1}{c}\right)^{-1}.
$$

By normalizing $H_\phi(D_{\{A,B,C\}}(2))=1$, we obtain the following
optimization problem (taking
$\left(\frac{1}{a}+\frac{1}{b}+\frac{1}{c}\right)^{-1} = 0$ if any of
$a, b, c$ is zero):

$$
\begin{aligned}
\max_{a,b,c\geq0}\quad & 2(a+b+c)\\
\text{s.t.}\quad
& a+b+c-
\left(\frac{1}{a}+\frac{1}{b}+\frac{1}{c}\right)^{-1}
\leq 1.
\end{aligned}
$$

The optimal value of this problem provides an upper bound on $\omega$.
Remarkably, after all of this work, we have reduced it to a convex
optimization problem over 3 variables. Even more remarkably, it can be
solved analytically. By the AM-HM inequality:

$$
\left(\frac{1}{a}+\frac{1}{b}+\frac{1}{c}\right)^{-1}
\leq \frac{a+b+c}{9}.
$$

Combining this with the constraint of our optimization problem, we
obtain:

$$
\frac{8}{9}(a+b+c)
\leq a+b+c-
\left(\frac{1}{a}+\frac{1}{b}+\frac{1}{c}\right)^{-1}
\leq 1.
$$

Thus $a+b+c\leq 9/8$ (with equality when $a = b = c = 3/8$), so our
objective is bounded above by $2(9/8)=9/4$, establishing that
$\omega \leq 9/4$. We can visualize the optimal solution by the following
tripod:

*[Figure: tripod on $A, B, C$ with centre $O$ and leg lengths
$3/8, 3/8, 3/8$.]*

The $9/4$ number seems to be arbitrary, and in fact, many were confused
as to where it came from. When asked on Twitter for any perspective on
"why" $9/4$, Sébastien Bubeck replied: "Apparently it's the
Goemans-Williamson relaxation value on an equilateral triangle" [16].
This connection was developed in great detail by Huanyi Zhou [17], but
for our purposes we will only make some broad observations.

In the Goemans-Williamson relaxation of max-cut, we associate a unit
vector $u_i$ with each vertex $i$ on a graph, and maximize the objective
$\frac14\sum_{\{i,j\}\in E}\|u_i-u_j\|^2$. In other words, we seek a
placement of unit vectors that maximizes the sum of the squared
distances between the vectors corresponding to adjacent vertices. For
the triangle graph $K_3$, the best we can do is put the three unit
vectors $120^\circ$ apart, so $u_i^T u_j = \cos(120^\circ) = -1/2$.
Then $\|u_i - u_j\|^2 = 2 - 2u_i^T u_j = 3$, so each edge adds $3/4$ to
the objective, and all three edges together give $3(3/4) = 9/4$. Note
that these unit vectors can be drawn as a tripod from the origin, where
each pair of endpoints contributes $3/4$ to the sum.

Note that these three edge contributions are exactly the same as the
pairwise spectral distances in our tripod optimization problem, where
$a = b = c = 3/8$. We can visualize this with the following
correspondence (credits to ChatGPT):

| Goemans–Williamson | Tensor geometry |
|---|---|
| Euclidean plane: unit vectors | Metric tripod: weighted paths |
| Endpoint distance: $\sqrt 3$ | Path distance from $A$ to $B$: $3/8 + 3/8 = 3/4$ |
| Edge contribution: $(\sqrt 3)^2 / 4 = 3/4$ | Objective: $2 \times (3 \times 3/8) = 9/4$ |
| Objective: $3 \times 3/4 = 9/4$ | |

Different geometries, identical optimal pairwise values:
$3/4 + 3/4 + 3/4 = 9/4$.

*[Figure: the correspondence above drawn as two tripods — unit vectors
of length $1$ at $120^\circ$ from $O$ with endpoint distance $\sqrt 3$,
and legs $3/8$ with endpoint path distance $3/4$.]*

Of course, this isn't a proof in any sense, but there is a stronger
correspondence between asymptotic rank and max-cut through the lens of
copositive programming: see the paper by Zhou [17].

Lastly, we wish to show that the $9/4$ number is indeed the optimal
matrix multiplication exponent. This is unfortunately more involved, but
I will go over the crux of the argument. Above, we essentially
constructed a relaxation of the dual problem, which gave us an upper
bound on its optimum, and therefore an upper bound on the primal (the
rank). OpenAI then shows via contradiction that this relaxation is
actually tight, i.e., there really is a spectral point
$\phi \in \Delta_3$ that achieves $a = b = c = 3/8$. Since any dual
feasible point gives a lower bound on the primal, this shows that
$\omega \geq 9/4$, and hence $\omega = 9/4$.

## Applications beyond matrix multiplication

### The sunflower conjecture

Another nice application of tensor geometry is the sunflower conjecture
from extremal combinatorics. We say that distinct sets
$S_1,\ldots,S_r$ form a *sunflower* (with $r$ petals) if every pair of
them has the exact same intersection, called the core. For example,
$\{1,2\}, \{1,3\}, \{1,4\}$ is a 3-petal sunflower with core $\{1\}$.
The sunflower conjecture says that for any fixed $r \geq 3$, there is
some constant $C_r$ (depending only on $r$) such that if you take more
than $C_r^k$ distinct sets of size $k$, you are guaranteed to find an
$r$-petal sunflower among them.

As before, we wish to reformulate the problem as a question about tensor
restrictions. For simplicity, consider a $k$-partite version of the
problem with three petals, where each set picks one element from each of
$k$ disjoint groups of size $q$. We can then represent each set as a
word of length $k$ over an alphabet of size $q$, and three distinct
words form a sunflower if, at every coordinate, their symbols are either
all equal or all distinct. Define an order-3 tensor $T$ by

$$
T_{ij\ell}=
\begin{cases}
1 & \text{if }i,j,\ell\text{ are all equal or all distinct},\\
0 & \text{otherwise}.
\end{cases}
$$

The tensor $T^{\otimes k}$ then encodes the sunflower condition across
all $k$ coordinates. If a sunflower-free family of size $N$ exists,
restricting each axis to the words in this family produces the diagonal
tensor $D_3(N)$. Hence, the existence of such a family implies the
following tensor restriction:

$$
D_3(N)\preceq T^{\otimes k}.
$$

Our primal problem is therefore to determine whether the tensor
restriction $D_3(N) \preceq T^{\otimes k}$ is feasible. By Strassen's
duality theorem, if this restriction is feasible, then for every
spectral point $\phi \in \Delta_3$, we must have
$N = \phi(D_3(N)) \leq \phi(T^{\otimes k}) = \phi(T)^k$. Since this holds
for every spectral point, we obtain the following optimization problem:

$$
\begin{aligned}
\min_{\phi} \quad & \phi(T)^k \\
\text{s.t.} \quad & \phi \in \Delta_3.
\end{aligned}
$$

Its optimal value provides an upper bound on the size of a sunflower-free
family. Hence, we want to find a spectral point that assigns as small a
value as possible to $T$.

We can construct such a spectral point using Euclidean geometrization.
Place the three axes $A,B,C$ at the vertices of an equilateral triangle
with side length $2/3$, so that its half-perimeter is $1$. By Euclidean
geometrization, there exists a spectral point $\phi \in \Delta_3$ such
that $\phi(D_{\{A,B\}}(q)) = \phi(D_{\{B,C\}}(q)) =
\phi(D_{\{A,C\}}(q)) = q^{2/3}$. Now, working over the field
$\mathbb{F}_3$, we can write our sunflower tensor entrywise as
$T_{ij\ell} = 1-\delta_{ij}-\delta_{j\ell}-\delta_{i\ell}$, where
$\delta_{ij}$ is the Kronecker delta. This works because mod $3$, if all
three indices are equal we get $1 - 3 = -2 \equiv 1$, if all three are
distinct we get $1$, and if only two are equal we get $1 - 1 = 0$. So
$T$ is just an entrywise sum of a rank-one tensor and three wires (each
extended by an all-ones vector along the third axis, and the minus signs
do not affect $\phi$). Since $X + Y \preceq X \oplus Y$, spectral points
are subadditive under entrywise sums, giving us
$\phi(T) \leq 1 + 3q^{2/3}$.

Hence, for any $N > (1+3q^{2/3})^k$, our spectral point satisfies
$\phi(D_3(N)) = N > (1+3q^{2/3})^k \geq \phi(T^{\otimes k})$. We have
therefore constructed a dual certificate establishing that
$D_3(N) \not\lesssim T^{\otimes k}$, and consequently that a
sunflower-free family of this size cannot exist. For example, with an
alphabet of size $q=64$, we obtain an upper bound of $49^k$, improving
upon the trivial upper bound of $64^k$.

This illustrates the general proof technique: encode a combinatorial
problem as a tensor restriction problem, and construct a dual
certificate through geometry. The full sunflower conjecture requires a
bound independent of the alphabet size, which OpenAI obtains using more
sophisticated tensor constructions and pricing arguments.

### The Riemann hypothesis

Of course, the most headline-grabbing application of tensor geometry is
the Riemann hypothesis (the claim that every nontrivial zero of the
Riemann zeta function has real part $1/2$). Here, OpenAI builds an
extension of the theory that they call *arithmetic tensor geometry*. I
won't go into the details here, as the number theory gets quite heavy,
but the rough idea is to argue by contradiction: if the Riemann
hypothesis fails, that produces certain irregularities in how the prime
numbers are distributed, which can be encoded into tensors with special
arithmetic structure. Extending the idea of tensor prices to this
setting then yields upper and lower bounds that clash with each other,
giving a contradiction.

Through our optimization lens, the high-level move is the same one we
have seen throughout this post: encode a supposed counterexample as a
tensor feasibility problem, and then exhibit a dual certificate showing
that it cannot exist. That said, the actual proof goes well beyond
ordinary Strassen duality and relies on a lot of extra machinery from
number theory.

## Conclusion

In this post, I gave an overview of the theory of tensor geometry from
the lens of optimization. At its core, it is based on Strassen's duality
theorem, which we saw is an extension of the duality of conic programs.
Indeed, once the asymptotic rank problem is cast as a conic program, it
is fairly straightforward to establish Strassen's duality. We then saw
that the additional geometric structure developed by OpenAI allows us to
study the asymptotic spectrum. Given an arbitrary spectral point, there
is a CAT(0) space associated with it, which allows us to prove
properties of all spectral points; in the other direction, the Euclidean
geometrization theorem allows us to choose a placement of Euclidean
points to construct a spectral point, analogous to a Farkas-type
certificate. We saw how this was used to prove the matrix multiplication
exponent, and touched slightly on how it was used to resolve the
sunflower conjecture and the Riemann hypothesis. The overarching
approach is to encode the problem as a question about tensors, and then
construct a dual certificate. Of course, I skipped over all the machinery
that is required to encode such diverse problems as the Riemann
hypothesis into a tensorial form, but I hope that this post gives good
intuition for the approach.

## References

As printed on the page. Link targets are the page's own `href`s,
recorded at fetch time; bracketed numbers are the page's.

1. OpenAI, *openai/math*, GitHub repository, 2026.
   (https://github.com/openai/math)
2. OpenAI, *Euclidean geometry in the asymptotic spectrum of tensors*,
   OpenAI Math Release preprint, November 24, 2026. (PDF:
   https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf)
3. OpenAI, *Arithmetic tensor geometry*, OpenAI Math Release preprint,
   December 11, 2026. (PDF:
   https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf)
4. OpenAI, *An Upper Bound of 9/4 for the Matrix Multiplication
   Exponent*, OpenAI Math Release preprint, October 2, 2026. (PDF:
   https://github.com/openai/math/blob/main/preprints/Matrix-Multiplication-Nine-Fourths-October-2-2026/paper.pdf)
5. OpenAI, *The matrix multiplication exponent is nine fourths*, OpenAI
   Math Release preprint, November 24, 2026. (PDF:
   https://github.com/openai/math/blob/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/paper.pdf)
6. OpenAI, *An exponential bound for sunflowers*, OpenAI Math Release
   preprint, November 24, 2026. (PDF:
   https://github.com/openai/math/blob/main/preprints/An-exponential-bound-for-sunflowers-November-24-2026/paper.pdf)
7. OpenAI, *VP and VNP are different*, OpenAI Math Release preprint,
   November 23, 2026. (PDF:
   https://github.com/openai/math/blob/main/preprints/VP-and-VNP-are-different-November-23-2026/paper.pdf)
8. OpenAI, *Paths, trees and grids separate Valiant's hierarchy*, OpenAI
   Math Release preprint, November 24, 2026. (PDF:
   https://github.com/openai/math/blob/main/preprints/Paths-trees-and-grids-separate-Valiants-hierarchy-November-24-2026/paper.pdf)
9. OpenAI, *The extended Riemann hypothesis for Dedekind zeta
   functions*, OpenAI Math Release preprint, December 11, 2026. (PDF:
   https://github.com/openai/math/blob/main/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf)
10. Ryan Williams, *A dependency graph*, X post, December 13, 2026.
    (https://x.com/rrwilliams/status/2131933206182019445)
11. Levent Alpöge, *a couple days after grh an anonymous-for-now
    colleague and i obtained the following heavily heavily using
    Claude...*, X post, December 7, 2026.
    (https://x.com/__alpoge__/status/2130080183470411888)
12. Levent Alpöge, *yes sent expert lean; yes verified compiled; ...
    yes same, strassen; ...*, X post, December 13, 2026.
    (https://x.com/__alpoge__/status/2131996806007664780)
13. Volker Strassen, *Gaussian elimination is not optimal*, Numerische
    Mathematik 13 (1969), no. 4, 354–356. (doi:10.1007/BF02165411)
14. John E. Hopcroft and Leslie R. Kerr, *On minimizing the number of
    multiplications necessary for matrix multiplication*, SIAM Journal
    on Applied Mathematics 20 (1971), no. 1, 30–36.
    (doi:10.1137/0120004)
15. Shmuel Winograd, *On multiplication of $2 \times 2$ matrices*,
    Linear Algebra and its Applications 4 (1971), no. 4, 381–388.
    (doi:10.1016/0024-3795(71)90009-7)
16. Sébastien Bubeck, *Apparently it's the Goemans-Williamson relaxation
    value on an equilateral triangle*, X post, November 25, 2026.
    (https://x.com/SebastienBubeck/status/2125406803257356501)
17. Huanyi Zhou, *Asymptotic Rank of Weighted Graph Tensors via
    Completely Positive Bounds*, arXiv preprint, October 2026.
    (arXiv:2610.34273)
