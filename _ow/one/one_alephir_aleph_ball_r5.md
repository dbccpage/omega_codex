# ONE - ALEPHIR - ALEPH - BALL

---

## PROMPT

Σ<0,1>
I<00,11>
X<01,10>
T<000,011,101,110>

L₀={I,X}; L₁={T}; L₂={T,X}
J=ab
j:00,01,10,11
f=(2,1,3,4); g=(1,2,2,5)
p=(1,0,0,0); q=(1,1,1,1)

K∈∧*L; V=J⊔H; |H|<∞
args∈V; 0,1∉V
w_K(j)=# {h:K(j,h)}
N(f,K)=Σ_j f(j)w_K(j)
B(f,K)=[N(f,K)>0]
f~ᴰ_Lg ⇔ ∀K∈∧*L: D(f,K)=D(g,K)

1<
f~ᴰ_Lg ?  D∈{N,B}; L∈{L₀,L₁,L₂}
¬~ ⇒ K?

2<
p~ᴰ_Lq ?
¬~ ⇒ K?

3<
∀finite J; f,g∈ℕ₀^(Σ^J)
~ᴺ_L ↔ ?
~ᴮ_L ↔ ?
N↔B ?

4<
T(aaa)
E<repeated args>
K<T; distinct args; fresh H>?
w_K(0),w_K(1)?
E<I>
E<X>

DPR<discovery; proof(use;derive;check); reconstruction>
A<attack> E<erase> R<residual> C<cost>
RPT<P|C|X|?>
?≠proof

---

## DEEPSEEK FLASH V4.1

```
nota<? is a question; every claim below is computed, and where a claim is not fully
     general it is marked CONDITIONAL rather than P proved>
```

## 1 — four equivalence tests

```
compute<achievable test profiles w_K, from the pp-closure of each L>
  W_0 = {0} ∪ {2^m·1_A : A = c + C_Π, Π a partition of J, C_Π = block-constant vectors}
    check<an I/X system is satisfiable iff un-frustrated; solutions = one switching class
          = 2^{#components} flips; the projection onto J is a full coset of the
          block-constant subgroup, uniformly covered ⟹ w constant on its support>
    check<no singleton is L_0-definable: every L_0-definable set is closed under j↦j⊕1>
  W_1 = {0} ∪ {2^m·1_A : A ≤ Σ^J a subgroup}
    check<pinning gadget: T(a,u,v)∧T(a,u,w)∧T(a,v,w) ⟹ u=v=w, a = u⊕v = 0; so {0} is
          definable, hence every subgroup A (pin the complement, free the A-directions)>
    check<homogeneous ⟹ 0 is always a solution ⟹ all non-empty fibres are equal cosets>
  W_2 ⊇ {0} ∪ {2^m·1_{j} : j ∈ Σ^J}
    check<unique solution: T(abc)∧X(ab)∧X(ac) ⟹ b=c, a = b⊕c = 0, b≠0, so the unique
          solution is (0,1,1); a singleton with multiplicity 1 is L_2-definable>
>
answer1<
  f=(2,1,3,4)  g=(1,2,2,5)  f−g=(1,−1,1,−1)=(e₀₀−e₁₁)+(e₀₁−e₁₀) ∈ annihilator(L₀)
  ~ᴺ_L₀  YES   (pair sums f+f̄ = g+ḡ = (6,4,4,6))
  ~ᴮ_L₀  YES   (both supports are full)
  ~ᴺ_L₁  NO    K = T(a,u,v)∧T(a,u,w)∧T(a,v,w)∧T(b,u′,v′)∧T(b,u′,w′)∧T(b,v′,w′)
               w_K = 4·1[{00}] ⟹ N(f,K)=8, N(g,K)=4
  ~ᴮ_L₁  YES   (both supports full; B cannot separate full supports in any language)
  ~ᴺ_L₂  NO    K = T(abc)∧X(ab)∧X(ac): w = 1·1[{01}] ⟹ N(f,K)=1, N(g,K)=2
  ~ᴮ_L₂  YES
>

## 2 — p=(1,0,0,0), q=(1,1,1,1)

answer2<
  ~ᴺ_L₀ NO   K=I(ab):  w(00)=1, #Sol=2        ⟹ N(p)=1, N(q)=2
  ~ᴺ_L₁ NO   K=T(abt): w(00)=1, #Sol=4        ⟹ N(p)=1, N(q)=4
  ~ᴺ_L₂ NO   K=T(abt): same                  ⟹ N(p)=1, N(q)=4
  ~ᴮ_L₀ NO   K=X(ab):  00 ∉ {01,10}           ⟹ B(p)=0, B(q)=1
  ~ᴮ_L₁ YES  all T-profiles are subgroups hence contain 0, so [w(00)>0] = [K satisfiable]
             for every K — homogeneity makes p and q B-indistinguishable
  ~ᴮ_L₂ NO   K=X(ab):  00 ∉ {01,10}           ⟹ B(p)=0, B(q)=1
>
```

## 3 — the general laws

```
theorem<general>
  ~ᴺ_L₀ ⟺ f + f̄ = g + ḡ,  where f̄(j) := f(j ⊕ 1)
    proof<use<W_0 consists of coset indicators, and every coset of every C_Π is closed
            under j ↦ j⊕1, since 1 ∈ C_Π>>
          derive<every N-test is blind to antisymmetric perturbations>
          check<span{1_A} = the complement-invariant functions; its annihilator is
                span{e_j − e_j̄}; so f ~ g ⟺ f − g is antisymmetric>
  ~ᴮ_L₀ ⟺ supp f ∪ supp f̄ = supp g ∪ supp ḡ
    check<the Π = one-block tests are hit-tests on the complement pairs {j,j̄}; these
          recover the pair-support exactly; finer Π add nothing>
  ~ᴺ_L₁ = ~ᴺ_L₂ ⟺ f = g
    check<subgroups {0,j} are available in L₁, singletons {j} in L₂; both give f(j)=g(j)>
  ~ᴮ_L₂ ⟺ supp f = supp g
  ~ᴮ_L₁ ⟺ supp f = supp g,  OR  [0 ∈ supp f and 0 ∈ supp g]
    check<if 0 ∈ supp then every subgroup is hit; if 0 ∉ supp then {0,j} hits iff j ∈ supp,
          so the support is recovered exactly>
  N ↔ B: ~ᴺ ⊆ ~ᴮ strictly, in every L
    check<B = [N>0], so equal N's give equal B's; strictness: (1,0,0,0) and (3,0,0,0) have
          equal support and unequal mass>
>
consequence<
  what separates the languages is not arity or relation count but whether a singleton is
  definable — i.e. whether the language can break the complement symmetry. L₀ cannot.
  check<L₁ ⊊ L₂ in relation types, yet ~ᴺ_L₁ = ~ᴺ_L₂: adding X buys nothing for N>
>
```

## 4 — repetition, diagonals, and what distinct arguments cost

```
compute<diagonals>
  diag(I) = ⊤        (I(aa) ⟺ a=a)
  diag(X) = ⊥        (X(aa) ⟺ a≠a)
  diag(T) = {0}      (T(aaa) ⟺ a⊕a⊕a = a = 0)
  terminal<repetition manufactures exactly the three constants ⟹ E<repeated args> loses
          direct access to ⊤, ⊥, {0}>
>
compute<K ∈ ∧*L₁, all arguments distinct, fresh H, J = {a}>
  every T with distinct arguments is homogeneous ⟹ every such K is a linear system
  ⟹ π_a K ∈ {{0},{0,1}} ⟹ w_K ∈ {(2^d,0), (2^d,2^d)}
  explicit<K = T(a,u,v)∧T(a,u,w)∧T(a,v,w), H = {u,v,w}>
    check<u=w, v=w, a = u⊕v = 0; u free ⟹ w_K(0) = 2, w_K(1) = 0>
answer4<
  w_K(0)=2, w_K(1)=0.
  E<repeated args> costs no expressive power in the linear case: e_a = (a,u,v)+(a,u,w)+(a,v,w)
  is a sum of DISTINCT triples, so a=0 survives — at the price of 3 fresh variables.
  E<I>: I(aa) = ⊤ is recoverable as the empty conjunction (multiplicity 1) — nothing lost.
  E<X>: ⊥ is recoverable as I(ab)∧X(ab) with distinct a,b — but I ∉ L₁, so within L₁
  ⊥ is recoverable as T(a,u,v)∧T(a,u,w)∧T(a,v,w)∧X(au)∧X(av) (unsatisfiable).
  What repetition really buys: MULTIPLICITY 1. T(aaa) gives w = (1,0); the de-diagonalised
  gadget gives (2,0). So repetition is a SHARING device that sets the fibre multiplicity,
  not an arity device.
>
```

## DPR

```
discovery<
  ~ᴺ_L is the kernel congruence of the linear map f ↦ (⟨f, w_K⟩)_{K∈∧*L}; it is a
  CONGRUENCE on the additive monoid ℕ₀^{Σ^J}, and it is strictly finer than the orbit
  relation of any group action. For L₀ its annihilator is exactly the antisymmetric
  functions span{e_j − e_j̄}; hence the observable content of a weight function in the
  equality/inequality language is f + f̄, and only that.
>
proof<
  use<W_0, W_1, W_2 as computed>
  derive<~ᴺ_L = ker of the evaluation map; hence a congruence>
    check<N(f+h,K) = N(f,K) + N(h,K)>
  derive<the orbit relation of f ↦ f∘γ is not a congruence>
    check<(2,0,0,0) ~ᴺ (1,1,0,0) in L₀ but these are not in one orbit: no γ gives
          f = g∘γ or g = f∘γ>
  terminal<the "content is the symmetry orbit" picture is FALSE; the correct picture is a
          linear congruence. This is the exact place where the group-theoretic reading
          over-simplifies.>
>
reconstruction<
  packet 1<recomputed from W_0: pair sums (6,4) both; supports full both>
  packet 2<recomputed: the L₁ asymmetry (p ¬~ᴺ q but p ~ᴮ q) is forced by homogeneity,
    not by any choice — every T-projection contains 0>
  packet 4<diagonals of the three relations are ⊤, ⊥, {0}; distinct-argument systems are
    homogeneous and can pin only with multiplicity ≥ 2>
>
```

## A — attack

```
A<>
  claim attacked<"~ᴺ_L is the quotient by the symmetry group of L">
  counterexample<f=(2,0,0,0), g=(1,1,0,0) in L₀>
    check<f+f̄ = (2,0,0,2) = g+ḡ ⟹ f ~ᴺ g ✓>
    check<g∘γ for γ ∈ {0,1}: g and ḡ=(0,0,1,1); neither equals f ⟹ different orbits>
  terminal<so no group orbit describes the classes; the classes are cosets of the
          antisymmetric subspace, of dimension 2^{|J|−1}. "Up to symmetry" is a strictly
          weaker claim and is refuted here.>
  second attack<is B ever finer than N?>  no: B = [N>0] gives ~ᴺ ⊆ ~ᴮ always; witnessed
    strict by (1,0,0,0) vs (3,0,0,0)>
>
```

## E — erase

```
E<erase multiplicity: keep only the support, use B in place of N>
  recover<packet 1 still decides: ~ᴮ agrees with ~ᴺ on f,g for all three L>
  fail<packet 2 collapses: p and q become B-equivalent in L₁>
  check<mass is exactly what distinguishes "the answer is pinned to one point" from "the
        answer is unconstrained" in a homogeneous language>
  terminal<counts cannot be erased; the support alone is strictly weaker. Reconstruction of
          packet 2 needs N, not B.>
>
```

## R — residual

```
R<
  smallest commitment<for L₀: the pair {j, j̄} is the observable unit; the split of mass
    inside a pair is unobservable. For L₁ and L₂: nothing is unobservable at the N level,
    so the commitment is the full weight function — but only because singletons are
    definable, which required auxiliaries.>
  exact statement<the residual of a language is its annihilator
    Ann(L) = {h : ⟨h, w_K⟩ = 0 ∀K}; L₀ has Ann = antisymmetric functions, L₁ and L₂ have
    Ann = 0. This is a computable object, and it replaces the vague "what cannot be
    forgotten" by a subspace.>
  open<whether Ann(L) determines L up to pp-interdefinability is not settled here>
>
```

## C — cost

```
C<
  expression<the triple (J, W_L, Ann(L)): protected tuple, achievable test profiles,
    annihilator>
  rules<conjunction; existential projection; counting fibres; diagonalisation (repeat an
    argument); complement flip>
  decoder<NONE. In particular: no rule recovers an individual f from f+f̄ in L₀, and no rule
    returns a named point from a support. Any claim beyond the congruence would need one.>
  ledger<W_L is infinite in general but finite and computable for finite J; Ann(L) is a
    subspace of dimension 2^{|J|−1} for L₀ and 0 for L₁, L₂; the diagonalisation rule is
    redundant given 3 fresh variables, at the price of multiplicity>
>
```

## RPT

```
RPT<conditional>
  proved<packets 1, 2, 4 and the four general laws of Q3, by explicit computation;
    the congruence (not orbit) structure; the diagonals ⊤, ⊥, {0}; the strict inclusion
    ~ᴺ ⊂ ~ᴮ>
  conditional<the characterisations W_0, W_1, W_2 are established on the exhibited gadgets
    and closed under the obvious constructions; that W_0, W_1 are COMPLETE (no other
    profiles occur) is argued from uniformity of fibres plus definability of the supports,
    and is not proved in full generality>
  counterexample<f=(2,0,0,0) vs g=(1,1,0,0) refutes the orbit description of ~ᴺ>
  unknown<Ann(L) vs pp-interdefinability; the exact closure of W_2>
  not_claimed<no arithmetic beyond GF(2); no decoder; no claim about One>
  ?≠proof<the questions in packets 1–4 are answered by the computations above; the
    computations, not the question marks, carry the answers>
>
```

---

## DEEPSEEK 

```text
admit<Σ={0,1}; J=ab; complement ¬x=x⊕(1,...,1); f,g∈N0^(Σ^J)>
admit<w_K(j)=#{h:K(j,h)}; N=Σ f(j)w_K(j); B=[N>0]>
forbid<arithmetic outside declared Boolean checking host; treating output as proof>
```

## 1 — `f` versus `g`

`f=(2,1,3,4)`, `g=(1,2,2,5)` in order `00,01,10,11`.

```text
1_fg<
  L0={I,X}:
    ~N: YES. complement pairs: (00,11),(01,10)
        f-pairs=(6,4); g-pairs=(6,4)
        all K in L0 project to unions of complement pairs with constant multiplicity;
        hence N equal for every K.
    ~B: YES. f and g both have full support {00,01,10,11}.
  L1={T}:
    ~N: NO.
        K=T(b,b,b) gives w_K=(1,0,1,0), since T(b,b,b) iff b=0.
        N(f,K)=2+3=5; N(g,K)=1+2=3.
    ~B: YES.
        both supports contain 0=(0,0).
        every conjunction of T-atoms is homogeneous and satisfies the all-zero assignment,
        hence every attainable projection contains 0; both B-values are 1 on every K.
  L2={T,X}:
    ~N: NO. same K=T(b,b,b): 5≠3.
    ~B: YES. support(f)=support(g)=Σ^2.
  terminal<PROVED>
>
```

## 2 — `p` versus `q`

`p=(1,0,0,0)` support `{00}`; `q=(1,1,1,1)` support all four.

```text
2_pq<
  L0:
    ~N: NO.
        K=I(ab) has w=(1,0,0,1).
        N(p,K)=1; N(q,K)=2.
    ~B: NO.
        K=X(ab) has w=(0,1,1,0).
        B(p,K)=0; B(q,K)=1.
  L1:
    ~N: NO.
        K=T(a,a,a) forces a=0; w=(1,1,0,0).
        N(p,K)=1; N(q,K)=2.
    ~B: YES.
        both supports contain 0; every T-conjunction projection contains 0.
  L2:
    ~N: NO.
        K=T(a,a,a): N(p,K)=1; N(q,K)=2.
    ~B: NO.
        K=X(ab): B(p,K)=0; B(q,K)=1.
  terminal<PROVED>
>
```

## 3 — general characterization

For finite nonempty `J`, write `¬x=x⊕(1,...,1)` and `0=(0,...,0)`.

```text
attainable_projection_forms<
  L0: K is a finite graph of I/X equations.
      w_K(j)=C·1_S(j), C=2^r or 0;
      S is a nonempty union of global-complement pairs {x,¬x}
      (a signed partition solution set). Every pair {x,¬x} is attained with C=1.
  L1: K is a homogeneous GF(2)-linear system from ternary parity equations.
      w_K(j)=C·1_S(j), C=2^r;
      S is a linear subspace containing 0. Every line {0,v} and {0} are attained.
  L2: K is an affine GF(2)-linear system.
      w_K(j)=C·1_S(j), C=2^r or 0;
      S is an affine subspace. Every singleton {v} is attained.
>
```

```text
3_theorem<
  for J≠∅:
  ~N_L0 iff ∀x: f(x)+f(¬x)=g(x)+g(¬x)
  ~B_L0 iff ∀x: [f(x)>0 or f(¬x)>0] ↔ [g(x)>0 or g(¬x)>0]
  ~N_L1 iff ∀x: f(x)=g(x)
  ~B_L1 iff
      (f(0)>0 and g(0)>0)
      OR
      (f(0)=g(0)=0 and ∀x≠0: f(x)>0↔g(x)>0)
  ~N_L2 iff ∀x: f(x)=g(x)
  ~B_L2 iff ∀x: f(x)>0↔g(x)>0
  check<
    L0: pair {x,¬x} is attained; all attainable S are unions of such pairs.
    L1: S={0} detects f(0); line {0,v} then detects f(v) after f(0),
        or detects v in support when 0 is absent.
    L2: singleton {x} measures both N value and B positivity at x.
  >
  J=∅: one empty assignment; N compares scalar f=g, B compares f>0↔g>0.
  terminal<PROVED>
>
```

```text
N_vs_B<
  N ⇒ B for every L, since f,w≥0 and N(f,K)=N(g,K) implies equal positivity.
  B ⇒ N fails for every L:
    L0: f=1_{00}, g=2·1_{00}; same complement-orbit occupancy, different pair sum.
    L1: f=1·1_{0}, g=2·1_{0}; both B-identical because both contain 0, N differs at K forcing {0}.
    L2: f=1_{x}, g=2·1_{x}; same support, different singleton sum.
  Thus ~N is a strict refinement of ~B for L0,L1,L2.
  terminal<PROVED>
>
```

## 4 — repeated arguments, `T(aaa)`, and erasures

```text
4_repeated<
  T(a,a,a) iff a⊕a⊕a=a=0.
  with J={a}, H=∅: w_T(aaa)(0)=1; w_T(aaa)(1)=0.

  erasing repeated arguments:
    need K using only T atoms whose three displayed arguments are distinct,
    plus fresh H.
    H≤2 impossible:
      |H|=0,1: no 3 distinct variables available, so only vacuous K;
      |H|=2: unique atom T(a,x,y);
             a=0 gives (x,y)=(0,0),(1,1): w(0)=2;
             a=1 gives (x,y)=(0,1),(1,0): w(1)=2.
    H=3 projection gadget:
      K0=T(a,x,y)∧T(a,y,z)∧T(a,z,x).
      sum of equations gives a=0; for a=0, x=y=z, so w_K0(0)=2,w_K0(1)=0.
    exact multiplicity gadget:
      K1=K0∧T(x,y,z).
      all atoms have distinct arguments; equations imply a=0 and x=y=z=0;
      w_K1(0)=1,w_K1(1)=0.
    cost<one atom/no H  versus  four atoms + three fresh variables>
  terminal<PROVED>
>
```

```text
4_erasure_I_X<
  erase I:
    from X alone: K=X(a,h)∧X(b,h), H={h}.
      j=00,11: unique h; j=01,10: no h.
      w_K=(1,0,0,1)=1_{I(a,b)}.
    from T with repeated arguments:
      K=T(a,b,h)∧T(h,h,h); forces h=0 and a=b;
      w=(1,0,0,1). With repeated args forbidden, replace the zero-forcing
      subgadget by a distinct-argument gadget with additional fresh H.
    conclusion<I is erasable if X or T is retained; exact w recoverable>
  erase X:
    from T or I alone impossible:
      all atoms are homogeneous; conjunction and projection yield a set
      containing the all-zero J-assignment.
      X(a,b)={01,10} excludes 00.
    conclusion<X cannot be erased without admitting a nonhomogeneous constant,
               complement/negation, or equivalent capability>
  erase T:
    from I,X alone impossible:
      L0 projections are signed partitions (unions of global-complement pairs).
      T(a,b,c)={000,011,101,110} is not such a set for J=abc.
    conclusion<T cannot be erased when only pairwise I/X is retained>
  terminal<PROVED/COUNTEREXAMPLE>
>
```

```text
DPR<
  discovery<
    exact two-sorted behavior:
      L0 sees only global-complement pair sums for N and pair occupancy for B;
      L1 sees pointwise N but B collapses all nonzero points when 0 is occupied;
      L2 sees pointwise N and support-only B;
      repeated arguments encode the constant zero T(a,a,a), and eliminating
      repetition costs three fresh variables and at least three/four ternary atoms.
  >
  proof<
    use<graph/linear/affine projection forms>
    derive<all three equivalence characterizations>
    check<pair and line/singleton separators realize necessity>
    use<parity equations for repeated-argument gadget>
    derive<w(0),w(1) values and H≥3 obstruction>
  >
  reconstruction<
    f,g: N separates only L1,L2; B never separates because all supports occupy
         the same detected cells;
    p,q: only L1-B equates them; all other N/B pairs separate;
    I recoverable from X; X not recoverable from T/I; T not recoverable from I/X.
  >
>
A<
  strongest rival: treat B as sufficient because it asks only existence.
  counterexample: f=1_{00}, g=2·1_{00} in L0 are B-equivalent and N-separated.
  what it disproves: existence-only comparison cannot replace multiplicity comparison
  when N is protected; it does not disprove B-characterizations under B.
>
E<
  erased<repeated argument in T atoms>
  reconstruction<K1 with H=3 and four distinct-argument T atoms gives w=(1,0)>
  residual<auxiliary variables and multiplicity control remain>
>
R<
  smallest residuals:
    L0 cannot see redistribution inside a global-complement pair under N
    (only the sum); L1-B cannot see nonzero support once 0 is occupied;
    X/inequality cannot be generated from homogeneous T or I alone;
    eliminating repeated args forces extra hidden variables.
>
C<
  local cost only: repeated T(aaa) = 1 atom, 0 auxiliaries;
  distinct-argument exact version = 4 atoms, 3 auxiliaries.
  No absolute numerical cost over representations is claimed.
>
RPT<PROVED for parts 1-3 and the explicit 4-gadgets;
    COUNTEREXAMPLE to X-from-T/I and T-from-I/X;
    CONDITIONAL only for any broader claim about compression beyond this host>
>
```

---

## FUGU MAX

```text
DPR<
  discovery<
    I/X tests determine exactly the complement-symmetrized weights;
    T-only N-tests determine the entire weight vector;
    T/X N-tests also determine the entire weight vector;
    B-tests retain only the corresponding existence information
  >
>
```

Let \(\bar j\) be the bitwise complement of \(j\), \(0=0^J\), and \(S_f=\{j:f(j)>0\}\).

## 3 — General laws

| Language | \(f\sim^N_L g\) | \(f\sim^B_L g\) |
|---|---|---|
| \(L_0=\{I,X\}\) | \(f(j)+f(\bar j)=g(j)+g(\bar j)\) for every \(j\) | \(S_f\cup\overline{S_f}=S_g\cup\overline{S_g}\) |
| \(L_1=\{T\}\) | \(f=g\) | \((0\in S_f\land0\in S_g)\ \lor\ S_f=S_g\) |
| \(L_2=\{T,X\}\) | \(f=g\) | \(S_f=S_g\) |

Always \(f\sim^N_Lg\Rightarrow f\sim^B_Lg\), because equal nonnegative integers have equal positivity. The converse is false.

### Proof for \(L_0\)

Complementing every variable preserves both \(I\) and \(X\). It therefore gives a bijection between extensions over \(j\) and extensions over \(\bar j\):

\[
w_K(j)=w_K(\bar j).
\]

Consequently, \(N(f,K)\) depends on \(f\) only through \(f(j)+f(\bar j)\).

Conversely, for nonempty \(J\), isolate a complementary pair using one fresh \(h\):

\[
C_j=\bigwedge_{i:j_i=0}I(x_i h)\ \land\
       \bigwedge_{i:j_i=1}X(x_i h).
\]

Then

\[
w_{C_j}(j')=
\begin{cases}
1,&j'\in\{j,\bar j\},\\
0,&\text{otherwise}.
\end{cases}
\]

Thus \(N\)-equivalence implies equality of every complementary-pair sum, and \(B\)-equivalence exactly compares which complementary pairs meet the support. The empty-\(J\) case is immediate.

### Proof for \(L_1\)

Every \(T\)-constraint is a homogeneous linear equation over \(\mathrm{GF}(2)\). Hence every \(T\)-only conjunction has the all-zero solution:

\[
w_K(0)>0.
\]

Its projected support is a linear subspace of \(\mathrm{GF}(2)^J\).

For \(j\neq0\), construct a \(T\)-only expression with fresh \(h,z\):

\[
U_j=T(zzz)\ \land\
\bigwedge_{i:j_i=0}T(x_i x_i x_i)\ \land\
\bigwedge_{i:j_i=1}T(x_i h z).
\]

Since \(T(zzz)\) forces \(z=0\), the remaining constraints force \(x_i=0\) when \(j_i=0\), and \(x_i=h\) when \(j_i=1\). Therefore

\[
w_{U_j}(j')=
\begin{cases}
1,&j'\in\{0,j\},\\
0,&\text{otherwise}.
\end{cases}
\]

Also, \(U_0=\bigwedge_iT(x_ix_ix_i)\) isolates \(0\). Thus \(N\)-equivalence gives first \(f(0)=g(0)\), then \(f(0)+f(j)=g(0)+g(j)\), hence \(f=g\).

For \(B\):

- If \(f(0)>0\), then \(B(f,K)=1\) for **every** \(T\)-only \(K\).
- If \(f(0)=0\), the expressions \(U_j\) detect precisely which nonzero \(j\) belong to \(S_f\).
- Equality of supports is always sufficient for \(B\)-equivalence.

This gives the displayed law.

### Proof for \(L_2\)

With \(X\), every singleton can be isolated. For each \(j\), use fresh \(z\):

\[
P_j=T(zzz)\ \land\
\bigwedge_{i:j_i=0}T(x_i x_i x_i)\ \land\
\bigwedge_{i:j_i=1}X(x_i z).
\]

Here \(z=0\), so \(P_j\) admits exactly \(x=j\), with one hidden extension:

\[
w_{P_j}(j')=\mathbf 1_{j'=j}.
\]

Therefore \(N\)-equivalence is equality of weight vectors, while \(B\)-equivalence is equality of supports.

## 1–2 — The supplied vectors

The complementary-pair sums for \(f,g\) agree:

\[
\begin{aligned}
00/11:&\quad 2+4=1+5=6,\\
01/10:&\quad 1+3=2+2=4.
\end{aligned}
\]

Both \(f\) and \(g\) have full support. This yields:

| Equivalence | \(L_0\) | \(L_1\) | \(L_2\) |
|---|---|---|---|
| \(f\sim^N g\) | **yes** | **no**, \(K_*\) | **no**, \(K_*\) |
| \(f\sim^B g\) | **yes** | **yes** | **yes** |
| \(p\sim^N q\) | **no**, \(C_{01}\) | **no**, \(K_*\) | **no**, \(K_*\) |
| \(p\sim^B q\) | **no**, \(C_{01}\) | **yes** | **no**, \(P_{01}\) |

The witnesses are as follows.

### \(K_*=T(bbb)\)

Since \(T(bbb)\) forces \(b=0\),

\[
(w(00),w(01),w(10),w(11))=(1,0,1,0).
\]

Therefore

\[
N(f,K_*)=2+3=5,\qquad N(g,K_*)=1+2=3,
\]
and
\[
N(p,K_*)=1,\qquad N(q,K_*)=2.
\]

### \(C_{01}=I(ah)\land X(bh)\)

Its two solutions project to \(01\) and \(10\):

\[
w_{C_{01}}=(0,1,1,0).
\]

Hence

\[
N(p,C_{01})=0,\qquad N(q,C_{01})=2,
\]
so the \(B\)-answers are respectively false and true.

### Why \(p\sim^B_{L_1}q\)

Both \(p(00)\) and \(q(00)\) are positive. Every \(T\)-only \(K\) has an extension over \(00\), namely the all-zero solution. Thus both \(B(p,K)\) and \(B(q,K)\) are true for every such \(K\), despite their different supports.

### \(P_{01}=T(aaa)\land T(hhh)\land X(bh)\)

This forces \(a=h=0\) and \(b=1\), so

\[
w_{P_{01}}=(0,1,0,0).
\]

Thus \(B(p,P_{01})\) is false and \(B(q,P_{01})\) is true.

## 4 — Repeated arguments and erasure

For \(T(aaa)\),

\[
a\oplus a\oplus a=a=0,
\qquad w(0)=1,\quad w(1)=0.
\]

Repeated arguments can nevertheless be eliminated for **projection** using only \(T\)-atoms whose three arguments are distinct. Take fresh \(b,c,d,e\):

\[
K=T(abc)\land T(bde)\land T(cde).
\]

The equations imply

\[
(b\oplus d\oplus e)\oplus(c\oplus d\oplus e)=b\oplus c=0,
\]
so \(b=c\), and then \(a\oplus b\oplus c=a=0\).

For \(a=0\), the solutions are parameterized freely by \(b,d\), with

\[
c=b,\qquad e=b\oplus d.
\]

Consequently,

\[
\boxed{w_K(0)=4,\qquad w_K(1)=0.}
\]

Thus \(\pi_aK=\pi_aT(aaa)=\{0\}\), but the fiber counts differ. This erasure preserves projection and \(B\)-behavior, not raw \(N\)-counts.

### Erase \(I\)

With fresh \(h\),

\[
K_I=T(abh)\land T(hhh)
\]

forces \(h=0\) and \(a=b\). Moreover,

\[
w_{K_I}(00)=w_{K_I}(11)=1,\qquad
w_{K_I}(01)=w_{K_I}(10)=0.
\]

Because the hidden extension is unique, substituting \(K_I\) for \(I(ab)\) with fresh \(h\) preserves both \(N\) and \(B\). Using the distinct-argument zero gadget instead preserves projection but introduces fourfold fibers.

### Attempt to erase \(X\)

This is impossible using \(T\) alone, even with arbitrary fresh finite hidden variables. Every \(T\)-only \(K\) has the all-zero solution, so its projection must contain \(00\). But \(X(ab)\) excludes \(00\). Adding \(I\) does not remove this obstruction, since \(I\) is also satisfied by all zeros.

```text
A<
  independent_counterexample<
    J={a}; f=(1,0); g=(2,0)
    derive<f and g are B-equivalent for every displayed L>
    check<empty K gives N(f,K)=1 but N(g,K)=2>
    conclude<B-equivalence does not imply N-equivalence>
  >
>

E<
  erased<I, in favor of T plus a fresh hidden variable>
  erased<repeated arguments for projection/B purposes>
  not_erased<X, using T/I alone>
  not_erased<fiber counts when using the four-extension zero gadget>
>

C<
  I-replacement<two T atoms; one hidden variable; count-preserving>
  distinct-zero<three T atoms; four hidden variables; w(0) changes 1→4>
  remaining<variable sharing; projection scope; finite relational semantics;
            the distinction between weighted counting and existence>
>

RPT<
  P<the general laws, table, witnesses, and erasure claims above>
  C<the erasures are relative to the declared projection/counting semantics>
>
```

---

## HY

## Conventions

Write $\bar j=j+\mathbf 1$ for global complement. For $J=ab$, $\mathbf 0=00$, $\mathbf 1=11$, and the complement pairs are $\{00,11\}$ and $\{01,10\}$. Let $\delta=f-g$.

A conjunction in $\wedge^*L$ has, on each projection fiber,

$$
w_K(j)=c_K\,1_S(j),\qquad c_K=2^m,
$$

with $S$ determined by the language.

---

## 1

For $f=(2,1,3,4)$, $g=(1,2,2,5)$, $\delta=(1,-1,1,-1)$.

| $D$ | $L_0=\{I,X\}$ | $L_1=\{T\}$ | $L_2=\{T,X\}$ |
|---|---|---|---|
| $N$ | $f\sim^N_{L_0}g$ | not | not |
| $B$ | $f\sim^B_{L_0}g$ | yes | yes |

Separating witnesses:

- $L_1,N$: take $K=T(aaa)\wedge T(bbb)$, support $\{00\}$:

$$
N(f,K)=2,\qquad N(g,K)=1.
$$

- $L_2,N$: same $K$.

Why $L_0$: every $I/X$ test has support invariant under $\bar j$. Thus

$$
N(f,K)-N(g,K)=c\bigl(\delta(00)+\delta(11)\bigr)+c'\bigl(\delta(01)+\delta(10)\bigr)=c(0)+c'(0)=0.
$$

All $f(j),g(j)>0$, so every nonempty $L_0$-support intersects both supports; hence $B$ also agrees.

---

## 2

For $p=(1,0,0,0)$, $q=(1,1,1,1)$.

| $D$ | $L_0$ | $L_1$ | $L_2$ |
|---|---|---|---|
| $N$ | not | not | not |
| $B$ | not | yes | not |

Separating witnesses:

- $L_0,N$ and $L_0,B$: take $K=X(ab)$, support $\{01,10\}$:

$$
N(p,K)=0,\qquad N(q,K)=2,
$$

so $B(p,K)=0$, $B(q,K)=1$.

- $L_1,N$: take $K=T(aaa)$, support $\{00,01\}$:

$$
N(p,K)=1,\qquad N(q,K)=2.
$$

- $L_2,N$ and $L_2,B$: again $K=X(ab)$ works.

For $L_1,B$, no separating $K$ exists: every $T$-conjunction is homogeneous, so $w_K(\mathbf 0)>0$ always. Since $p(\mathbf 0)=q(\mathbf 0)=1$,

$$
N(p,K)>0,\qquad N(q,K)>0
$$

for every $K$.

---

## 3

### $L_0=\{I,X\}$

$I$ and $X$ are translation-invariant: $(j,h)\mapsto(\bar j,\bar h)$ preserves every constraint. Hence supports satisfy

$$
S+\mathbf 1=S,
$$

and $w_K(j)=w_K(\bar j)$.

Therefore

$$
f\sim^N_{L_0}g
\Longleftrightarrow
f(j)+f(\bar j)=g(j)+g(\bar j)\ \ \forall j,
$$

equivalently

$$
\delta(j)+\delta(\bar j)=0.
$$

And

$$
f\sim^B_{L_0}g
\Longleftrightarrow
\bigl(f(j)>0\lor f(\bar j)>0\bigr)
\leftrightarrow
\bigl(g(j)>0\lor g(\bar j)>0\bigr)
\ \ \forall j.
$$

### $L_1=\{T\}$

$T$ is homogeneous linear over $\mathbb F_2$:

$$
T(x,y,z)\equiv x\oplus y\oplus z=0.
$$

With repeated arguments allowed, $T(aaa)$ gives $a=0$, so every linear subspace of $\Sigma^J$ is expressible. Supports are linear subspaces $S\ni\mathbf 0$, and $w_K(\mathbf 0)>0$ always.

Thus

$$
f\sim^N_{L_1}g\Longleftrightarrow f=g.
$$

For $B$:

$$
f\sim^B_{L_1}g
\Longleftrightarrow
\bigl(f(\mathbf 0)>0\land g(\mathbf 0)>0\bigr)
\ \text{or}\
\bigl(f(\mathbf 0)=g(\mathbf 0)=0\land \operatorname{supp}f=\operatorname{supp}g\bigr).
$$

### $L_2=\{T,X\}$

$T$ gives constants $0$; with such a constant, $X$ gives constants $1$. Hence every affine subspace and every singleton is expressible. Therefore

$$
f\sim^N_{L_2}g\Longleftrightarrow f=g,
$$

$$
f\sim^B_{L_2}g\Longleftrightarrow \operatorname{supp}f=\operatorname{supp}g.
$$

### $N\leftrightarrow B$

Always

$$
f\sim^N_Lg\ \Rightarrow\ f\sim^B_Lg,
$$

but not conversely. Example: in $L_1$, $p$ and $q$ are $B$-equivalent but not $N$-equivalent.

---

## 4

### $T(aaa)$ and repeated arguments

Repeated occurrence changes the coefficient parity:

$$
T(aaa)\equiv a\oplus a\oplus a=0\equiv a=0.
$$

So for $J=a$,

$$
w_{T(aaa)}(0)=1,\qquad w_{T(aaa)}(1)=0.
$$

Repeated occurrence is not a redundant spelling change: it turns a ternary even-parity law into a unary zero-law.

### $K<T$ with distinct args and fresh $H$

Let hidden variables be $b,c,d$, and take

$$
K=T(bcd)\wedge T(acd)\wedge T(abd)\wedge T(abc).
$$

All arguments are distinct. The equations are

$$
b\oplus c\oplus d=0,
$$

$$
a\oplus c\oplus d=0,
$$

$$
a\oplus b\oplus d=0,
$$

$$
a\oplus b\oplus c=0.
$$

Their sum gives $a=0$; substituting $a=0$ forces $b=c=d=0$. Hence

$$
w_K(0)=1,\qquad w_K(1)=0.
$$

### $E<I>$

Equality is expressible with $T$ plus fresh hidden variables. Take

$$
K_I=T(ah_1h_2)\wedge T(bh_1h_2).
$$

Equations:

$$
a\oplus h_1\oplus h_2=0,
$$

$$
b\oplus h_1\oplus h_2=0,
$$

hence $a=b$. Projection support is exactly $I=\{00,11\}$.

### $E<X>$

Inequality is not expressible by $T$ alone, with or without fresh hidden variables. Every $T$-conjunction is homogeneous, so the all-zero assignment always satisfies it; hence the projection onto $J=ab$ always contains $00$. But $X=\{01,10\}$ does not contain $00$. A primitive $X$, or an admitted way to produce constant $1$, is required.

---

## DPR

**Discovery.** The languages differ exactly by which affine test supports are available:

$$
L_0:\ S+\mathbf 1=S,
$$

$$
L_1:\ \mathbf 0\in S,\ S\text{ linear},
$$

$$
L_2:\ S\text{ arbitrary affine}.
$$

**Proof.**

- $I/X$ constraints are invariant under global complement.
- $T$ constraints are homogeneous linear equations.
- $T$ with repetitions yields $x=0$; $X$ with that constant yields $x=1$.

**Check.** The three classifications in §3 follow by testing all allowed minimal supports: complement pairs for $L_0$, spans of vectors through $\mathbf 0$ for $L_1$, and singleton points for $L_2$.

**Reconstruction.** Tasks 1 and 2 are recovered by applying those minimal supports to the given vectors; task 3 is the general form.

---

## A

The strongest attack is against smuggled point tests. In $L_0$, no constant is available, so one cannot test $j=00$ separately from $j=11$. Assuming otherwise would wrongly conclude $f\not\sim^N_{L_0}g$. Indeed

$$
f\ne g,
$$

yet

$$
f\sim^N_{L_0}g.
$$

This disproves any decoder that treats equality of weighted profiles as equality of functions under $L_0$.

---

## E

Erase constants $0,1\in V$. This is legitimate for $L_0$; it forces complement-pair invariance. It is partially recoverable for $L_1$ because repeated $T(xxx)$ produces $x=0$. It is fully recoverable for $L_2$ because $T$ produces $0$ and $X$ with $0$ produces $1$.

What cannot be erased is the language-dependent symmetry of admissible tests.

---

## R

Residual: the choice of $\wedge^*L$ remains the decoder. It decides whether tests see complement pairs, linear subspaces through $\mathbf 0$, or arbitrary points. This is not a universal metalevel; it is the declared local language.

---

## C

Shared description:

$$
w_K(j)=c\,1_S(j).
$$

Assumptions: finite $H$, nonnegative integer weights, ordinary set-theoretic host.

Reconstruction cost:

- $L_0$: one pair-sum for each complement pair.
- $L_1$: zero-fiber plus spans.
- $L_2$: all point fibers.

Unresolved obligation: no absolute measure says which language is cheaper; cost is relative to protected demands.

---

## RPT

$$
RPT<P|C|X|?>
$$

$$
P<\text{tasks 1--3 classified; task 4 derived}>
$$

$$
C<\text{general law conditional on the stated }\wedge^*L\text{ semantics}>
$$

$$
X<\text{counterexample: }f\sim^N_{L_0}g\text{ although }f\ne g>
$$

$$
?<\text{absolute erasure of language choice and decoder remains unknown}>
$$

$$
?\ne\text{proof}.
$$

---

## ANA RESPONSE

ONE / Aleph IR / Ball — Round 5 review
Status: finite contextual equivalence; reconstruction and expressibility separated. No new foundational axiom. No repository change or Lean compilation.

Source: Pasted text(20261215-135900).txt, Round 5 prompt and four independent responses (DeepSeek Flash V4.1, DeepSeek, Fugu Max, HY). Line references below refer to that transcript.
1. Disposition
All four models obtained the correct twelve YES/NO verdicts and the correct general observational equivalence relations, subject to the qualifications below. Fugu Max supplied the clearest general proof. DeepSeek supplied the complete distinct-argument, count-preserving zero gadget and its small-size lower bound. HY recovered that same gadget. Flash's distinction between observational congruences and a particular symmetry action is useful, but its stated counterexample and several subsidiary claims are wrong.
Model	Retain	Repair
Flash V4.1	Additive congruence, test annihilator, same N-equivalence for T and T/X	Wrong orbit counterexample; impossible zero profile in T-only language; false multiplicity lower bound; alleged contradiction is satisfiable
DeepSeek	Exact finite classification; minimal zero gadget; exact I erasure; T/X nondefinability	Clarify that signed partitions form a restricted subclass of complement-invariant supports
Fugu Max	Explicit pair, line and singleton testers; clean proof of numerical and existential equivalence	Strengthen its distinct-argument zero replacement from support-only to exact counts
HY	Exact zero gadget and complete equivalence classification	Repair the displayed proof of the zero gadget; distinguish equality support from equality multiplicity
The main remaining question is not another classification of Boolean parity. It is whether the admissible comparisons can be recovered from their own power to distinguish. This turns the previous investigation back upon its test language.
2. Canonical Round 5 mathematics
Let J be a finite index set, U = {0,1}^J, and f,g: U → ℕ₀. A conjunction K admits finitely many hidden Boolean variables. Its extension count is
w_K(j) = #{h : K(j,h)}.
N(f,K) = Σ_j f(j)w_K(j).
B(f,K) = [N(f,K)>0].
The available atoms are I(x,y): x=y, X(x,y): x≠y, and T(x,y,z): x⊕y⊕z=0. No literal constants are available in the syntax. Repetition is allowed except in the separate erasure task. The empty conjunction is allowed. Define j̄=j⊕1 and S_f=supp(f).
Language	N-equivalence	B-equivalence
L₀={I,X}	f(j)+f(j̄)=g(j)+g(j̄) for every j	S_f∪overline(S_f)=S_g∪overline(S_g)
L₁={T}	f=g	S_f=S_g or both contain 0
L₂={T,X}	f=g	S_f=S_g
For empty J there is one assignment. The stated formulas reduce to equality of the scalar weight and equality of its positivity, respectively.

Proof. For L₀, complementing all variables is a bijection on extensions. Thus w_K(j)=w_K(j̄). Every complement pair is isolable: introduce h and link x_i to h by I for bit j_i=0 and X for bit j_i=1. Each permitted boundary assignment has one extension when J is nonempty. These pair tests prove necessity of the displayed invariants; symmetry proves sufficiency.

For L₁ every K is a homogeneous GF(2) system, so its zero assignment is always admitted. The projection is a linear subspace and every nonempty fiber has the same size. T(zzz) pins zero. For any nonzero j, fix every coordinate outside supp(j) to zero and equate every coordinate in supp(j) to a single hidden bit h using T(x_i,h,z) with z pinned zero. This gives precisely {0,j}, with one extension per point. The zero pin on every coordinate gives the singleton {0}. Numerical reconstruction is therefore
f(0) = N(f,U₀),
f(j) = N(f,U_j) − N(f,U₀),  j≠0.
Existential tests all return true when zero is in the support. Otherwise the two-point testers recover membership of every nonzero point. This proves the L₁ result. In particular, no actual T-only test can have support {j} for j≠0. Reconstruction of the numerical value is not synthesis of an admissible test.

For L₂ pin z=0 by T(zzz), and use X(x_i,z) for every coordinate that must be 1, T(x_ix_ix_i) for the coordinates that must be 0. Every singleton is now realizable with unique hidden extension. The N and B characterizations follow immediately.

The two examples in the prompt consequently give:
Pair	N L₀	N L₁	N L₂	B L₀	B L₁	B L₂
f=(2,1,3,4), g=(1,2,2,5)	Y	N	N	Y	Y	Y
p=(1,0,0,0), q=(1,1,1,1)	N	N	N	N	Y	N
Explicit witnesses: T(bbb) gives N(f)=5 and N(g)=3; it gives N(p)=1 and N(q)=2. X(ab) gives N(p)=0, N(q)=2 and separates B(p),B(q). Equal N-values imply equal B-values. Scaling a nonzero f by two defeats the converse (already the empty test detects mass).
Exact attainable test profiles
- L₀: zero or 2^m times the indicator of a signed partition relation. A signed partition prescribes a parity between members of each block, with independent free flips for distinct blocks. These supports are complement-invariant, but not every complement-invariant relation is a signed partition relation.
- L₁: 2^m times the indicator of a linear subspace, with m≥0. The zero profile is not attainable.
- L₂: zero or 2^m times the indicator of an affine subspace.
All these descriptions are attainable with repeated arguments allowed: graph constraints realize signed partitions; chains of T-atoms with pinned zero compute arbitrary homogeneous parity equations with uniquely determined auxiliary partial sums. Add X with a pinned zero to obtain constants one and inhomogeneous equations. Free hidden bits supply arbitrary factors 2^m. For a finite J, there are finitely many supports but infinitely many raw profiles because padding is unbounded. No cardinality argument about finite J removes this factor.
3. The erasure ledger
The exact zero pin without repeated arguments is
Z(a;b,c,d) = T(abc)∧T(abd)∧T(acd)∧T(bcd).
w_Z = (1,0).
Subtracting (equivalently adding over GF(2)) pairs of equations gives a=b=c=d. Substituting into any clause gives a=0. This also proves the other three variables are zero. Summing all four equations alone gives a+b+c+d=0, not a=0; HY's result is right but that particular step needs repair.

Minimality: fewer than three hidden variables cannot pin a using distinct triples: with at most three total variables there is at most one distinct ternary parity equation. More generally, two distinct weight-three equations cannot generate the weight-one pin: each row has weight three and their sum has even weight. Three equations on four variables can pin a but leave at least one free bit. Exact w=(1,0) requires full column rank; because a pin needs at least four variables, at least four clauses are necessary. The exhibited four-clause gadget attains both lower bounds. The three clauses T(abc),T(abd),T(acd) alone pin a with multiplicity two. Thus elimination of repetition can preserve either support alone or the exact counting semantics, at different costs.

I is exactly erasable:
I(ab) ≡ ∃h [X(ah)∧X(bh)]             (unique h)
I(ab) ≡ ∃h [T(abh)∧T(hhh)]           (unique h)
Replace the latter pin by Z(h; fresh variables) if repetitions are forbidden; the resulting extension remains unique. HY's two-T gadget with two hidden variables instead has multiplicity two. It is support-equivalent, not count-equivalent.

X is not erasable using T and I alone: every conjunction has the zero assignment; X rejects it. T is not erasable using I and X alone: every such conjunction and projection is invariant under global complementation; T is not. These are exact expressibility statements relative to the stated operations, not claims that X or T is foundationally necessary.
4. Specific Flash corrections
The transcript's claimed orbit counterexample (lines 174–200) uses f=(2,0,0,0) and g=(1,1,0,0). Their complement-pair sums are (2,0) and (1,1), so they are N-distinguishable in L₀. The corrected example is f=(2,0,0,0), g=(1,0,0,1). Both have pair sums (2,0), but no coordinate permutation takes one to the other: the multisets of entries differ. Thus N-equivalence is strictly coarser than the natural complement orbit relation; it is not merely that action's orbit relation. This does not imply that it is not an orbit relation for any conceivable group action.

Flash's proposed unsatisfiable gadget in lines 152–153 includes X and thus is not T-only; it is also satisfiable: a=0, u=v=w=1. Its claim that removing repeated arguments necessarily forces multiplicity ≥2 is refuted by Z above. Its W₁ must omit the all-zero test profile. Its claim that adding X buys nothing for N is correct as an observational kernel statement, not as a statement about the available tests or their construction cost.
5. Advance — recover test consequences from indistinguishability
The following elementary theorem generalizes the round's counting/existence distinction without fixing I, X, T, or a particular syntax. It is a new step in this investigation, not a claim of historical priority.

Supply a finite interface J of points (not necessarily Boolean assignments). A family W of test weights consists of vectors in ℕ₀^J. Write
N_W(f) = (f·w)_{w∈W},
B_W(f) = ([f·w>0])_{w∈W}.
For a prospective test r define
r ≼_D W  iff  ∀ f,g∈ℕ₀^J, D_W(f)=D_W(g) ⇒ D_r(f)=D_r(g).
This is a question of recoverability, not whether r has an admissible syntax.

Theorem A — numerical consequence.
r ≼_N W  iff  r ∈ span_ℚ W.
Proof: a rational linear combination of W gives the corresponding combination of its numerical answers. Conversely, if r lies outside that span, finite-dimensional rational linear algebra supplies a rational separating vector h with h·w=0 for every w∈W and h·r≠0. Clear denominators and write h=h⁺−h⁻ with h⁺,h⁻ nonnegative integer vectors. They give identical W answers but different r answers. This is an exact finite witness; no assumption about negative input weights is required.

Theorem B — existential consequence.
r ≼_B W  iff  supp(r) is a union of supports of members of W.
The empty union is allowed. Proof: hit-testing a union is the OR of the hit-tests of its members. Conversely let S=supp(r) not be such a union. Since J is finite, some x∈S is not covered by any supp(w) contained in S. Compare the two indicator profiles f=1_(J\S) and g=1_((J\S)∪{x}). A test that distinguishes them must have x in its support and its support contained in S. No such test is admitted. Yet r distinguishes them. Therefore r is not recoverable.

Corollaries:
ker N_W = ker N_U  iff  span_ℚ W = span_ℚ U.
ker B_W = ker B_U  iff  union_closure(supp W) = union_closure(supp U).
For the numerical case, the residual is the rational annihilator of the admitted span. For the existential case, no additive group is needed: the recoverable information is a union-closed family, reconstructed by the positive/negative hit behavior. Neither condition warrants a claim that the actual test generators can be recovered.
Recoverability is weaker than productive construction
On a three-point interface use the following families (digits denote vector entries):
W={100,110,101}
U={100,010,001}
V={200,020,002}.
All three have full rational span and therefore the same numerical observational equivalence: equality of input vectors. W does not have the same existential kernel as U or V: inputs 100 and 111 both hit every test of W; a singleton test of U or V distinguishes them. U and V have exactly the same numerical and existential kernels.

If actual constructive tests may be composed by pointwise addition and multiplication with zero and unit 111, define S(W) as the generated unital subsemiring of ℕ₀³. Then
S(W) = {(a,b,c): a≥b and a≥c};
S(U) = ℕ₀³;
S(V) = {(a,b,c): a≡b≡c (mod 2)}.
Proof of the first identity: each generator and each constant satisfies the inequalities, which addition and multiplication preserve. For b≥c, use c·111 + (b−c)·110 + (a−b)·100. For c≥b, use b·111 + (c−b)·101 + (a−c)·100. All coefficients are nonnegative integers. The second identity follows from the coordinate units. For the third, the all-coordinate parity condition is closed under the operations and holds for the generators. Every all-even vector is a nonnegative sum of the doubled units; every all-odd vector is 111 plus such a sum.

Consequently the numerical query f·010 is recoverable from W by subtraction, but 010 is not positively constructible from W. From V it is recoverable by halving a numerical result, but not positively constructible even with the unit. Both numerical and existential observation equivalence can coincide while exact constructive capability differs.

This gives three levels to keep distinct:
observational equivalence;
reconstruction of a demanded answer;
realization by admitted operations.
The proposed One investigation must not identify these levels merely because they admit a common encoding. The result identifies a precise local reason: a decoder can use operations not licensed by the original test language. It does not establish that any particular hierarchy is ultimately irreducible.
Relation to conjunction and forgetting
For disjoint fresh hidden variables, conjunction gives pointwise multiplication of fiber profiles. Existential counting gives summation over hidden assignments. A tagged disjoint alternative gives addition if that operation is admitted. These identities explain the semiring experiment. They do not establish that tagged alternatives or arbitrary sums are definable by conjunction alone. The semiring closure above is a separate, explicitly declared constructive repertoire, not a claim of primitive-positive definability.
6. Verification
one_round_05_checks.py and one_round_05_checks.json are the independent finite regression and its result:
- All 128 families of nonzero indicator tests on a three-point interface; 16,384 ordered comparisons of families in each of the two modes. Boolean kernel partitions on all eight possible input supports agree exactly when the union closures agree. Numerical kernel partitions on the 27 vectors in {0,1,2}³ agree exactly when rational row spaces agree.
- 16 distinct-argument ternary clause subsets on four variables: minimum 3 clauses for a zero pin on support, 4 for the exact count pin.
- Constructive closure in the 125-vector box {0,…,4}³ agrees with the three explicit semiring descriptions (55, 125, 35 vectors).
The finite checks are regression evidence. The general theorems and lower bounds are justified by the separate proofs above. No Lean run, external model calls, or repository modifications. No proof of One or impossibility of One is claimed.
7. Next round
One concentrated experiment: turn the equivalence calculus onto the tests themselves. Derive which tests' answers are recoverable, compare those with which tests are positively constructible, and attack the difference. The companion Round 6 prompt uses explicit small vectors, operators and questions only. It deliberately withholds the closure theorems and their proofs. Do not send this review to the models until their independent responses are collected.

---