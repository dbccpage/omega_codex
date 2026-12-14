# glm 

## What this package can and cannot deliver

Three inputs are missing from this session: a Lean toolchain, the vendored slice under `fm/lean`, and the archive files the prompts name (`glm_developed.md`, `glm_index.md`, `archive/src-20261213-g15-wit-synthesis.lean`, `archive/src-20261213-g00-manifest.md`). The shared rules convert that into an obligation rather than an excuse: *"A new `#print axioms` line counts only from a build you run"*, *"If `lake` cannot run, say that"*, *"If the owner file cannot be opened, the obligation stays open and the note says which path was missing."*

So below, each assignment gets a status: **excerpt** (from the prompt text), **argument** (proved here), **cited** (named but unopened), or **open**. Three of the seven are audits and stay `open`; four are mathematics and are settled. Where a prompt invites a claim I cannot support — the label-word match, the Grothendieck and localization properties, "green authorizes" — I show *why* the claim is unsupported, which is stronger than declining it.

---

# GLM slice — seven notes

## 0. Status ledger

| Prompt | Status | Reason |
|---|---|---|
| 1 Replay receipt | **open / not run** | no toolchain, no archive; old receipt is *cited*, never forwarded |
| 2 Label word vs kernel pattern | **open**, with an **argument** that the proposed match is impossible under one reading | owner file unopened |
| 3 Kernels vs images under scaling | **argument** (proved) | self-contained |
| 4 Pricing the split | **argument** (proved) | self-contained; improves a classical hypothesis |
| 5 Cycles of length $n$ | **argument** (proved); $n{=}3$ name-match **cited** | owner file unopened |
| 6 Rung universal properties | **open** (statements written), one **argument** (uniqueness) | owner files unopened |
| 7 Gluing bit vs authority bit | **argument** (proved) | self-contained; $H^1$ caveat stated |

---

## 1. The receipt is not replayed

**Command that would count, and its status:**

```sh
# scratch copy only; do not edit archived bytes
lake build
lake env lean <vendored>/WolandAvailability.lean
```

**Exit code: none. Lean version: not observed in this session. Build receipt: none.** The archive's report of 78 axiom-free declarations, 26 declarations on `propext`/`Quot.sound`/`Classical.choice`, and `sorry` count 0 is **cited**, not reproduced. Restoring original filenames from `archive/src-20261213-g00-manifest.md` into a scratch copy is a precondition of the run, and that file was not opened.

| Declaration | Footprint | Status |
|---|---|---|
| `fiberConstant_of_factors` | — | not run |
| `factors_of_fiberConstant` | — | not run (prompt flags `Classical.choice` at `Nonempty Q`) |
| `no_O_iff_fiberConstant` | — | not run |
| `factors_congr_kernel` | — | not run |
| `ir1_does_not_determine_ir2` | — | not run |
| `classReport_decode_iff` | — | not run |
| `UL_factors` | — | not run |
| `free_or_paid` | — | not run (`by_cases` on a decoder is the classical step) |
| `exact_iff_period_zero` | — | not run |
| `anchor_unique` | — | not run |

**The disagreement test this table is for.** If any declaration the receipt called axiom-free prints `Classical.choice`, the receipt and the binary disagree and the note must say so. Two entries are the likely candidates, by the prompt's own warning: `factors_of_fiberConstant` (choice at `Nonempty Q`) and `free_or_paid` (arbitrary `by_cases`). A future run must print those two first, not last. Nothing here is a corpus-wide audit: the package is the vendored slice plus `archive/src-20261213-g15-wit-synthesis.lean`, and that is all it can ever be.

---

## 2. The label word cannot be the kernel pattern *and* recover values

The synthesis cites `canonicalLabels_eq_iff` as the compressed owner of `kernelPattern_eq_iff` and does not prove they match. I did not open the owner file, so **the match stays open**. But the *shape* of the claim can be tested without it.

> **Argument.** Suppose the label word $W(\pi)$ is a function of the kernel relation alone, i.e. $\ker\pi=\ker\pi' \Rightarrow W(\pi)=W(\pi')$. Then any two reports with the same kernel receive the same word.

Now take a scaling $\mu$ that is injective on the image of $\pi$. By §3, $\ker(\mu\circ\pi)=\ker\pi$ **as relations**. Hence $W(\pi)=W(\mu\circ\pi)$ for every such $\mu$. But if $\mu$ is not the identity, the two reports have different values and, when $\mu$ misses a value, different images (§3.2). Every invariant that recovers values or image membership therefore separates them, and the label word cannot.

So one of three premises must be denied, and the note must say which:

1. the label word is a kernel invariant (the synthesis's "compressed owner" reading); **or**
2. `d0` and `2·d0` have the same kernel (true whenever doubling is injective on $\mathbb{Z}$, which it is); **or**
3. an invariant that recovers values is also a kernel invariant (false, by the pair below).

**Required countermodel, written out.** On `Bool`, let $\pi=\mathrm{id}$ and $\pi'=\lnot$. Both kernels are equality (all fibres singletons), and $\pi(\top)\neq\pi'(\top)$. Same kernel, different values, everywhere. Any invariant that returns the values is not a kernel invariant. This is the whole obstruction, and it needs neither `d0` nor the archive.

---

## 3. Image membership is not a kernel question

Throughout: carrier $X$ (potentials), codomain $A$, report $\pi : X \to A$, scaling $\mu : A \to A$, second report $\mu\pi := \mu \circ \pi$.

**3.1 Kernels agree exactly under injectivity on the image.**

$$\pi x = \pi y \;\Longleftrightarrow\; \mu(\pi x)=\mu(\pi y) \quad \text{for all } x,y$$

holds iff $\mu$ is injective on $\operatorname{im}\pi$. Forward is congruence and needs nothing. Backward is the hypothesis. So the exact statement is an equivalence, not just an implication:

$$\ker(\mu\pi)=\ker\pi \;\Longleftrightarrow\; \bigl(\forall x,y.\ \mu(\pi x)=\mu(\pi y)\Rightarrow \pi x=\pi y\bigr).$$

**A structural remark worth recording:** no additivity, no group law, and no difference operator appear. The kernel statement is about $\mu$ and the image of $\pi$; the fact that $\pi$ is a difference report (`d0`) contributes nothing. That is why the result generalizes off the single cochain without effort.

**3.2 A missed value survives composition.**

If $\forall a,\ \mu a \neq v$, then $\forall x,\ \mu(\pi x)\neq v$. One line, no hypotheses on $\pi$ or on $\mu$ beyond that. Hence the demand "produce a potential reporting $v$" is unmet by $\mu\pi$ whenever it is unmet by $\mu$ alone.

**3.3 Instantiation.**

*Abstract form (the real theorem).* $\mu$ injective on $\operatorname{im}\pi$ gives equal kernels; $v\notin\operatorname{im}\mu$ gives non-membership of $v$ in $\operatorname{im}(\mu\pi)$. The two hypotheses are orthogonal — injectivity is irrelevant to the image claim and a missed value is irrelevant to the kernel claim — which is precisely why "same kernel" never determines "same image."

*Concrete form with everything checkable in `Init`.* $A=\mathbb{N}$, $\mu=\mathrm{succ}$: injective (`Nat.succ.inj`), misses $0$ (`Nat.succ_ne_zero`). Kernel of $\mu\pi$ equals kernel of $\pi$; $0$ is not in the image of $\mu\pi$.

*The prompt's required instance.* $A=\mathbb{Z}$, $\mu=(\cdot\,2)$, $g=(1,1,-2)$, $g(e_0)=1$. Doubling on $\mathbb{Z}$ is injective (kernels agree), and $1$ is odd, so $1\notin\operatorname{im}(\cdot 2)$: the cochain is a difference of the doubled report on no potential. This is the reconstruction of `ir1_does_not_determine_ir2`; **the archived statement was not opened**, so the name is used descriptively. The parity step ("$2k=1$ has no integer solution") is host arithmetic, not native.

**3.4 The control.** $\mu=\mathrm{id}$: identical kernel *and* identical image. So the separation is caused by injective non-surjectivity, not by scaling as such. And "every kernel-equivalent pair differs in image" is false for the same reason: $\mathrm{id}$ is a kernel-equivalent pair with itself.

---

## 4. Pricing the unpriced split

`EvolutionStep` has three constructors. The type does not prove every task lands in one; the finite list does. Fix $X$, demand $q:X\to V$, admissible reports $L:\mathrm{List}\,(X\to R)$, cost $c:(X\to R)\to\mathbb{N}$, and "factors" as fibre-constancy.

**Outcomes.**

- `Eliminate r` $:= \mathrm{Factors}(r,q)$ — the *current* report suffices; nothing is constructed.
- `Minimal r` $:= r\in L \wedge \mathrm{Factors}(r,q) \wedge \forall r'\in L,\ \mathrm{Factors}(r',q)\Rightarrow c(r)\le c(r')$.
- `Stuck` $:= \forall r\in L,\ \neg\mathrm{Factors}(r,q)$.

**4.1 Trichotomy.** For every $(L,q,c)$: `Stuck` or `∃ r, Minimal r`.

*Proof.* Induction on $L$. Empty: `Stuck` holds vacuously. Cons $r_0::L'$: if no member of $L'$ factors, then either $r_0$ factors (choose it; its bound is vacuous) or nothing does (`Stuck`). If some member of $L'$ factors, the induction hypothesis supplies a cheapest factorer $r^\ast$ in $L'$; compare $c(r_0)$ with $c(r^\ast)$ using totality of $\le$ on $\mathbb{N}$ and keep the smaller, transferring the bound by transitivity. ∎

The two outcomes are exclusive, so each task lands in exactly one. Note what this shows about the constructor discipline: `Eliminate` concerns the *present* report and may hold while `Stuck` also holds for the permitted list — the three-way case split is not a partition of tasks, because "already works" and "no admissible report works" are answers to different questions.

**4.2 A minimum needs both halves.** `Minimal` unpacks to a witness ($r\in L$, $\mathrm{Factors}(r,q)$) and a lower bound ($\forall r'\in L$ factoring, $c(r)\le c(r')$). Dropping the bound yields "some report works"; dropping the witness yields a claim about numbers, not about constructions. This is the difference between *exists* and *cheapest*, and it is not discharged by `free_or_paid`.

**4.3 Equal minima do not select.** Take $X=\mathrm{Bool}$, $q=\mathrm{id}$, $L=[\lnot,\ \mathrm{id}]$, $c\equiv 3$. Both factor $q$; both cost 3; they disagree at $\top$. There is no cheapest *report*, only a cheapest *cost*. Equal optimal costs also reveal nothing: two tasks with different sole valid actions of unit cost have the same optimum and no common choice.

**4.4 The required countermodel — an empty list.** $L=[\,]$. Then `Stuck` holds. Let $q$ factor through some report $r^\ast\notin L$ (any report works). A decoder exists; it is simply not admissible. **`Stuck` is a statement about the permitted set, not about the problem.** This is the single most important correction to the `free_or_paid` reading: "no decoder exists" and "no *admissible* decoder exists" are different propositions, and only the second is priced here.

**4.5 Classical hypotheses not needed.** `free_or_paid` uses `by_cases` on an arbitrary existential over functions, which is where classical logic enters. Over a **finite list**, `4.1` needs neither `by_cases` on an arbitrary proposition nor `Classical.byContradiction`: the only case split is on membership in a list, and the only comparison is decidable order on $\mathbb{N}$. **Finiteness of the admissible set, not classical logic, is what licenses the trichotomy.** Extending the admissible class to all sections of a forgetful map removes that licence and restores the classical step — which is exactly why the general theorem is classical and the priced one need not be.

---

## 5. Cycles of length $n$

Vertices $v_0,\dots,v_{n-1}$; edges $e_i:v_i\to v_{i+1}$ with $v_n:=v_0$ (**all edges oriented increasing**; this orientation is part of the statement). Potentials $p:\{v_i\}\to\mathbb{Z}$; differences $\delta p(e_i)=p(v_{i+1})-p(v_i)$; period $\mathrm{per}(g)=\sum_{i<n} g(e_i)$.

1. **Period of a difference is zero.** $\mathrm{per}(\delta p)=\sum_i\bigl(p(v_{i+1})-p(v_i)\bigr)=p(v_n)-p(v_0)=0$ by telescoping.
2. **Criterion.** $g$ is a difference iff $\mathrm{per}(g)=0$. Forward is (1). Converse: set $p(v_0)=0$ and $p(v_k)=\sum_{i<k}g(e_i)$ for $1\le k\le n-1$. Then $\delta p(e_i)=g(e_i)$ for $i<n-1$, and at the wrap
$$\delta p(e_{n-1})=p(v_0)-p(v_{n-1})=-\sum_{i<n-1}g(e_i)=g(e_{n-1})$$
using $\mathrm{per}(g)=0$. **If one edge is reversed**, the closure condition acquires that edge's sign: $\sum_{i<n-1}g(e_i)-g(e_{n-1})=0$. Stating the orientation is not pedantry; it is the difference between the criterion and its negation.
3. **Equal differences differ by a constant.** If $\delta p=\delta p'$ then $p(v_{k+1})-p'(v_{k+1})=p(v_k)-p'(v_k)$ for each edge, so $p-p'$ is constant along the cycle by induction on $k$.
4. **One anchor suffices.** If $\delta p=\delta p'$ and $p(v_0)=p'(v_0)$, the constant in (3) is $0$, so $p=p'$ everywhere.

**Countermodel for general $n$.** $p\equiv 1$, $p'\equiv 0$: equal differences (both zero), unequal potentials, before the anchor.

**$n=3$ name-match.** (2) ↔ `exact_iff_period_zero`, (3) ↔ `d0_eq_iff_const_shift`, (4) ↔ `anchor_unique`, **as reconstructed**; the owner file `AnchoredCycle` is not in the package and its statements were not opened, so these identifications are cited, not checked. For $n=1$ the only edge is a self-loop, $\delta p(e_0)=0$, and the criterion reads $g(e_0)=0$.

**Scope.** This is one cycle. It is **not** a statement about a general cell complex, and $\mathrm{per}=0$ is sufficient for exactness only because $H^1$ of a single cycle is one-dimensional.

---

## 6. What a rung universal property would be

Three statuses per rung: *statement written* / *proof checked against an opened file* / *still open*.

**(a) Signed differences.** The statement that would count: for a commutative monoid $M$ and its group of formal differences $(G,\varphi:M\to G)$, for every group $H$ and monoid homomorphism $f:M\to H$ there is a **unique** group homomorphism $\bar f:G\to H$ with $\bar f\circ\varphi=f$. *Status: statement written; existence **open** (owner not opened); uniqueness **argument**, and it is cheap:*

> If $G$ is generated by $\varphi(M)$, then any element of $G$ is a finite word in $\varphi(M)$ and inverses, and a homomorphism agreeing with $\bar f$ on $\varphi(M)$ agrees on words by induction on word length. So the factor is unique **because of generation**, not because of the construction.

That is the only part of the Grothendieck property I will assert, and I will not assert the property itself from the synthesis summary.

**(b) Ratio construction.** Statement: $(\iota,R\to S^{-1}R)$ is initial among $R$-algebra maps sending $S$ to units. *Status: statement written; **open**, localization property not claimed.*

**(c) The equation $2x=1$.** $\mathbb{Z}$ does not solve it ($2k=1$ has no integer solution: parity). $\mathbb{Q}$ does ($x=1/2$). *Status: argument.*

> **Countermodel: a correct encoding that is not the only encoding.** Under the pair encoding of rationals, $(1,2)$ and $(2,4)$ name the same solution: both satisfy cross-multiplication $1\cdot 4=2\cdot 2$. Both are *correct*; neither is *canonical*. Solvability in a larger carrier is therefore not a universal property of any particular encoding, and no normal-form contract is implied by "solve it."

There **is** a universal property that picks a canonical object here, and it is worth naming to show the difference: *initial among rings receiving $\mathbb{Z}$ in which $2$ is a unit*. That object is $\mathbb{Z}[1/2]$, and $\mathbb{Q}$ is not it — $\mathbb{Q}$ is a further localization. "Solved in $\mathbb{Q}$" and "$\mathbb{Z}[1/2]$ is initial" are different claims, and only the second is a universal property.

---

## 7. Keeping the gluing bit out of the authorization bit

**7.1 Replay for the 3-cycle.** With $g=(g_0,g_1,g_2)$ and $\delta p=(p_1-p_0,\,p_2-p_1,\,p_0-p_2)$, $\mathrm{per}(\delta p)=0$ always (telescoping), and $\mathrm{per}(g)=0$ implies $g=\delta p$ with $p=(0,\,g_0,\,g_0+g_1)$. So on this complex, exact $=$ period zero. Two cochains:

| cochain | sum | exact? |
|---|---|---|
| $(1,1,-2)$ | $0$ | yes, via $p=(0,1,2)$ |
| $(1,0,0)$ (`twistedOneCochain`) | $1$ | no |

**7.2 The authority field separates nothing.** With receipts $\langle \mathrm{period},\ \mathrm{green},\ \mathrm{authority}\rangle$ and `authority ≡ none`:

> For any $f:\mathrm{Option}\,A\to B$ and receipts $r,r'$ with $r.\mathrm{authority}=r'.\mathrm{authority}$, $f\,r.\mathrm{authority}=f\,r'.\mathrm{authority}$ — by `congrArg`. Since every receipt carries `none`, every such $f$ is constant on receipts, hence distinguishes no exact cochain from any inexact one.

**7.3 A second receipt shape, with a claimed authority.** Store `authority : Bool` and let both cochains claim `true`:
$$r_{\text{exact}}=\langle 0,\ \mathrm{true},\ \mathrm{true}\rangle,\qquad r_{\text{twist}}=\langle 1,\ \mathrm{true},\ \mathrm{true}\rangle .$$
Same claimed authority, opposite exactness. So authority does not decide exactness either — in either receipt shape. The bit that decides is the **period**, and it decides *only because the complex is one cycle*.

**7.4 What must not be inferred.** A green period authorizes nothing: not an action, not a physical readout, not a repair in a larger complex. In a complex with $H^1\neq0$, period zero is necessary and not sufficient, so `globallyGreen_iff_exact` is a theorem about this cycle, not about gluing. And this Boolean is not `Factors`: `Factors` is fibre-constancy of a demand, a different predicate on different data.

---

## Appendix — Lean probe (written, **not compiled**)

Only declarations independent of the missing archive. Every proof is complete text; no `sorry`, no axioms, no classical reasoning. Two names are the only compile risks and are flagged in comments.

```lean
import Init

/-!
# GLMSlice.Probe

Written for Lean 4.35.0 with `import Init` only.
NOT COMPILED in the session that wrote it. Do not cite as a receipt.
-/

namespace GLM

/- ## P3 · a kernel is invariant exactly under injectivity on the image -/

theorem kernel_iff_of_inj {X A : Type} (π : X → A) (μ : A → A)
    (inj : ∀ a b, μ a = μ b → a = b) (x y : X) :
    (π x = π y) ↔ (μ (π x) = μ (π y)) :=
  ⟨fun h => congrArg μ h, fun h => inj _ _ h⟩

theorem kernel_agrees_iff {X A : Type} (π : X → A) (μ : A → A) :
    (∀ x y, (π x = π y) ↔ (μ (π x) = μ (π y))) ↔
    (∀ x y, μ (π x) = μ (π y) → π x = π y) :=
  ⟨fun h x y => (h x y).mp, fun h x y => ⟨fun e => congrArg μ e, h x y⟩⟩

/-- A value missed by `μ` is missed by every `μ ∘ π`. -/
theorem image_missed {X A : Type} (π : X → A) (μ : A → A) (v : A)
    (hv : ∀ a, μ a ≠ v) (x : X) : μ (π x) ≠ v :=
  hv (π x)

/-- Checkable concrete instance: successor is injective and misses zero. -/
theorem succ_injective : ∀ a b : Nat, Nat.succ a = Nat.succ b → a = b :=
  fun _ _ h => Nat.succ.inj h   -- alternative name: Nat.succ_inj

theorem succ_misses_zero : ∀ a : Nat, Nat.succ a ≠ 0 :=
  fun a => Nat.succ_ne_zero a

/- ## P7 · a constant field separates nothing -/

structure Receipt (Auth : Type) where
  period    : Int
  green     : Bool
  authority : Option Auth

theorem authority_field_constant {Auth : Type} (r r' : Receipt Auth)
    (h₁ : r.authority = none) (h₂ : r'.authority = none) :
    r.authority = r'.authority :=
  h₁.trans h₂.symm

/-- No function of the authority field distinguishes receipts with equal authority. -/
theorem authority_cannot_separate {Auth B : Type} (f : Option Auth → B)
    (r r' : Receipt Auth) (h : r.authority = r'.authority) :
    f r.authority = f r'.authority :=
  congrArg f h

/- ## P7 · the two cochains on the 3-cycle -/

def exactCochain   : Int × Int × Int := (1, 1, -2)
def twistedCochain : Int × Int × Int := (1, 0,  0)

theorem exact_period_zero :
    exactCochain.1 + exactCochain.2.1 + exactCochain.2.2 = 0 := by
  decide

theorem twisted_period_one :
    twistedCochain.1 + twistedCochain.2.1 + twistedCochain.2.2 = 1 := by
  decide

end GLM
```

---

## What is settled and what is not

**Settled here:** kernels are invariant exactly under injectivity on the image; a missed value survives every composition; the pricing trichotomy holds over any finite admissible list and needs no classical logic; the cheapest cost selects no report; `stuck` is relative to admissibility, not to solvability; a claimed authority bit cannot decide exactness in either receipt shape; and the uniqueness half of the difference-pair universal property follows from generation alone.

**Still open, with the missing path named:** the build replay, the ten footprints (**no toolchain, no archive in this session**); the label-word match (**owner file unopened** — and §2 exhibits an argument that one reading of it is impossible); the Grothendieck existence half and the localization property (**owner files unopened**); the `n=3` name identifications (**`AnchoredCycle` not in the package**).

**The one claim I will not make.** The archive's receipt is not replayed, so no `#print axioms` output appears above. If a future run shows `Classical.choice` on a declaration the receipt called axiom-free, the receipt and the binary disagree, and that is the finding — not a licence to keep citing the old receipt.