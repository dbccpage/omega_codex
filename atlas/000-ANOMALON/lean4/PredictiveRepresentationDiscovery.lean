import Mathlib

/-!
# 017 — Discovery of predictive representations

Algebraic realization, exact finite-depth identification, minimal realization
reconstruction, and unbounded-rank failure for linear predictive representations
over an arbitrary field `K` and alphabet `Act`:
1. Linear realizations `LinearRealization K Act f V` and the canonical Hankel
   predictive space `hankelSpace K f = span {u ↦ (v ↦ f (u ++ v))}`.
2. Fliess–Carlyle–Paz characterization: finite Hankel rank characterizes
   finite-dimensional linear realizability, and `hankelRank K f` is the exact
   minimum state-space dimension over all realizations.
3. Exact prefix and suffix stabilization under a known rank bound `r`:
   prefixes of length `< r` span `hankelSpace K f`, and suffixes of length `< r`
   separate `hankelSpace K f`.
4. Sufficient finite observation depth for identification:
   - Single-series zero detection at depth `< r` (sharp for every `r ≥ 1`);
   - Two-series identification at depth `< r₁ + r₂` (so `< 2r` when both have
     rank `≤ r`, sharp at `r = 1`).
5. Explicit reconstruction of a minimal `d`-dimensional predictive realization
   on `Fin d → K` solely from observations of length `< 2r` (using the finite
   Hankel block `H₀` and shifted blocks `H_a`).
6. Failure without a rank bound: for every depth `N : ℕ`, explicit finite-dim
   realizable series `f₀` (rank `0`) and `fImp N` (rank `N + 2`) agree on all
   words of length `≤ N` yet differ at length `N + 1`.
7. Degenerate cases: `f = 0` (rank `0`), empty alphabet `IsEmpty Act` (rank `≤ 1`),
   and sharp depth-`r - 1` and depth-`1` countermodels.
-/

namespace PredictiveRepresentationDiscovery

universe u v w

/-! ## Section 1: Linear realizations, Hankel space, and dimension helpers -/

/-- Run a family of linear transition maps along a finite word `w : List Act`
    from left to right: `runLinear step [a, b] v = step b (step a v)`. -/
def runLinear {K : Type u} {Act : Type v} {V : Type w}
    [Field K] [AddCommGroup V] [Module K V]
    (step : Act → (V →ₗ[K] V)) : List Act → V → V
  | [], v => v
  | a :: rest, v => runLinear step rest (step a v)

theorem runLinear_nil {K : Type u} {Act : Type v} {V : Type w}
    [Field K] [AddCommGroup V] [Module K V]
    (step : Act → (V →ₗ[K] V)) (v : V) :
    runLinear step [] v = v := rfl

theorem runLinear_cons {K : Type u} {Act : Type v} {V : Type w}
    [Field K] [AddCommGroup V] [Module K V]
    (step : Act → (V →ₗ[K] V)) (a : Act) (w : List Act) (v : V) :
    runLinear step (a :: w) v = runLinear step w (step a v) := rfl

theorem runLinear_append {K : Type u} {Act : Type v} {V : Type w}
    [Field K] [AddCommGroup V] [Module K V]
    (step : Act → (V →ₗ[K] V)) (u w : List Act) (v : V) :
    runLinear step (u ++ w) v = runLinear step w (runLinear step u v) := by
  induction u generalizing v with
  | nil => rfl
  | cons a rest ih => exact ih (step a v)

theorem runLinear_add {K : Type u} {Act : Type v} {V : Type w}
    [Field K] [AddCommGroup V] [Module K V]
    (step : Act → (V →ₗ[K] V)) :
    ∀ (w : List Act) (x y : V), runLinear step w (x + y) = runLinear step w x + runLinear step w y
  | [], _, _ => rfl
  | a :: rest, x, y => by
      simp only [runLinear, map_add]
      exact runLinear_add step rest (step a x) (step a y)

theorem runLinear_smul {K : Type u} {Act : Type v} {V : Type w}
    [Field K] [AddCommGroup V] [Module K V]
    (step : Act → (V →ₗ[K] V)) :
    ∀ (w : List Act) (c : K) (x : V), runLinear step w (c • x) = c • runLinear step w x
  | [], _, _ => rfl
  | a :: rest, c, x => by
      simp only [runLinear, map_smul]
      exact runLinear_smul step rest c (step a x)

/-- A linear realization of `f : List Act → K` on a `K`-vector space `V`. -/
structure LinearRealization (K : Type u) (Act : Type v) [Field K]
    (f : List Act → K) (V : Type w) [AddCommGroup V] [Module K V] where
  init : V
  step : Act → (V →ₗ[K] V)
  out  : V →ₗ[K] K
  realizes : ∀ w : List Act, out (runLinear step w init) = f w

/-- Transport a realization along a linear equivalence `V ≃ₗ[K] W`. -/
def LinearRealization.transport {K : Type u} {Act : Type v} {V : Type w} {W : Type*}
    [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {f : List Act → K} (R : LinearRealization K Act f V) (e : V ≃ₗ[K] W) :
    LinearRealization K Act f W where
  init := e R.init
  step a := (e.toLinearMap.comp (R.step a)).comp e.symm.toLinearMap
  out := R.out.comp e.symm.toLinearMap
  realizes := fun w => by
    have hrun : ∀ (u : List Act) (x : V),
        runLinear (fun a => (e.toLinearMap.comp (R.step a)).comp e.symm.toLinearMap) u (e x) =
          e (runLinear R.step u x) := by
      intro u
      induction u with
      | nil => intro x; rfl
      | cons a rest ih =>
        intro x
        change runLinear _ rest (e (R.step a (e.symm (e x)))) = e (runLinear R.step rest (R.step a x))
        rw [e.symm_apply_apply]
        exact ih (R.step a x)
    change R.out (e.symm (runLinear _ w (e R.init))) = f w
    rw [hrun w R.init, e.symm_apply_apply, R.realizes w]

/-- Hankel row (predictive residual function) of `f` at prefix `u`: `v ↦ f(u ++ v)`. -/
def hankelRow {K : Type u} {Act : Type v} (f : List Act → K) (u : List Act) : List Act → K :=
  fun v => f (u ++ v)

/-- The Hankel space of `f`: linear span of all predictive residual functions `hankelRow f u`. -/
def hankelSpace (K : Type u) {Act : Type v} [Field K] (f : List Act → K) :
    Submodule K (List Act → K) :=
  Submodule.span K (Set.range (hankelRow f))

/-- Left-shift linear operator on functions `List Act → K`: `(shiftLeft a g) v = g (a :: v)`. -/
def shiftLeft (K : Type u) {Act : Type v} [Field K] (a : Act) :
    (List Act → K) →ₗ[K] (List Act → K) where
  toFun g v := g (a :: v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem shiftLeft_hankelRow {K : Type u} {Act : Type v} [Field K]
    (f : List Act → K) (a : Act) (u : List Act) :
    shiftLeft K a (hankelRow f u) = hankelRow f (u ++ [a]) := by
  funext v
  change f (u ++ a :: v) = f ((u ++ [a]) ++ v)
  rw [List.append_assoc, List.singleton_append]

theorem hankelSpace_shiftLeft_invariant (K : Type u) {Act : Type v} [Field K]
    (f : List Act → K) (a : Act) :
    ∀ g ∈ hankelSpace K f, shiftLeft K a g ∈ hankelSpace K f := by
  intro g hg
  have hle : hankelSpace K f ≤ Submodule.comap (shiftLeft K a) (hankelSpace K f) := by
    unfold hankelSpace
    rw [Submodule.span_le]
    rintro _ ⟨u, rfl⟩
    change shiftLeft K a (hankelRow f u) ∈ hankelSpace K f
    rw [shiftLeft_hankelRow]
    exact Submodule.subset_span ⟨u ++ [a], rfl⟩
  exact hle hg

/-! ### Self-contained `Module.finrank` helpers -/

private theorem finrank_eq_zero_of_subsingleton {K : Type u} {V : Type w}
    [Field K] [AddCommGroup V] [Module K V] [Subsingleton V] :
    Module.finrank K V = 0 := by
  let f : V →ₗ[K] V := 0
  have h1 : Module.finrank K (LinearMap.range f) = Module.finrank K V :=
    LinearEquiv.finrank_eq
      { toFun := Subtype.val
        invFun := fun v => ⟨v, 0, Subsingleton.elim _ _⟩
        left_inv := fun ⟨_, _⟩ => Subtype.ext rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have h2 : Module.finrank K (LinearMap.ker f) = Module.finrank K V :=
    LinearEquiv.finrank_eq
      { toFun := Subtype.val
        invFun := fun v => ⟨v, rfl⟩
        left_inv := fun ⟨_, _⟩ => Subtype.ext rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [h1, h2] at hrn
  omega

private theorem eq_zero_of_finrank_eq_zero {K : Type u} {V : Type w}
    [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (h0 : Module.finrank K V = 0) (v : V) : v = 0 := by
  by_contra hv
  have hli : LinearIndependent K (fun _ : Fin 1 => v) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.sum_univ_one] at hg
    rw [Fin.eq_zero i]
    exact (smul_eq_zero.mp hg).resolve_right hv
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_fin, h0] at hcard
  omega

private theorem eq_top_of_finrank_eq {K : Type u} {V : Type w}
    [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {S : Submodule K V} (heq : Module.finrank K S = Module.finrank K V) :
    S = ⊤ := by
  have hrn := LinearMap.finrank_range_add_finrank_ker S.mkQ
  have hrange : Module.finrank K (LinearMap.range S.mkQ) = Module.finrank K (V ⧸ S) :=
    LinearEquiv.finrank_eq
      { toFun := Subtype.val
        invFun := fun q => ⟨q, Submodule.Quotient.mk_surjective S q⟩
        left_inv := fun ⟨_, _⟩ => Subtype.ext rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have hker : Module.finrank K (LinearMap.ker S.mkQ) = Module.finrank K S :=
    LinearEquiv.finrank_eq
      { toFun := fun ⟨x, hx⟩ => ⟨x, (Submodule.Quotient.mk_eq_zero S).mp hx⟩
        invFun := fun ⟨x, hx⟩ => ⟨x, (Submodule.Quotient.mk_eq_zero S).mpr hx⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have hq0 : Module.finrank K (V ⧸ S) = 0 := by
    rw [hrange, hker, heq] at hrn
    omega
  ext x
  exact ⟨fun _ => trivial, fun _ =>
    (Submodule.Quotient.mk_eq_zero S).mp (eq_zero_of_finrank_eq_zero hq0 (S.mkQ x))⟩

private theorem finrank_lt_of_lt {K : Type u} {V : Type w}
    [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {A B : Submodule K V} (hlt : A < B) :
    Module.finrank K A < Module.finrank K B := by
  have hle : A ≤ B := le_of_lt hlt
  have hcard_le : Module.finrank K A ≤ Module.finrank K B :=
    LinearMap.finrank_le_finrank_of_injective (Submodule.inclusion_injective hle)
  by_contra hnot
  have heq : Module.finrank K A = Module.finrank K B := by omega
  let A' : Submodule K B := Submodule.comap B.subtype A
  have eA : A' ≃ₗ[K] A :=
    { toFun := fun ⟨⟨x, _⟩, hx⟩ => ⟨x, hx⟩
      invFun := fun ⟨x, hx⟩ => ⟨⟨x, hle hx⟩, hx⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hA'top : A' = ⊤ := eq_top_of_finrank_eq ((LinearEquiv.finrank_eq eA).trans heq)
  have hBA : B ≤ A := fun x hxB => by
    have hmem : (⟨x, hxB⟩ : B) ∈ A' := by rw [hA'top]; trivial
    exact hmem
  exact (ne_of_lt hlt) (le_antisymm hle hBA)

private theorem finrank_range_eq_one_of_ne_zero {K : Type u} {V : Type w}
    [Field K] [AddCommGroup V] [Module K V]
    (f : V →ₗ[K] K) {v₀ : V} (hv₀ : f v₀ ≠ 0) :
    Module.finrank K (LinearMap.range f) = 1 := by
  let e : K ≃ₗ[K] LinearMap.range f :=
    { toFun := fun c => ⟨c, (c * (f v₀)⁻¹) • v₀, by
        rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv₀, mul_one]⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, _⟩ => Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
  rw [← LinearEquiv.finrank_eq e, Module.finrank_self]

private theorem finrank_fin_fun {K : Type u} [Field K] :
    ∀ n : ℕ, Module.finrank K (Fin n → K) = n
  | 0 => by
      haveI : Subsingleton (Fin 0 → K) := ⟨fun f g => funext fun i => Fin.elim0 i⟩
      exact finrank_eq_zero_of_subsingleton
  | n + 1 => by
      let ev : (Fin (n + 1) → K) →ₗ[K] K :=
        { toFun := fun f => f 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      have hv₀ : ev (Pi.single 0 (1 : K)) ≠ 0 := by simp [ev]
      have hr : Module.finrank K (LinearMap.range ev) = 1 :=
        finrank_range_eq_one_of_ne_zero ev hv₀
      let eKer : (Fin n → K) ≃ₗ[K] LinearMap.ker ev :=
        { toFun := fun g => ⟨Fin.cons 0 g, rfl⟩
          invFun := fun f i => f.val i.succ
          left_inv := fun g => funext fun i => rfl
          right_inv := fun f => Subtype.ext (funext fun i => by
            refine Fin.cases ?_ (fun j => rfl) i
            exact f.property.symm)
          map_add' := fun g₁ g₂ => Subtype.ext (funext fun i => by
            refine Fin.cases ?_ (fun j => rfl) i
            simp)
          map_smul' := fun c g => Subtype.ext (funext fun i => by
            refine Fin.cases ?_ (fun j => rfl) i
            simp) }
      have hk : Module.finrank K (LinearMap.ker ev) = n := by
        rw [← LinearEquiv.finrank_eq eKer, finrank_fin_fun n]
      have hrn := LinearMap.finrank_range_add_finrank_ker ev
      rw [hr, hk] at hrn
      omega

private theorem surjective_of_injective_same_finrank {K : Type u} {V W : Type*}
    [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (f : V →ₗ[K] W) (hinj : Function.Injective f)
    (heq : Module.finrank K V = Module.finrank K W) :
    Function.Surjective f := by
  have hrf : Module.finrank K (LinearMap.range f) = Module.finrank K W := by
    have hker0 : Module.finrank K (LinearMap.ker f) = 0 := by
      haveI : Subsingleton (LinearMap.ker f) :=
        ⟨fun a b => Subtype.ext (hinj (a.property.trans b.property.symm))⟩
      exact finrank_eq_zero_of_subsingleton
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    omega
  have htop : LinearMap.range f = ⊤ := eq_top_of_finrank_eq hrf
  intro w
  have hw : w ∈ LinearMap.range f := by rw [htop]; trivial
  exact hw

/-! ## Section 2: Canonical Hankel realization & Fliess–Carlyle–Paz characterization -/

/-- The canonical minimal realization of `f` on its Hankel space `hankelSpace K f` (constructive). -/
def canonicalHankelRealization (K : Type u) {Act : Type v} [Field K] (f : List Act → K) :
    LinearRealization K Act f (hankelSpace K f) where
  init := ⟨hankelRow f [], Submodule.subset_span ⟨[], rfl⟩⟩
  step a :=
    { toFun := fun g => ⟨shiftLeft K a g.val, hankelSpace_shiftLeft_invariant K f a g.val g.property⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
  out :=
    { toFun := fun g => g.val []
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  realizes := fun w => by
    have hrun : ∀ (u t : List Act),
        (runLinear (fun a =>
          ({ toFun := fun g : hankelSpace K f =>
              ⟨shiftLeft K a g.val, hankelSpace_shiftLeft_invariant K f a g.val g.property⟩
             map_add' := fun _ _ => Subtype.ext rfl
             map_smul' := fun _ _ => Subtype.ext rfl } : hankelSpace K f →ₗ[K] hankelSpace K f))
          t ⟨hankelRow f u, Submodule.subset_span ⟨u, rfl⟩⟩).val = hankelRow f (u ++ t) := by
      intro u t
      induction t generalizing u with
      | nil => simp [runLinear]
      | cons a rest ih =>
        have hstep :
            (⟨shiftLeft K a (hankelRow f u),
              hankelSpace_shiftLeft_invariant K f a (hankelRow f u)
                (Submodule.subset_span ⟨u, rfl⟩)⟩ : hankelSpace K f) =
            ⟨hankelRow f (u ++ [a]), Submodule.subset_span ⟨u ++ [a], rfl⟩⟩ :=
          Subtype.ext (shiftLeft_hankelRow f a u)
        change (runLinear _ rest (⟨shiftLeft K a (hankelRow f u),
              hankelSpace_shiftLeft_invariant K f a (hankelRow f u)
                (Submodule.subset_span ⟨u, rfl⟩)⟩ : hankelSpace K f) : hankelSpace K f).val = hankelRow f (u ++ a :: rest)
        rw [hstep, ih (u ++ [a]), List.append_assoc, List.singleton_append]
    change (runLinear _ w (⟨hankelRow f [], Submodule.subset_span ⟨[], rfl⟩⟩ : hankelSpace K f) :
      hankelSpace K f).val [] = f w
    rw [hrun [] w]
    change f (([] ++ w) ++ []) = f w
    simp

/-- Observability map of any realization `R`: sends `x : V` to its future prediction `v ↦ out(run v x)`. -/
def obsMap {K : Type u} {Act : Type v} {V : Type w}
    [Field K] [AddCommGroup V] [Module K V]
    {f : List Act → K} (R : LinearRealization K Act f V) :
    V →ₗ[K] (List Act → K) where
  toFun x v := R.out (runLinear R.step v x)
  map_add' x y := funext fun v => by rw [runLinear_add, map_add]; rfl
  map_smul' c x := funext fun v => by rw [runLinear_smul, map_smul]; rfl

theorem obsMap_run_init {K : Type u} {Act : Type v} {V : Type w}
    [Field K] [AddCommGroup V] [Module K V]
    {f : List Act → K} (R : LinearRealization K Act f V) (u : List Act) :
    obsMap R (runLinear R.step u R.init) = hankelRow f u := by
  funext v
  change R.out (runLinear R.step v (runLinear R.step u R.init)) = f (u ++ v)
  rw [← runLinear_append, R.realizes]

theorem hankelSpace_le_range_obsMap {K : Type u} {Act : Type v} {V : Type w}
    [Field K] [AddCommGroup V] [Module K V]
    {f : List Act → K} (R : LinearRealization K Act f V) :
    hankelSpace K f ≤ LinearMap.range (obsMap R) := by
  unfold hankelSpace
  rw [Submodule.span_le]
  rintro _ ⟨u, rfl⟩
  exact ⟨runLinear R.step u R.init, obsMap_run_init R u⟩

/-- Necessity & exact lower bound: any finite-dimensional linear realization of `f` on `V`
    forces `hankelSpace K f` to be finite-dimensional with `finrank (hankelSpace K f) ≤ finrank V`. -/
theorem finiteDimensional_hankelSpace_of_realization {K : Type u} {Act : Type v} {V : Type w}
    [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {f : List Act → K} (R : LinearRealization K Act f V) :
    FiniteDimensional K (hankelSpace K f) ∧
      Module.finrank K (hankelSpace K f) ≤ Module.finrank K V := by
  have hle := hankelSpace_le_range_obsMap R
  haveI : FiniteDimensional K (LinearMap.range (obsMap R)) :=
    LinearMap.finiteDimensional_range (obsMap R)
  haveI : FiniteDimensional K (hankelSpace K f) :=
    FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  have h1 : Module.finrank K (hankelSpace K f) ≤ Module.finrank K (LinearMap.range (obsMap R)) :=
    LinearMap.finrank_le_finrank_of_injective (Submodule.inclusion_injective hle)
  have hrn := LinearMap.finrank_range_add_finrank_ker (obsMap R)
  exact ⟨inferInstance, by omega⟩

/-- Extract a finite basis `Fin (finrank V) → S` from any spanning set `S` of a finite-dim space. -/
private theorem exists_fin_basis_from_spanning {K : Type u}
    [Field K] :
    ∀ (n : ℕ) (W : Type w) [AddCommGroup W] [Module K W] [FiniteDimensional K W]
      (S : Set W),
      Module.finrank K W = n →
      Submodule.span K S = ⊤ →
      ∃ b : Fin n → W,
        (∀ i, b i ∈ S) ∧
        LinearIndependent K b ∧
        Submodule.span K (Set.range b) = ⊤
  | 0, W, _, _, _, _, h0, _ => by
      refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_, ?_⟩
      · rw [Fintype.linearIndependent_iff]; intro _ _ i; exact Fin.elim0 i
      · ext x
        exact ⟨fun _ => trivial, fun _ => by
          rw [eq_zero_of_finrank_eq_zero h0 x]
          exact Submodule.zero_mem _⟩
  | n + 1, W, _, _, _, S, hdim, hspan => by
      have hex : ∃ s₀ ∈ S, s₀ ≠ (0 : W) := by
        by_contra hno
        have hS0 : S ⊆ {0} := fun s hs => Classical.byContradiction fun hne => hno ⟨s, hs, hne⟩
        have htop_bot : (⊤ : Submodule K W) ≤ ⊥ := by
          rw [← hspan, Submodule.span_le]
          exact hS0
        haveI : Subsingleton W := ⟨fun a b => by
          have ha : a ∈ (⊥ : Submodule K W) := htop_bot trivial
          have hb : b ∈ (⊥ : Submodule K W) := htop_bot trivial
          exact ha.trans hb.symm⟩
        have h0 := finrank_eq_zero_of_subsingleton (K := K) (V := W)
        omega
      rcases hex with ⟨s₀, hs₀S, hs₀ne⟩
      let L0 : Submodule K W := Submodule.span K {s₀}
      let Q := W ⧸ L0
      have hL0_dim : Module.finrank K L0 = 1 := by
        let e : K ≃ₗ[K] L0 :=
          { toFun := fun c => ⟨c • s₀, Submodule.mem_span_singleton.mpr ⟨c, rfl⟩⟩
            invFun := fun v => Classical.choose (Submodule.mem_span_singleton.mp v.property)
            left_inv := fun c => by
              have hmem : c • s₀ ∈ Submodule.span K {s₀} := Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
              have hspec := Classical.choose_spec
                (Submodule.mem_span_singleton.mp hmem)
              have hsub : (Classical.choose
                (Submodule.mem_span_singleton.mp hmem) - c) • s₀ = 0 := by
                rw [sub_smul, sub_eq_zero]; exact hspec
              exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hs₀ne)
            right_inv := fun v => Subtype.ext
              (Classical.choose_spec (Submodule.mem_span_singleton.mp v.property))
            map_add' := fun a b => Subtype.ext (add_smul a b s₀)
            map_smul' := fun a b => Subtype.ext (by simp [mul_smul]) }
        rw [← LinearEquiv.finrank_eq e, Module.finrank_self]
      have hQ_dim : Module.finrank K Q = n := by
        have hrn := LinearMap.finrank_range_add_finrank_ker L0.mkQ
        have hr : Module.finrank K (LinearMap.range L0.mkQ) = Module.finrank K Q :=
          LinearEquiv.finrank_eq
            { toFun := Subtype.val
              invFun := fun q => ⟨q, Submodule.Quotient.mk_surjective L0 q⟩
              left_inv := fun ⟨_, _⟩ => Subtype.ext rfl
              right_inv := fun _ => rfl
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
        have hk : Module.finrank K (LinearMap.ker L0.mkQ) = Module.finrank K L0 :=
          LinearEquiv.finrank_eq
            { toFun := fun ⟨x, hx⟩ => ⟨x, (Submodule.Quotient.mk_eq_zero L0).mp hx⟩
              invFun := fun ⟨x, hx⟩ => ⟨x, (Submodule.Quotient.mk_eq_zero L0).mpr hx⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
        rw [hr, hk, hL0_dim, hdim] at hrn
        omega
      have hQ_span : Submodule.span K (L0.mkQ '' S) = ⊤ := by
        rw [← Submodule.map_span, hspan]
        ext q
        exact ⟨fun _ => trivial, fun _ =>
          let ⟨w, hw⟩ := Submodule.Quotient.mk_surjective L0 q
          ⟨w, trivial, hw⟩⟩
      obtain ⟨q, hq_mem, hq_li, hq_span⟩ :=
        exists_fin_basis_from_spanning n Q (L0.mkQ '' S) hQ_dim hQ_span
      let lift : Fin n → W := fun i => Classical.choose (hq_mem i)
      have hlift_S : ∀ i, lift i ∈ S := fun i => (Classical.choose_spec (hq_mem i)).1
      have hlift_q : ∀ i, L0.mkQ (lift i) = q i := fun i => (Classical.choose_spec (hq_mem i)).2
      let b : Fin (n + 1) → W := Fin.cons s₀ lift
      refine ⟨b, ?_, ?_, ?_⟩
      · intro i; refine Fin.cases hs₀S hlift_S i
      · rw [Fintype.linearIndependent_iff]
        intro c hc
        have hq0 : ∑ i : Fin n, c i.succ • q i = 0 := by
          have hm := congrArg L0.mkQ hc
          rw [map_zero, Fin.sum_univ_succ, map_add, map_smul, map_sum] at hm
          have hs0 : L0.mkQ s₀ = 0 :=
            (Submodule.Quotient.mk_eq_zero L0).mpr (Submodule.subset_span rfl)
          simp only [b, Fin.cons_zero, Fin.cons_succ, hs0, smul_zero, zero_add, map_smul, hlift_q] at hm
          exact hm
        have htail : ∀ i : Fin n, c i.succ = 0 := (Fintype.linearIndependent_iff.mp hq_li) _ hq0
        have hhead : c 0 = 0 := by
          rw [Fin.sum_univ_succ] at hc
          simp only [b, Fin.cons_zero, Fin.cons_succ] at hc
          have hsum0 : ∑ i : Fin n, c i.succ • lift i = 0 :=
            Finset.sum_eq_zero fun i _ => by rw [htail i, zero_smul]
          rw [hsum0, add_zero] at hc
          exact (smul_eq_zero.mp hc).resolve_right hs₀ne
        intro i
        exact Fin.cases hhead htail i
      · ext x
        refine ⟨fun _ => trivial, fun _ => ?_⟩
        have hqx : L0.mkQ x ∈ Submodule.span K (Set.range q) := by rw [hq_span]; trivial
        have hrange_eq : Set.range q = L0.mkQ '' Set.range lift := by
          ext y
          constructor
          · rintro ⟨i, rfl⟩; exact ⟨lift i, ⟨i, rfl⟩, hlift_q i⟩
          · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, (hlift_q i).symm⟩
        rw [hrange_eq, ← Submodule.map_span] at hqx
        rcases hqx with ⟨y, hy_span, hqy⟩
        have hdiff : x - y ∈ L0 := by
          rw [← Submodule.ker_mkQ L0, LinearMap.mem_ker, map_sub, hqy, sub_self]
        rcases Submodule.mem_span_singleton.mp hdiff with ⟨c₀, hc₀⟩
        have hx_eq : x = c₀ • s₀ + y := by
          rw [hc₀]; abel
        rw [hx_eq]
        refine Submodule.add_mem _ (Submodule.smul_mem _ c₀ (Submodule.subset_span ⟨0, rfl⟩)) ?_
        have hsub : Submodule.span K (Set.range lift) ≤ Submodule.span K (Set.range b) := by
          rw [Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          exact Submodule.subset_span ⟨i.succ, rfl⟩
        exact hsub hy_span

/-- Any finite-dimensional vector space `V` of dimension `d` is linearly equivalent to `Fin d → K`. -/
private noncomputable def equivFinFun {K : Type u} {V : Type w}
    [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] :
    (Fin (Module.finrank K V) → K) ≃ₗ[K] V := by
  have hspan : Submodule.span K (Set.univ : Set V) = ⊤ := by
    ext x; exact ⟨fun _ => trivial, fun _ => Submodule.subset_span trivial⟩
  let h := exists_fin_basis_from_spanning (K := K) (Module.finrank K V) V Set.univ rfl hspan
  let b : Fin (Module.finrank K V) → V := Classical.choose h
  have hb : LinearIndependent K b ∧ Submodule.span K (Set.range b) = ⊤ :=
    ⟨(Classical.choose_spec h).2.1, (Classical.choose_spec h).2.2⟩
  let φ : (Fin (Module.finrank K V) → K) →ₗ[K] V :=
    { toFun := fun c => ∑ i, c i • b i
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    funext i
    exact (Fintype.linearIndependent_iff.mp hb.1) c hc i
  have hsurj : Function.Surjective φ :=
    surjective_of_injective_same_finrank φ hinj (finrank_fin_fun _)
  exact LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩

/-- Fliess–Carlyle–Paz Characterization Theorem:
    `f : List Act → K` has finite Hankel rank iff `f` admits a finite-dimensional linear
    realization (equivalently on `Fin d → K` for some `d`), and the minimum realization
    dimension equals `Module.finrank K (hankelSpace K f)`. -/
theorem finite_hankel_rank_iff_realizable (K : Type u) {Act : Type v} [Field K]
    (f : List Act → K) :
    FiniteDimensional K (hankelSpace K f) ↔
      ∃ d : ℕ, Nonempty (LinearRealization K Act f (Fin d → K)) := by
  constructor
  · intro hfin
    let e := (equivFinFun (K := K) (V := hankelSpace K f)).symm
    exact ⟨Module.finrank K (hankelSpace K f), ⟨(canonicalHankelRealization K f).transport e⟩⟩
  · rintro ⟨d, ⟨R⟩⟩
    exact (finiteDimensional_hankelSpace_of_realization R).1

/-- Exact minimality of `hankelRank`: for finite-dimensional `hankelSpace K f`,
    `d = finrank (hankelSpace K f)` is attained and lower-bounds every finite-dim realization. -/
theorem minimal_realization_dimension (K : Type u) {Act : Type v} [Field K]
    (f : List Act → K) [FiniteDimensional K (hankelSpace K f)] :
    Nonempty (LinearRealization K Act f (Fin (Module.finrank K (hankelSpace K f)) → K)) ∧
      ∀ (V : Type w) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
        (_ : LinearRealization K Act f V),
        Module.finrank K (hankelSpace K f) ≤ Module.finrank K V := by
  refine ⟨⟨(canonicalHankelRealization K f).transport (equivFinFun (K := K)).symm⟩, ?_⟩
  intro V _ _ _ R
  exact (finiteDimensional_hankelSpace_of_realization R).2

/-! ## Section 3: Exact prefix and suffix stabilization under a known rank bound `r` -/

/-- Prefix-depth-`k` Hankel subspace: span of `hankelRow f u` with `u.length ≤ k`. -/
def prefixSpace (K : Type u) {Act : Type v} [Field K] (f : List Act → K) (k : ℕ) :
    Submodule K (hankelSpace K f) :=
  Submodule.span K {g : hankelSpace K f | ∃ u : List Act, u.length ≤ k ∧ g.val = hankelRow f u}

theorem prefixSpace_mono (K : Type u) {Act : Type v} [Field K] (f : List Act → K)
    {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    prefixSpace K f k₁ ≤ prefixSpace K f k₂ := by
  unfold prefixSpace
  apply Submodule.span_mono
  rintro g ⟨u, hu, heq⟩
  exact ⟨u, Nat.le_trans hu h, heq⟩

/-- One-step shift-stabilization: if `prefixSpace K f (k + 1) = prefixSpace K f k`,
    then `prefixSpace K f k = ⊤` (contains all Hankel rows, 100% constructive). -/
theorem prefixSpace_eq_top_of_step_eq (K : Type u) {Act : Type v} [Field K]
    (f : List Act → K) {k : ℕ}
    (heq : prefixSpace K f (k + 1) = prefixSpace K f k) :
    prefixSpace K f k = ⊤ := by
  let S : Act → (hankelSpace K f →ₗ[K] hankelSpace K f) :=
    (canonicalHankelRealization K f).step
  have hinv : ∀ (a : Act) (g : hankelSpace K f),
      g ∈ prefixSpace K f k → S a g ∈ prefixSpace K f k := by
    intro a g hg
    have hle : prefixSpace K f k ≤ Submodule.comap (S a) (prefixSpace K f k) := by
      unfold prefixSpace
      rw [Submodule.span_le]
      rintro _ ⟨u, hu, hgu⟩
      change S a _ ∈ prefixSpace K f k
      rw [← heq]
      refine Submodule.subset_span ⟨u ++ [a], by simp; omega, ?_⟩
      change shiftLeft K a _ = hankelRow f (u ++ [a])
      rw [hgu, shiftLeft_hankelRow]
    exact hle hg
  have hall_rows : ∀ (u : List Act),
      (⟨hankelRow f u, Submodule.subset_span ⟨u, rfl⟩⟩ : hankelSpace K f) ∈ prefixSpace K f k := by
    intro u
    induction u using List.reverseRecOn with
    | nil =>
      exact Submodule.subset_span ⟨[], Nat.zero_le k, rfl⟩
    | append_singleton u a ih =>
      have hstep : S a ⟨hankelRow f u, Submodule.subset_span ⟨u, rfl⟩⟩ =
          ⟨hankelRow f (u ++ [a]), Submodule.subset_span ⟨u ++ [a], rfl⟩⟩ :=
        Subtype.ext (shiftLeft_hankelRow f a u)
      rw [← hstep]
      exact hinv a _ ih
  have hmap_top : Submodule.map (hankelSpace K f).subtype (prefixSpace K f k) = hankelSpace K f := by
    apply le_antisymm
    · rintro _ ⟨g, _, rfl⟩; exact g.property
    · unfold hankelSpace
      rw [Submodule.span_le]
      rintro _ ⟨u, rfl⟩
      exact ⟨⟨hankelRow f u, Submodule.subset_span ⟨u, rfl⟩⟩, hall_rows u, rfl⟩
  ext g
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  have hg : g.val ∈ Submodule.map (hankelSpace K f).subtype (prefixSpace K f k) := by
    rw [hmap_top]; exact g.property
  rcases hg with ⟨g', hg', hval⟩
  exact (Subtype.ext hval) ▸ hg'

/-- Prefix stabilization bound: if `finrank (hankelSpace K f) ≤ r`, then
    prefixes of length `< r` (equivalently `≤ r - 1` when `r ≥ 1`) already span `hankelSpace K f`. -/
theorem prefixSpace_stabilizes (K : Type u) {Act : Type v} [Field K]
    (f : List Act → K) [FiniteDimensional K (hankelSpace K f)]
    {r : ℕ} (hr : Module.finrank K (hankelSpace K f) ≤ r) :
    Submodule.span K {g : hankelSpace K f | ∃ u : List Act, u.length < r ∧ g.val = hankelRow f u} = ⊤ := by
  cases r with
  | zero =>
    have h0 : Module.finrank K (hankelSpace K f) = 0 := Nat.le_zero.mp hr
    ext g
    exact ⟨fun _ => trivial, fun _ => by
      rw [eq_zero_of_finrank_eq_zero h0 g]; exact Submodule.zero_mem _⟩
  | succ m =>
    have hset : {g : hankelSpace K f | ∃ u : List Act, u.length < m + 1 ∧ g.val = hankelRow f u} =
        {g : hankelSpace K f | ∃ u : List Act, u.length ≤ m ∧ g.val = hankelRow f u} := by
      ext g; simp [Nat.lt_succ_iff]
    rw [hset]
    change prefixSpace K f m = ⊤
    by_cases hf0 : f = 0
    · haveI : Subsingleton (hankelSpace K f) := ⟨fun a b => Subtype.ext (by
        have hbot : hankelSpace K f ≤ ⊥ := by
          unfold hankelSpace; rw [Submodule.span_le]
          rintro _ ⟨u, rfl⟩; funext v; simp [hankelRow, hf0]
        have ha : a.val = 0 := hbot a.property
        have hb : b.val = 0 := hbot b.property
        exact ha.trans hb.symm)⟩
      ext g; exact ⟨fun _ => trivial, fun _ => by rw [Subsingleton.elim g 0]; exact Submodule.zero_mem _⟩
    · have hR0_pos : 1 ≤ Module.finrank K (prefixSpace K f 0) := by
        by_contra hlt
        have h0 : Module.finrank K (prefixSpace K f 0) = 0 := by omega
        have hmem : (⟨hankelRow f [], Submodule.subset_span ⟨[], rfl⟩⟩ : hankelSpace K f) ∈
            prefixSpace K f 0 := Submodule.subset_span ⟨[], le_rfl, rfl⟩
        have hz := congrArg Subtype.val
          (eq_zero_of_finrank_eq_zero h0
            (⟨(⟨hankelRow f [], Submodule.subset_span ⟨[], rfl⟩⟩ : hankelSpace K f), hmem⟩ : prefixSpace K f 0))
        have hf_eq : f = 0 := by
          funext v
          have hv := congrFun (congrArg Subtype.val hz) v
          simpa [hankelRow] using hv
        exact hf0 hf_eq
      have hex_eq : ∃ k ≤ m, prefixSpace K f (k + 1) = prefixSpace K f k := by
        by_contra hno
        have hstrict : ∀ k ≤ m, Module.finrank K (prefixSpace K f k) <
            Module.finrank K (prefixSpace K f (k + 1)) := by
          intro k hk
          have hlt : prefixSpace K f k < prefixSpace K f (k + 1) :=
            lt_of_le_of_ne (prefixSpace_mono K f (Nat.le_succ k))
              (fun heq => hno ⟨k, hk, heq.symm⟩)
          exact finrank_lt_of_lt hlt
        have hgrow : ∀ j ≤ m + 1, 1 + j ≤ Module.finrank K (prefixSpace K f j) := by
          intro j
          induction j with
          | zero => intro _; omega
          | succ j ih =>
            intro hj
            have h1 := ih (by omega)
            have h2 := hstrict j (by omega)
            omega
        have hbig := hgrow (m + 1) le_rfl
        have hbound : Module.finrank K (prefixSpace K f (m + 1)) ≤ Module.finrank K (hankelSpace K f) :=
          LinearMap.finrank_le_finrank_of_injective (Submodule.subtype_injective _)
        omega
      rcases hex_eq with ⟨k, hkm, hkeq⟩
      have htop_k := prefixSpace_eq_top_of_step_eq K f hkeq
      exact le_antisymm le_top (htop_k ▸ prefixSpace_mono K f hkm)

/-- Suffix-depth-`m` kernel inside `hankelSpace K f`: elements vanishing on all words of length `≤ m`. -/
def suffixKer (K : Type u) {Act : Type v} [Field K] (f : List Act → K) (m : ℕ) :
    Submodule K (hankelSpace K f) where
  carrier := {g : hankelSpace K f | ∀ v : List Act, v.length ≤ m → g.val v = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {a b} ha hb v hv => by change a.val v + b.val v = 0; rw [ha v hv, hb v hv, add_zero]
  smul_mem' := fun c x hx v hv => by change c * x.val v = 0; rw [hx v hv, mul_zero]

theorem suffixKer_anti (K : Type u) {Act : Type v} [Field K] (f : List Act → K)
    {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    suffixKer K f m₂ ≤ suffixKer K f m₁ :=
  fun _ hg v hv => hg v (Nat.le_trans hv h)

/-- One-step suffix stabilization: if `suffixKer K f (m + 1) = suffixKer K f m`,
    then `suffixKer K f m = ⊥` (100% constructive). -/
theorem suffixKer_eq_bot_of_step_eq (K : Type u) {Act : Type v} [Field K]
    (f : List Act → K) {m : ℕ}
    (heq : suffixKer K f (m + 1) = suffixKer K f m) :
    suffixKer K f m = ⊥ := by
  have hshift : ∀ (a : Act) (g : hankelSpace K f),
      g ∈ suffixKer K f m →
      (⟨shiftLeft K a g.val, hankelSpace_shiftLeft_invariant K f a g.val g.property⟩ :
        hankelSpace K f) ∈ suffixKer K f m := by
    intro a g hg v hv
    have hg1 : g ∈ suffixKer K f (m + 1) := heq.symm ▸ hg
    exact hg1 (a :: v) (by simp; omega)
  have hzero : ∀ (v : List Act) (g : hankelSpace K f), g ∈ suffixKer K f m → g.val v = 0 := by
    intro v
    induction v with
    | nil => intro g hg; exact hg [] (Nat.zero_le m)
    | cons a rest ih =>
      intro g hg
      exact ih ⟨shiftLeft K a g.val, hankelSpace_shiftLeft_invariant K f a g.val g.property⟩
        (hshift a g hg)
  ext g
  refine ⟨fun hg => Subtype.ext (funext fun v => hzero v g hg), fun h => ?_⟩
  rw [show g = 0 from h]
  exact Submodule.zero_mem _

/-- Suffix stabilization bound: if `finrank (hankelSpace K f) ≤ r`, any `g ∈ hankelSpace K f`
    vanishing on all suffixes of length `< r` is identically `0`. -/
theorem suffixKer_stabilizes (K : Type u) {Act : Type v} [Field K]
    (f : List Act → K) [FiniteDimensional K (hankelSpace K f)]
    {r : ℕ} (hr : Module.finrank K (hankelSpace K f) ≤ r) :
    ∀ g : hankelSpace K f, (∀ v : List Act, v.length < r → g.val v = 0) → g = 0 := by
  cases r with
  | zero =>
    intro g _
    exact eq_zero_of_finrank_eq_zero (Nat.le_zero.mp hr) g
  | succ m =>
    intro g hg
    have hgm : g ∈ suffixKer K f m := fun v hv => hg v (Nat.lt_succ_of_le hv)
    suffices hbot : suffixKer K f m = ⊥ by
      rw [hbot] at hgm
      exact hgm
    by_cases hf0 : f = 0
    · haveI : Subsingleton (hankelSpace K f) := ⟨fun a b => Subtype.ext (by
        have hbot' : hankelSpace K f ≤ ⊥ := by
          unfold hankelSpace; rw [Submodule.span_le]
          rintro _ ⟨u, rfl⟩; funext v; simp [hankelRow, hf0]
        exact (hbot' a.property).trans (hbot' b.property).symm)⟩
      ext x; exact ⟨fun _ => Subsingleton.elim x 0, fun h => h ▸ Submodule.zero_mem _⟩
    · have hK0_lt : suffixKer K f 0 < ⊤ := by
        refine lt_of_le_of_ne le_top ?_
        intro htop
        apply hf0
        funext u
        have hu : (⟨hankelRow f u, Submodule.subset_span ⟨u, rfl⟩⟩ : hankelSpace K f) ∈
            suffixKer K f 0 := by rw [htop]; trivial
        have h0 := hu [] le_rfl
        simpa [hankelRow] using h0
      have hK0_le : Module.finrank K (suffixKer K f 0) ≤ m := by
        have hlt := finrank_lt_of_lt hK0_lt
        have htop_eq : Module.finrank K (⊤ : Submodule K (hankelSpace K f)) =
            Module.finrank K (hankelSpace K f) :=
          LinearEquiv.finrank_eq
            { toFun := Subtype.val, invFun := fun x => ⟨x, trivial⟩
              left_inv := fun _ => rfl, right_inv := fun _ => rfl
              map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        rw [htop_eq] at hlt
        omega
      have hex_eq : ∃ k ≤ m, suffixKer K f (k + 1) = suffixKer K f k := by
        by_contra hno
        have hstrict : ∀ k ≤ m, Module.finrank K (suffixKer K f (k + 1)) <
            Module.finrank K (suffixKer K f k) := by
          intro k hk
          exact finrank_lt_of_lt (lt_of_le_of_ne (suffixKer_anti K f (Nat.le_succ k))
            (fun heq => hno ⟨k, hk, heq⟩))
        have hdrop : ∀ j ≤ m + 1, Module.finrank K (suffixKer K f j) + j ≤ m := by
          intro j
          induction j with
          | zero => intro _; omega
          | succ j ih =>
            intro hj
            have h1 := ih (by omega)
            have h2 := hstrict j (by omega)
            omega
        have hbad := hdrop (m + 1) le_rfl
        omega
      rcases hex_eq with ⟨k, hkm, hkeq⟩
      have hbot_k := suffixKer_eq_bot_of_step_eq K f hkeq
      exact le_antisymm (hbot_k ▸ suffixKer_anti K f hkm) bot_le

/-! ## Section 4: Exact finite observation depth for identification -/

/-- Single-series zero detection at depth `< r`: if `hankelRank f ≤ r` and `f` vanishes on
    all words of length `< r`, then `f = 0` everywhere. -/
theorem eq_zero_of_agree_zero_lt_rank (K : Type u) {Act : Type v} [Field K]
    (f : List Act → K) [FiniteDimensional K (hankelSpace K f)]
    {r : ℕ} (hr : Module.finrank K (hankelSpace K f) ≤ r)
    (hobs : ∀ w : List Act, w.length < r → f w = 0) :
    f = 0 := by
  have hg0 : (⟨hankelRow f [], Submodule.subset_span ⟨[], rfl⟩⟩ : hankelSpace K f) = 0 :=
    suffixKer_stabilizes K f hr ⟨hankelRow f [], Submodule.subset_span ⟨[], rfl⟩⟩
      (fun v hv => by simpa [hankelRow] using hobs v hv)
  funext w
  have hw := congrFun (congrArg Subtype.val hg0) w
  simpa [hankelRow] using hw

/-- Rank subadditivity for differences: `hankelRank (f - g) ≤ hankelRank f + hankelRank g`. -/
theorem finiteDimensional_hankelSpace_sub (K : Type u) {Act : Type v} [Field K]
    (f g : List Act → K)
    [FiniteDimensional K (hankelSpace K f)] [FiniteDimensional K (hankelSpace K g)] :
    FiniteDimensional K (hankelSpace K (f - g)) ∧
      Module.finrank K (hankelSpace K (f - g)) ≤
        Module.finrank K (hankelSpace K f) + Module.finrank K (hankelSpace K g) := by
  let addMap : (hankelSpace K f × hankelSpace K g) →ₗ[K] (List Act → K) :=
    { toFun := fun p => p.1.val - p.2.val
      map_add' := fun p q => by simp [sub_add_sub_comm]
      map_smul' := fun c p => by simp [smul_sub] }
  have hle : hankelSpace K (f - g) ≤ LinearMap.range addMap := by
    unfold hankelSpace
    rw [Submodule.span_le]
    rintro _ ⟨u, rfl⟩
    refine ⟨(⟨hankelRow f u, Submodule.subset_span ⟨u, rfl⟩⟩,
             ⟨hankelRow g u, Submodule.subset_span ⟨u, rfl⟩⟩), ?_⟩
    funext v
    rfl
  haveI : FiniteDimensional K (LinearMap.range addMap) := LinearMap.finiteDimensional_range addMap
  haveI : FiniteDimensional K (hankelSpace K (f - g)) :=
    FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  have h1 := LinearMap.finrank_le_finrank_of_injective (Submodule.inclusion_injective hle)
  have hrn := LinearMap.finrank_range_add_finrank_ker addMap
  have hprod : Module.finrank K (hankelSpace K f × hankelSpace K g) =
      Module.finrank K (hankelSpace K f) + Module.finrank K (hankelSpace K g) := by
    let p1 : (hankelSpace K f × hankelSpace K g) →ₗ[K] hankelSpace K f := LinearMap.fst K _ _
    have hr : Module.finrank K (LinearMap.range p1) = Module.finrank K (hankelSpace K f) :=
      LinearEquiv.finrank_eq
        { toFun := Subtype.val, invFun := fun x => ⟨x, (x, 0), rfl⟩
          left_inv := fun ⟨_, _⟩ => Subtype.ext rfl, right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hk : Module.finrank K (LinearMap.ker p1) = Module.finrank K (hankelSpace K g) :=
      LinearEquiv.finrank_eq
        { toFun := fun p => p.val.2
          invFun := fun y => ⟨(0, y), rfl⟩
          left_inv := fun ⟨⟨x, y⟩, hx⟩ => Subtype.ext (Prod.ext hx.symm rfl)
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
    have hpr := LinearMap.finrank_range_add_finrank_ker p1
    rw [hr, hk] at hpr
    exact hpr.symm
  exact ⟨inferInstance, by omega⟩

/-- Two-series finite-depth identification theorem:
    if `hankelRank f ≤ r₁`, `hankelRank g ≤ r₂`, and `f w = g w` for all words of
    length `< r₁ + r₂` (in particular, length `< 2r` when both have rank `≤ r`),
    then `f = g` on all words. -/
theorem eq_of_agree_lt_add_rank (K : Type u) {Act : Type v} [Field K]
    (f g : List Act → K)
    [FiniteDimensional K (hankelSpace K f)] [FiniteDimensional K (hankelSpace K g)]
    {r₁ r₂ : ℕ}
    (hf : Module.finrank K (hankelSpace K f) ≤ r₁)
    (hg : Module.finrank K (hankelSpace K g) ≤ r₂)
    (hagree : ∀ w : List Act, w.length < r₁ + r₂ → f w = g w) :
    f = g := by
  have hsub := finiteDimensional_hankelSpace_sub K f g
  haveI : FiniteDimensional K (hankelSpace K (f - g)) := hsub.1
  have hr : Module.finrank K (hankelSpace K (f - g)) ≤ r₁ + r₂ := by omega
  have h0 : f - g = 0 := eq_zero_of_agree_zero_lt_rank K (f - g) hr fun w hw => by
    change f w - g w = 0
    exact sub_eq_zero.mpr (hagree w hw)
  exact sub_eq_zero.mp h0

/-! ## Section 5: Minimal realization reconstruction from finite observation depth `< 2r` -/

/-- Finite-table Hankel block linear map `H₀(c)_i = ∑_j f(u_j ++ v_i) * c_j`. -/
def hankelBlockMap {K : Type u} {Act : Type v} [Field K] {d : ℕ}
    (f : List Act → K) (u v : Fin d → List Act) :
    (Fin d → K) →ₗ[K] (Fin d → K) where
  toFun c i := ∑ j : Fin d, f (u j ++ v i) * c j
  map_add' c₁ c₂ := funext fun i => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a c := funext fun i => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

/-- Shifted finite-table Hankel block linear map `H_a(c)_i = ∑_j f(u_j ++ a :: v_i) * c_j`. -/
def shiftedHankelBlockMap {K : Type u} {Act : Type v} [Field K] {d : ℕ}
    (f : List Act → K) (u v : Fin d → List Act) (a : Act) :
    (Fin d → K) →ₗ[K] (Fin d → K) where
  toFun c i := ∑ j : Fin d, f (u j ++ a :: v i) * c j
  map_add' c₁ c₂ := funext fun i => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a' c := funext fun i => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

/-- Finite-table readout linear map `c ↦ ∑_j f(u_j) * c_j`. -/
def prefixOutMap {K : Type u} {Act : Type v} [Field K] {d : ℕ}
    (f : List Act → K) (u : Fin d → List Act) : (Fin d → K) →ₗ[K] K where
  toFun c := ∑ j : Fin d, f (u j) * c j
  map_add' c₁ c₂ := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a c := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

/-- Extract `d` bounded-length separating suffixes on any `d`-dimensional subspace of `List Act → K`
    on which words of length `< r` are separating. -/
private theorem exists_separating_suffixes_aux {K : Type u} {Act : Type v} [Field K] (r : ℕ) :
    ∀ (n : ℕ) (W : Submodule K (List Act → K)) [FiniteDimensional K W],
      Module.finrank K W = n →
      (∀ g : W, (∀ v : List Act, v.length < r → g.val v = 0) → g = 0) →
      ∃ v : Fin n → List Act,
        (∀ i, (v i).length < r) ∧
        Function.Injective (fun g : W => fun i : Fin n => g.val (v i))
  | 0, W, _, h0, _ =>
      ⟨Fin.elim0, fun i => Fin.elim0 i, fun g₁ g₂ _ =>
        (eq_zero_of_finrank_eq_zero h0 g₁).trans (eq_zero_of_finrank_eq_zero h0 g₂).symm⟩
  | n + 1, W, _, hdim, hsep => by
      have hex_g : ∃ g₀ : W, g₀ ≠ 0 := by
        by_contra hall
        haveI : Subsingleton W := ⟨fun a b => by
          have ha : a = 0 := Classical.byContradiction fun h => hall ⟨a, h⟩
          have hb : b = 0 := Classical.byContradiction fun h => hall ⟨b, h⟩
          exact ha.trans hb.symm⟩
        have h0 := finrank_eq_zero_of_subsingleton (K := K) (V := W)
        omega
      rcases hex_g with ⟨g₀, hg₀⟩
      have hex_v : ∃ v₀ : List Act, v₀.length < r ∧ g₀.val v₀ ≠ 0 := by
        by_contra hno
        exact hg₀ (hsep g₀ fun v hv => Classical.byContradiction fun hne => hno ⟨v, hv, hne⟩)
      rcases hex_v with ⟨v₀, hv₀len, hv₀ne⟩
      let ev : W →ₗ[K] K :=
        { toFun := fun g => g.val v₀, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      let W' : Submodule K (List Act → K) := Submodule.map W.subtype (LinearMap.ker ev)
      have hW'le : W' ≤ W := by rintro _ ⟨g, _, rfl⟩; exact g.property
      haveI : FiniteDimensional K W' :=
        FiniteDimensional.of_injective (Submodule.inclusion hW'le) (Submodule.inclusion_injective hW'le)
      let eKer : LinearMap.ker ev ≃ₗ[K] W' :=
        { toFun := fun ⟨g, hg⟩ => ⟨g.val, g, hg, rfl⟩
          invFun := fun ⟨f, hf⟩ => ⟨⟨f, hW'le hf⟩, by
            rcases hf with ⟨g, hg, hgf⟩
            have : (⟨f, hW'le ⟨g, hg, hgf⟩⟩ : W) = g := Subtype.ext hgf.symm
            rw [this]; exact hg⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hW'dim : Module.finrank K W' = n := by
        have hr := finrank_range_eq_one_of_ne_zero ev hv₀ne
        have hrn := LinearMap.finrank_range_add_finrank_ker ev
        rw [hr, LinearEquiv.finrank_eq eKer, hdim] at hrn
        omega
      have hsep' : ∀ g : W', (∀ v : List Act, v.length < r → g.val v = 0) → g = 0 := by
        intro g hg
        have hW0 : (⟨g.val, hW'le g.property⟩ : W) = 0 := hsep ⟨g.val, hW'le g.property⟩ hg
        exact Subtype.ext (congrArg (fun z : W => z.val) hW0)
      obtain ⟨v', hv'len, hv'inj⟩ := exists_separating_suffixes_aux r n W' hW'dim hsep'
      refine ⟨Fin.cons v₀ v', fun i => Fin.cases hv₀len hv'len i, ?_⟩
      intro g₁ g₂ hEq
      have h0 : (g₁ - g₂).val v₀ = 0 := by
        have hv0 := congrFun hEq 0
        change g₁.val v₀ = g₂.val v₀ at hv0
        exact sub_eq_zero.mpr hv0
      have hmem : (g₁ - g₂).val ∈ W' := ⟨g₁ - g₂, h0, rfl⟩
      have hEq' : (fun i : Fin n => (⟨(g₁ - g₂).val, hmem⟩ : W').val (v' i)) =
          (fun i : Fin n => (0 : W').val (v' i)) := by
        funext i
        have hvi := congrFun hEq i.succ
        change g₁.val (v' i) = g₂.val (v' i) at hvi
        exact sub_eq_zero.mpr hvi
      have hz := congrArg Subtype.val (hv'inj hEq')
      exact sub_eq_zero.mp (Subtype.ext hz)

/-- Minimal Realization Reconstruction Theorem (Ho–Kalman / Fliess–Hankel):
    under a known rank bound `hankelRank f ≤ r`, there exist `d = hankelRank f` prefixes `u`
    and `d` suffixes `v` of length `< r` such that:
    1. All entries of `H₀`, `H_a`, `init`, and `out` query ONLY words of length `< 2r`;
    2. The finite Hankel block `H₀` is bijective (`H₀_equiv : (Fin d → K) ≃ₗ[K] (Fin d → K)`);
    3. The reconstructed `d`-dimensional realization `(init, H_a ∘ H₀⁻¹, out ∘ H₀⁻¹)`
       exactly realizes `f` on ALL words and attains minimum possible dimension `d`. -/
theorem reconstruct_minimal_realization_from_depth (K : Type u) {Act : Type v} [Field K]
    (f : List Act → K) [FiniteDimensional K (hankelSpace K f)]
    {r : ℕ} (hr : Module.finrank K (hankelSpace K f) ≤ r) :
    let d := Module.finrank K (hankelSpace K f)
    ∃ (u v : Fin d → List Act) (H₀_equiv : (Fin d → K) ≃ₗ[K] (Fin d → K)),
      (∀ j, (u j).length < r) ∧
      (∀ i, (v i).length < r) ∧
      (∀ j i a, (u j ++ a :: v i).length < 2 * r) ∧
      (H₀_equiv.toLinearMap = hankelBlockMap f u v) ∧
      (∃ R : LinearRealization K Act f (Fin d → K),
        R.init = (fun i => f (v i)) ∧
        (∀ a : Act, R.step a = (shiftedHankelBlockMap f u v a).comp H₀_equiv.symm.toLinearMap) ∧
        R.out = (prefixOutMap f u).comp H₀_equiv.symm.toLinearMap) := by
  intro d
  have hspan_pref := prefixSpace_stabilizes K f hr
  obtain ⟨b, hb_mem, hb_li, hb_span⟩ :=
    exists_fin_basis_from_spanning (K := K) d (hankelSpace K f) _ rfl hspan_pref
  let u : Fin d → List Act := fun j => Classical.choose (hb_mem j)
  have hu_len : ∀ j, (u j).length < r := fun j => (Classical.choose_spec (hb_mem j)).1
  have hu_eq : ∀ j, (b j).val = hankelRow f (u j) := fun j => (Classical.choose_spec (hb_mem j)).2
  obtain ⟨v, hv_len, hv_inj⟩ :=
    exists_separating_suffixes_aux r d (hankelSpace K f) rfl (suffixKer_stabilizes K f hr)
  let Ψ : (Fin d → K) →ₗ[K] hankelSpace K f :=
    { toFun := fun c => ∑ j : Fin d, c j • b j
      map_add' := fun c₁ c₂ => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  have hΨ_inj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc; funext j
    exact (Fintype.linearIndependent_iff.mp hb_li) c hc j
  have hΨ_surj : Function.Surjective Ψ :=
    surjective_of_injective_same_finrank Ψ hΨ_inj (finrank_fin_fun d)
  let Ψe : (Fin d → K) ≃ₗ[K] hankelSpace K f := LinearEquiv.ofBijective Ψ ⟨hΨ_inj, hΨ_surj⟩
  let Φ : hankelSpace K f →ₗ[K] (Fin d → K) :=
    { toFun := fun g i => g.val (v i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hΦ_surj : Function.Surjective Φ :=
    surjective_of_injective_same_finrank Φ hv_inj (finrank_fin_fun d).symm
  let Φe : hankelSpace K f ≃ₗ[K] (Fin d → K) := LinearEquiv.ofBijective Φ ⟨hv_inj, hΦ_surj⟩
  let H₀_equiv : (Fin d → K) ≃ₗ[K] (Fin d → K) := Ψe.trans Φe
  have hH₀_eq : H₀_equiv.toLinearMap = hankelBlockMap f u v := by
    apply LinearMap.ext; intro c; funext i
    change (∑ j : Fin d, c j • b j).val (v i) = ∑ j : Fin d, f (u j ++ v i) * c j
    rw [AddSubmonoidClass.coe_finset_sum]
    simp only [Finset.sum_apply, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, hu_eq]
    exact Finset.sum_congr rfl fun j _ => mul_comm (c j) (f (u j ++ v i))
  let R_can := (canonicalHankelRealization K f).transport Φe
  have hinit_eq : R_can.init = (fun i => f (v i)) := by
    funext i; change f ([] ++ v i) = f (v i); rfl
  have hstep_eq : ∀ a : Act,
      R_can.step a = (shiftedHankelBlockMap f u v a).comp H₀_equiv.symm.toLinearMap := by
    intro a
    apply LinearMap.ext; intro x
    let c : Fin d → K := H₀_equiv.symm x
    have hx : x = H₀_equiv c := (H₀_equiv.apply_symm_apply x).symm
    have hΦinv : Φe.symm x = Ψe c := by
      rw [hx]; exact Φe.symm_apply_apply (Ψe c)
    change Φe ((canonicalHankelRealization K f).step a (Φe.symm x)) = shiftedHankelBlockMap f u v a c
    rw [hΦinv]
    funext i
    change (shiftLeft K a (∑ j : Fin d, c j • b j).val) (v i) =
      ∑ j : Fin d, f (u j ++ a :: v i) * c j
    rw [AddSubmonoidClass.coe_finset_sum]
    change (∑ j : Fin d, (c j • b j).val) (a :: v i) = ∑ j : Fin d, f (u j ++ a :: v i) * c j
    simp only [Finset.sum_apply, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, hu_eq]
    exact Finset.sum_congr rfl fun j _ => mul_comm (c j) (f (u j ++ a :: v i))
  have hout_eq : R_can.out = (prefixOutMap f u).comp H₀_equiv.symm.toLinearMap := by
    apply LinearMap.ext; intro x
    let c : Fin d → K := H₀_equiv.symm x
    have hx : x = H₀_equiv c := (H₀_equiv.apply_symm_apply x).symm
    have hΦinv : Φe.symm x = Ψe c := by
      rw [hx]; exact Φe.symm_apply_apply (Ψe c)
    change (Φe.symm x).val [] = prefixOutMap f u c
    rw [hΦinv]
    change (∑ j : Fin d, c j • b j).val [] = ∑ j : Fin d, f (u j) * c j
    rw [AddSubmonoidClass.coe_finset_sum]
    simp only [Finset.sum_apply, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, hu_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    change c j * f (u j ++ []) = f (u j) * c j
    rw [List.append_nil, mul_comm]
  refine ⟨u, v, H₀_equiv, hu_len, hv_len, fun j i a => ?_, hH₀_eq, R_can, hinit_eq, hstep_eq, hout_eq⟩
  simp only [List.length_append, List.length_cons]
  have hj := hu_len j
  have hi := hv_len i
  omega

/-! ## Section 6: Countermodels — failure without a rank bound, sharpness, and empty alphabet -/

/- Countermodel: failure of finite-depth identification without a known rank bound.
    For EVERY finite observation depth `N : ℕ` and EVERY field `K`, there exist two
    finite-dimensional linearly realizable series `f₀` (rank `0`) and `fImp N`
    (realized on `Fin (N + 2) → K`) that agree identically on all words of length `≤ N`
    yet differ at length `N + 1`. -/
namespace CountermodelNoRankBound

def fZero (K : Type u) [Field K] : List Unit → K := fun _ => 0

def fImp (K : Type u) [Field K] (N : ℕ) : List Unit → K :=
  fun w => if w.length = N + 1 then 1 else 0

def zeroRealization (K : Type u) [Field K] :
    LinearRealization K Unit (fZero K) (Fin 0 → K) where
  init := Fin.elim0
  step _ := 0
  out := 0
  realizes _ := rfl

def shiftStep (K : Type u) [Field K] (N : ℕ) :
    (Fin (N + 2) → K) →ₗ[K] (Fin (N + 2) → K) where
  toFun x i := if h : i.val = 0 then 0 else x ⟨i.val - 1, by omega⟩
  map_add' x y := funext fun i => by
    dsimp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' c x := funext fun i => by
    dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

private theorem runLinear_shiftStep (K : Type u) [Field K] (N : ℕ) :
    ∀ (w : List Unit) (k : ℕ),
      runLinear (fun _ : Unit => shiftStep K N) w
        (fun i : Fin (N + 2) => if i.val = k then (1 : K) else 0) =
      (fun i : Fin (N + 2) => if i.val = k + w.length then (1 : K) else 0)
  | [], k => by simp [runLinear]
  | () :: rest, k => by
      change runLinear (fun _ : Unit => shiftStep K N) rest
        (shiftStep K N (fun i : Fin (N + 2) => if i.val = k then (1 : K) else 0)) =
        fun i : Fin (N + 2) => if i.val = k + (rest.length + 1) then (1 : K) else 0
      have h1 : shiftStep K N (fun i : Fin (N + 2) => if i.val = k then (1 : K) else 0) =
          fun i : Fin (N + 2) => if i.val = k + 1 then (1 : K) else 0 := by
        funext i
        dsimp only [shiftStep, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases hi : i.val = 0
        · simp [hi]
        · have hiff : i.val - 1 = k ↔ i.val = k + 1 := by omega
          simp [hi, hiff]
      rw [h1, runLinear_shiftStep K N rest (k + 1)]
      funext i
      have heq : k + 1 + rest.length = k + (rest.length + 1) := by omega
      rw [heq]

/-- Explicit finite-dimensional linear realization of `fImp K N` on `Fin (N + 2) → K`. -/
def impRealization (K : Type u) [Field K] (N : ℕ) :
    LinearRealization K Unit (fImp K N) (Fin (N + 2) → K) where
  init := fun i => if i.val = 0 then 1 else 0
  step _ := shiftStep K N
  out := { toFun := fun x => x (Fin.last (N + 1)), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  realizes := fun w => by
    change (runLinear (fun _ : Unit => shiftStep K N) w
      (fun i : Fin (N + 2) => if i.val = 0 then (1 : K) else 0)) (Fin.last (N + 1)) = fImp K N w
    rw [runLinear_shiftStep K N w 0]
    simp only [Nat.zero_add, Fin.val_last, fImp]
    by_cases h : w.length = N + 1
    · rw [if_pos h.symm, if_pos h]
    · rw [if_neg (fun h' => h h'.symm), if_neg h]

/-- Without a rank bound, no finite observation depth `N` identifies a finite-dimensional
    linearly realizable series. -/
theorem failure_without_rank_bound (K : Type u) [Field K] (N : ℕ) :
    ∃ (f g : List Unit → K),
      FiniteDimensional K (hankelSpace K f) ∧
      FiniteDimensional K (hankelSpace K g) ∧
      (∀ w : List Unit, w.length ≤ N → f w = g w) ∧
      f ≠ g := by
  refine ⟨fZero K, fImp K N,
    (finiteDimensional_hankelSpace_of_realization (zeroRealization K)).1,
    (finiteDimensional_hankelSpace_of_realization (impRealization K N)).1, ?_, ?_⟩
  · intro w hw
    unfold fZero fImp
    have hne : w.length ≠ N + 1 := by omega
    simp [hne]
  · intro heq
    have h := congrFun heq (List.replicate (N + 1) ())
    unfold fZero fImp at h
    simp only [List.length_replicate, ↓reduceIte] at h
    exact zero_ne_one h

/-- Sharpness of two-series depth `< 2r` at `r = 1`: two rank-1 series agree at length `0`
    (`≤ 2*1 - 2`) yet differ at length `1`. -/
theorem depth_sharp_at_rank_one (K : Type u) [Field K] :
    let f1 : List Unit → K := fun _ => 1
    let f2 : List Unit → K := fun w => if w = [] then 1 else 0
    (∃ R1 : LinearRealization K Unit f1 (Fin 1 → K), True) ∧
    (∃ R2 : LinearRealization K Unit f2 (Fin 1 → K), True) ∧
    (∀ w : List Unit, w.length < 1 → f1 w = f2 w) ∧
    f1 ≠ f2 := by
  dsimp only
  let R1 : LinearRealization K Unit (fun _ => (1 : K)) (Fin 1 → K) :=
    { init := fun _ => 1
      step := fun _ => LinearMap.id
      out := { toFun := fun x => x 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      realizes := fun w => by
        have h : ∀ u : List Unit, runLinear (fun _ : Unit => (LinearMap.id : (Fin 1 → K) →ₗ[K] (Fin 1 → K))) u
            (fun _ => 1) = (fun _ => 1) := by
          intro u; induction u with | nil => rfl | cons _ _ ih => exact ih
        change (runLinear _ w (fun _ => 1)) 0 = 1
        rw [h w] }
  let R2 : LinearRealization K Unit (fun w => if w = [] then (1 : K) else 0) (Fin 1 → K) :=
    { init := fun _ => 1
      step := fun _ => 0
      out := { toFun := fun x => x 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      realizes := fun w => by
        cases w with
        | nil => rfl
        | cons _ rest =>
          have h0 : ∀ u : List Unit, runLinear (fun _ : Unit => (0 : (Fin 1 → K) →ₗ[K] (Fin 1 → K))) u 0 = 0 := by
            intro u; induction u with | nil => rfl | cons _ _ ih => exact ih
          change (runLinear (fun _ : Unit => (0 : (Fin 1 → K) →ₗ[K] (Fin 1 → K))) rest 0) 0 = _
          rw [h0 rest]
          simp }
  refine ⟨⟨R1, trivial⟩, ⟨R2, trivial⟩, ?_, ?_⟩
  · intro w hw
    have hw0 : w = [] := List.eq_nil_of_length_eq_zero (Nat.lt_one_iff.mp hw)
    subst hw0; rfl
  · intro h
    have h1 := congrFun h [()]
    simp at h1

end CountermodelNoRankBound

/-- Degenerate case (empty alphabet `IsEmpty Act`): every series `f : List Act → K`
    is realizable in dimension `1`, so `hankelRank K f ≤ 1`. -/
theorem empty_alphabet_rank_le_one (K : Type u) {Act : Type v} [Field K] [IsEmpty Act]
    (f : List Act → K) :
    FiniteDimensional K (hankelSpace K f) ∧ Module.finrank K (hankelSpace K f) ≤ 1 := by
  let R : LinearRealization K Act f (Fin 1 → K) :=
    { init := fun _ => f []
      step := fun a => isEmptyElim a
      out := { toFun := fun x => x 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      realizes := fun w => by
        cases w with
        | nil => rfl
        | cons a _ => exact isEmptyElim a }
  have h := finiteDimensional_hankelSpace_of_realization R
  rw [finrank_fin_fun] at h
  exact h

end PredictiveRepresentationDiscovery

#print axioms PredictiveRepresentationDiscovery.canonicalHankelRealization
#print axioms PredictiveRepresentationDiscovery.finiteDimensional_hankelSpace_of_realization
#print axioms PredictiveRepresentationDiscovery.finite_hankel_rank_iff_realizable
#print axioms PredictiveRepresentationDiscovery.minimal_realization_dimension
#print axioms PredictiveRepresentationDiscovery.prefixSpace_eq_top_of_step_eq
#print axioms PredictiveRepresentationDiscovery.prefixSpace_stabilizes
#print axioms PredictiveRepresentationDiscovery.suffixKer_eq_bot_of_step_eq
#print axioms PredictiveRepresentationDiscovery.suffixKer_stabilizes
#print axioms PredictiveRepresentationDiscovery.eq_zero_of_agree_zero_lt_rank
#print axioms PredictiveRepresentationDiscovery.finiteDimensional_hankelSpace_sub
#print axioms PredictiveRepresentationDiscovery.eq_of_agree_lt_add_rank
#print axioms PredictiveRepresentationDiscovery.reconstruct_minimal_realization_from_depth
#print axioms PredictiveRepresentationDiscovery.CountermodelNoRankBound.failure_without_rank_bound
#print axioms PredictiveRepresentationDiscovery.CountermodelNoRankBound.depth_sharp_at_rank_one
#print axioms PredictiveRepresentationDiscovery.empty_alphabet_rank_le_one