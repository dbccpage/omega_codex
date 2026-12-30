import Mathlib

/-!
# 013 — Compact separation and minimum evaluation

Compact separating evaluation sets for finite-dimensional linear function spaces
and arbitrary finite function families:
1. Existence and exact sharpness (`card = d`) of injective evaluation sets for
   `d`-dimensional subspaces `W ≤ (X → K)`.
2. Existence and sharpness (`card ≤ d + 1`) of evaluation sets separating `t ∉ W`
   from `W` (`t|_E ∉ W|_E`).
3. Existence and sharpness (`card ≤ d`) of evaluation sets separating `t ∈ W \ S`
   from every `s ∈ S ⊆ W`.
4. Exact disagreement-set hitting characterization for arbitrary function families
   and compact-syntax families requiring arbitrarily many (and exponentially many)
   evaluation points.
5. Constructive counterexample-guided (CEGIS) minimum hitting-set algorithm
   retaining complete disagreement sets, with proved soundness, termination, and
   global optimality, contrasted with explicit 3-point and unbounded `k`-to-`1`
   countermodels showing that single-point CEGIS irreversibly destroys global
   optimality.
-/

namespace CompactSeparation

universe u v

/-! ## Section 1: Linear restriction maps and dimension helpers -/

/-- Linear restriction of functions `X → K` to a finite evaluation set `E : Finset X`. -/
def evalRestrict {X : Type u} {K : Type v} [Field K] (E : Finset X) :
    (X → K) →ₗ[K] (E → K) where
  toFun f x := f x.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Restriction of a subspace `W ≤ (X → K)` to a finite evaluation set `E`. -/
def restrictW {X : Type u} {K : Type v} [Field K]
    (W : Submodule K (X → K)) (E : Finset X) : W →ₗ[K] (E → K) :=
  (evalRestrict E).comp W.subtype

/-- Point evaluation functional on `X → K` at `x : X`. -/
def evalAt {X : Type u} {K : Type v} [Field K] (x : X) : (X → K) →ₗ[K] K where
  toFun f := f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Point evaluation functional restricted to a subspace `W ≤ (X → K)`. -/
def evalAtW {X : Type u} {K : Type v} [Field K]
    (W : Submodule K (X → K)) (x : X) : W →ₗ[K] K :=
  (evalAt x).comp W.subtype

private theorem finrank_eq_zero_of_subsingleton {K : Type v} {V : Type u}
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

private theorem eq_zero_of_finrank_eq_zero {K : Type v} {V : Type u}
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

private theorem finrank_range_eq_one_of_ne_zero {K : Type v} {V : Type u}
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

/-- Dimension of the function space `E → K` on a finite evaluation set `E : Finset X`. -/
theorem finrank_fun_finset {X : Type u} {K : Type v} [Field K] (E : Finset X) :
    Module.finrank K (E → K) = E.card := by
  classical
  induction E using Finset.induction_on with
  | empty =>
    haveI : Subsingleton ((∅ : Finset X) → K) :=
      ⟨fun f g => funext fun ⟨x, hx⟩ => by simp at hx⟩
    rw [finrank_eq_zero_of_subsingleton, Finset.card_empty]
  | insert a s ha ih =>
    let ev : (↑(insert a s) → K) →ₗ[K] K :=
      { toFun := fun f => f ⟨a, Finset.mem_insert_self a s⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hv₀ : ev (fun x => if x.val = a then (1 : K) else 0) ≠ 0 := by
      change (if a = a then (1 : K) else 0) ≠ 0
      simp
    have hrange : Module.finrank K (LinearMap.range ev) = 1 :=
      finrank_range_eq_one_of_ne_zero ev hv₀
    let eKer : (↑s → K) ≃ₗ[K] LinearMap.ker ev :=
      { toFun := fun g =>
          ⟨fun x => if h : x.val ∈ s then g ⟨x.val, h⟩ else 0, by
            change (if h : a ∈ s then g ⟨a, h⟩ else 0) = 0
            exact dif_neg ha⟩
        invFun := fun f x => f.val ⟨x.val, Finset.mem_insert_of_mem x.property⟩
        left_inv := fun g => funext fun ⟨x, hx⟩ => dif_pos hx
        right_inv := fun f => Subtype.ext (funext fun ⟨x, hx⟩ => by
          change (if h : x ∈ s then f.val ⟨x, Finset.mem_insert_of_mem h⟩ else 0) = f.val ⟨x, hx⟩
          rcases Finset.mem_insert.mp hx with rfl | hxs
          · rw [dif_neg ha]
            exact (LinearMap.mem_ker.mp f.property).symm
          · rw [dif_pos hxs])
        map_add' := fun g₁ g₂ => Subtype.ext (funext fun x => by
          change (if h : x.val ∈ s then g₁ ⟨x.val, h⟩ + g₂ ⟨x.val, h⟩ else 0) =
            (if h : x.val ∈ s then g₁ ⟨x.val, h⟩ else 0) +
            (if h : x.val ∈ s then g₂ ⟨x.val, h⟩ else 0)
          split_ifs <;> simp)
        map_smul' := fun c g => Subtype.ext (funext fun x => by
          change (if h : x.val ∈ s then c * g ⟨x.val, h⟩ else 0) =
            c * (if h : x.val ∈ s then g ⟨x.val, h⟩ else 0)
          split_ifs <;> simp) }
    have hker : Module.finrank K (LinearMap.ker ev) = s.card := by
      rw [← LinearEquiv.finrank_eq eKer, ih]
    have hrn := LinearMap.finrank_range_add_finrank_ker ev
    rw [hrange, hker] at hrn
    simp only [ha, not_false_eq_true, Finset.card_insert_of_notMem] at *
    omega

/-- Dimension of `Fin n → K` is `n` (derived cleanly from `finrank_fun_finset`). -/
theorem finrank_fin_fun_eq {K : Type v} [Field K] (n : ℕ) :
    Module.finrank K (Fin n → K) = n := by
  let e : (↥(Finset.univ : Finset (Fin n)) → K) ≃ₗ[K] (Fin n → K) :=
    { toFun := fun f i => f ⟨i, Finset.mem_univ i⟩
      invFun := fun g x => g x.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [← LinearEquiv.finrank_eq e, finrank_fun_finset, Finset.card_univ, Fintype.card_fin]

/-! ## Section 2: Compact separating evaluation sets for subspaces (Requirements 1, 2, 3) -/

/-- Lower bound: any evaluation set `E` on which restriction is injective on `W`
    must have cardinality at least `dim W`. -/
theorem finrank_le_card_of_injective_restrict {X : Type u} {K : Type v} [Field K]
    (W : Submodule K (X → K)) [FiniteDimensional K W] (E : Finset X)
    (hinj : Function.Injective (restrictW W E)) :
    Module.finrank K W ≤ E.card := by
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rwa [finrank_fun_finset] at hle

private theorem exists_injective_evalSet_aux {X : Type u} {K : Type v} [Field K] :
    ∀ (n : ℕ) (W : Submodule K (X → K)) [FiniteDimensional K W],
      Module.finrank K W ≤ n →
      ∃ E : Finset X, E.card ≤ n ∧ Function.Injective (restrictW W E)
  | 0, W, _, h0 => by
    refine ⟨∅, Nat.zero_le 0, fun w₁ w₂ _ => ?_⟩
    have hdim0 : Module.finrank K W = 0 := Nat.le_zero.mp h0
    rw [eq_zero_of_finrank_eq_zero hdim0 w₁, eq_zero_of_finrank_eq_zero hdim0 w₂]
  | n + 1, W, _, hd => by
    classical
    by_cases htriv : ∀ w : W, w = 0
    · refine ⟨∅, Nat.zero_le _, fun w₁ w₂ _ => ?_⟩
      rw [htriv w₁, htriv w₂]
    · obtain ⟨w₀, hw₀⟩ := Classical.not_forall.mp htriv
      have hfun_ne : w₀.val ≠ 0 := fun h => hw₀ (Subtype.ext h)
      obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hfun_ne
      let ev : W →ₗ[K] K := evalAtW W x₀
      have hev_ne : ev w₀ ≠ 0 := hx₀
      let W' : Submodule K (X → K) := W ⊓ LinearMap.ker (evalAt x₀)
      have hW'le : W' ≤ W := inf_le_left
      haveI : FiniteDimensional K W' :=
        FiniteDimensional.of_injective (Submodule.inclusion hW'le)
          (Submodule.inclusion_injective hW'le)
      let eKer : W' ≃ₗ[K] LinearMap.ker ev :=
        { toFun := fun ⟨f, hfW, hf0⟩ => ⟨⟨f, hfW⟩, hf0⟩
          invFun := fun ⟨⟨f, hfW⟩, hf0⟩ => ⟨f, hfW, hf0⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hrn := LinearMap.finrank_range_add_finrank_ker ev
      have hrange := finrank_range_eq_one_of_ne_zero ev hev_ne
      have hker : Module.finrank K (LinearMap.ker ev) = Module.finrank K W' :=
        (LinearEquiv.finrank_eq eKer).symm
      have hW'dim : Module.finrank K W' ≤ n := by
        rw [hrange, hker] at hrn
        omega
      obtain ⟨E', hE'card, hE'inj⟩ := exists_injective_evalSet_aux n W' hW'dim
      refine ⟨insert x₀ E', Nat.le_trans (Finset.card_insert_le x₀ E') (Nat.add_le_add_right hE'card 1), ?_⟩
      intro w₁ w₂ hEq
      have hdiff0 : (w₁ - w₂).val x₀ = 0 := by
        have h0 := congrFun hEq ⟨x₀, Finset.mem_insert_self x₀ E'⟩
        change w₁.val x₀ = w₂.val x₀ at h0
        change w₁.val x₀ - w₂.val x₀ = 0
        exact sub_eq_zero.mpr h0
      have hdiff_mem : (w₁ - w₂).val ∈ W' := ⟨(w₁ - w₂).property, hdiff0⟩
      have hdiff_E' : restrictW W' E' ⟨(w₁ - w₂).val, hdiff_mem⟩ = restrictW W' E' 0 := by
        funext ⟨x, hx⟩
        have hxEq := congrFun hEq ⟨x, Finset.mem_insert_of_mem hx⟩
        change w₁.val x = w₂.val x at hxEq
        change w₁.val x - w₂.val x = 0
        exact sub_eq_zero.mpr hxEq
      have hdiff_zero := congrArg Subtype.val (hE'inj hdiff_E')
      change (w₁ - w₂).val = 0 at hdiff_zero
      exact sub_eq_zero.mp (Subtype.ext hdiff_zero)

/-- Requirement 1: Every `d`-dimensional subspace `W ≤ (X → K)` admits a finite
    evaluation set `E` of cardinality at most `d` (hence exact cardinality `d`)
    on which restriction is injective. -/
theorem exists_injective_evalSet {X : Type u} {K : Type v} [Field K]
    (W : Submodule K (X → K)) [FiniteDimensional K W] :
    ∃ E : Finset X,
      E.card ≤ Module.finrank K W ∧
      E.card = Module.finrank K W ∧
      Function.Injective (restrictW W E) := by
  obtain ⟨E, hle, hinj⟩ :=
    exists_injective_evalSet_aux (Module.finrank K W) W le_rfl
  have hge := finrank_le_card_of_injective_restrict W E hinj
  exact ⟨E, hle, Nat.le_antisymm hle hge, hinj⟩

/-- Requirement 2: If `t ∉ W` with `dim W = d`, there exists an evaluation set `E`
    of cardinality at most `d + 1` (in fact exact cardinality `d + 1`) such that
    `t|_E ∉ W|_E`. -/
theorem exists_evalSet_separating_outside_subspace {X : Type u} {K : Type v} [Field K]
    (W : Submodule K (X → K)) [FiniteDimensional K W]
    {t : X → K} (ht : t ∉ W) :
    ∃ E : Finset X,
      E.card ≤ Module.finrank K W + 1 ∧
      evalRestrict E t ∉ Submodule.map (evalRestrict E) W := by
  let W' : Submodule K (X → K) := W ⊔ Submodule.span K {t}
  let φ : (W × K) →ₗ[K] W' :=
    { toFun := fun p =>
        ⟨p.1.val + p.2 • t,
          Submodule.add_mem _ (Submodule.mem_sup_left p.1.property)
            (Submodule.mem_sup_right (Submodule.smul_mem _ p.2 (Submodule.subset_span rfl)))⟩
      map_add' := fun p q => Subtype.ext (by
        change (p.1.val + q.1.val) + (p.2 + q.2) • t = (p.1.val + p.2 • t) + (q.1.val + q.2 • t)
        rw [add_smul]
        abel)
      map_smul' := fun c p => Subtype.ext (by
        change c • p.1.val + (c * p.2) • t = c • (p.1.val + p.2 • t)
        rw [smul_add, mul_smul]) }
  have hφ_inj : Function.Injective φ := by
    intro p q hpq
    have hval : p.1.val + p.2 • t = q.1.val + q.2 • t := congrArg Subtype.val hpq
    have hsub : (p.2 - q.2) • t = q.1.val - p.1.val := by
      rw [sub_smul]
      have h1 : p.2 • t = q.1.val + q.2 • t - p.1.val := eq_sub_of_add_eq' hval
      rw [h1]; abel
    have hc : p.2 - q.2 = 0 := by
      by_contra hne
      have htW : t ∈ W := by
        have h1 : (p.2 - q.2)⁻¹ • ((p.2 - q.2) • t) = (p.2 - q.2)⁻¹ • (q.1.val - p.1.val) :=
          congrArg ((p.2 - q.2)⁻¹ • ·) hsub
        rw [inv_smul_smul₀ hne] at h1
        rw [h1]
        exact W.smul_mem _ (W.sub_mem q.1.property p.1.property)
      exact ht htW
    have h2 : p.2 = q.2 := sub_eq_zero.mp hc
    rw [hc, zero_smul] at hsub
    have h1 : p.1 = q.1 := Subtype.ext (sub_eq_zero.mp hsub.symm).symm
    exact Prod.ext h1 h2
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨u, hu⟩
    rcases Submodule.mem_sup.mp hu with ⟨w, hw, s, hs, rfl⟩
    rcases Submodule.mem_span_singleton.mp hs with ⟨c, rfl⟩
    exact ⟨(⟨w, hw⟩, c), rfl⟩
  let e : (W × K) ≃ₗ[K] W' := LinearEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
  haveI : FiniteDimensional K W' := FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective
  have hdimProd : Module.finrank K (W × K) = Module.finrank K W + 1 := by
    let p1 : (W × K) →ₗ[K] W := LinearMap.fst K W K
    have hrange : Module.finrank K (LinearMap.range p1) = Module.finrank K W :=
      LinearEquiv.finrank_eq
        { toFun := Subtype.val
          invFun := fun w => ⟨w, (w, 0), rfl⟩
          left_inv := fun ⟨_, _⟩ => Subtype.ext rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
    have hker : Module.finrank K (LinearMap.ker p1) = 1 := by
      let ek : K ≃ₗ[K] LinearMap.ker p1 :=
        { toFun := fun c => ⟨(0, c), rfl⟩
          invFun := fun p => p.val.2
          left_inv := fun _ => rfl
          right_inv := fun ⟨⟨w, c⟩, hw⟩ => Subtype.ext (Prod.ext hw.symm rfl)
          map_add' := fun _ _ => Subtype.ext (Prod.ext (add_zero 0).symm rfl)
          map_smul' := fun _ _ => Subtype.ext (Prod.ext (smul_zero _).symm rfl) }
      rw [← LinearEquiv.finrank_eq ek, Module.finrank_self]
    have hrn := LinearMap.finrank_range_add_finrank_ker p1
    rw [hrange, hker] at hrn
    exact hrn.symm
  have hdimW' : Module.finrank K W' = Module.finrank K W + 1 := by
    rw [← LinearEquiv.finrank_eq e, hdimProd]
  obtain ⟨E, hEcard, _, hEinj⟩ := exists_injective_evalSet W'
  rw [hdimW'] at hEcard
  refine ⟨E, hEcard, ?_⟩
  rintro ⟨w, hwW, hEq⟩
  have hwW' : w ∈ W' := Submodule.mem_sup_left hwW
  have htW' : t ∈ W' := Submodule.mem_sup_right (Submodule.subset_span rfl)
  have hsame : restrictW W' E ⟨w, hwW'⟩ = restrictW W' E ⟨t, htW'⟩ := hEq
  have hwt : w = t := congrArg Subtype.val (hEinj hsame)
  exact ht (hwt ▸ hwW)

/-- Requirement 3: If `S ⊆ W` and `t ∈ W \ S`, there exists `E : Finset X` of
    cardinality at most `dim W` separating `t` from every `s ∈ S` (both in
    restriction inequality and pointwise disagreement forms). -/
theorem exists_evalSet_separating_in_subspace {X : Type u} {K : Type v} [Field K]
    (W : Submodule K (X → K)) [FiniteDimensional K W]
    {S : Set (X → K)} {t : X → K}
    (hSW : S ⊆ (W : Set (X → K))) (htW : t ∈ W) (htnotS : t ∉ S) :
    ∃ E : Finset X,
      E.card ≤ Module.finrank K W ∧
      (∀ s ∈ S, evalRestrict E s ≠ evalRestrict E t) ∧
      (∀ s ∈ S, ∃ x ∈ E, s x ≠ t x) := by
  obtain ⟨E, hEcard, _, hEinj⟩ := exists_injective_evalSet W
  refine ⟨E, hEcard, ?_, ?_⟩
  · intro s hs hEq
    have hst : s = t := congrArg Subtype.val (hEinj (a₁ := ⟨s, hSW hs⟩) (a₂ := ⟨t, htW⟩) hEq)
    exact htnotS (hst ▸ hs)
  · intro s hs
    exact Classical.byContradiction fun hno => by
      have hEq : evalRestrict E s = evalRestrict E t :=
        funext fun ⟨x, hx⟩ => Classical.byContradiction fun hne => hno ⟨x, hx, hne⟩
      have hst : s = t := congrArg Subtype.val (hEinj (a₁ := ⟨s, hSW hs⟩) (a₂ := ⟨t, htW⟩) hEq)
      exact htnotS (hst ▸ hs)

/-! ## Section 3: Sharp examples for the `d` and `d + 1` bounds (Requirement 4) -/

/- General sharpness of the `d` bound (for every `d : ℕ` and every field `K`):
    on `W = ⊤ ≤ (Fin d → K)` with `t = 0` and `S = {Pi.single i 1 | i : Fin d}`,
    `dim W = d`, `t ∈ W \ S`, and every evaluation set separating `t` from `S`
    (or injective on `W`) has cardinality at least `d`. -/
namespace SharpBoundD

def W (K : Type v) [Field K] (d : ℕ) : Submodule K (Fin d → K) := ⊤

theorem finrank_W (K : Type v) [Field K] (d : ℕ) :
    Module.finrank K (W K d) = d := by
  let e : (W K d) ≃ₗ[K] (Fin d → K) :=
    { toFun := Subtype.val
      invFun := fun f => ⟨f, trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [LinearEquiv.finrank_eq e, finrank_fin_fun_eq]

def S (K : Type v) [Field K] (d : ℕ) : Set (Fin d → K) :=
  Set.range (fun i : Fin d => Pi.single i (1 : K))

theorem zero_not_mem_S (K : Type v) [Field K] (d : ℕ) :
    (0 : Fin d → K) ∉ S K d := by
  rintro ⟨i, hi⟩
  have h1 := congrFun hi i
  simp at h1

theorem sharp_d_lower_bound (K : Type v) [Field K] (d : ℕ) (E : Finset (Fin d))
    (hsep : ∀ s ∈ S K d, ∃ x ∈ E, s x ≠ (0 : Fin d → K) x) :
    d ≤ E.card := by
  have huniv : (Finset.univ : Finset (Fin d)) ⊆ E := by
    intro i _
    obtain ⟨x, hxE, hne⟩ := hsep (Pi.single i (1 : K)) ⟨i, rfl⟩
    have hxi : x = i := by
      by_contra h
      exact hne (Pi.single_eq_of_ne h _)
    exact hxi ▸ hxE
  have hle := Finset.card_le_card huniv
  rwa [Finset.card_univ, Fintype.card_fin] at hle

theorem sharp_d_attained (K : Type v) [Field K] (d : ℕ) :
    (Finset.univ : Finset (Fin d)).card = d ∧
      Function.Injective (restrictW (W K d) Finset.univ) := by
  refine ⟨by rw [Finset.card_univ, Fintype.card_fin], ?_⟩
  intro w₁ w₂ hEq
  exact Subtype.ext (funext fun i => congrFun hEq ⟨i, Finset.mem_univ i⟩)

end SharpBoundD

/- General sharpness of the `d + 1` bound (for every `d : ℕ` and every field `K`):
    on the zero-sum hyperplane `W = ker(∑) ≤ (Fin (d + 1) → K)` (dimension `d`) with
    `t = Pi.single 0 1 ∉ W`, every evaluation set `E` with `E.card ≤ d` satisfies
    `t|_E ∈ W|_E`; thus separating `t` from `W` requires `E.card = d + 1`. -/
namespace SharpBoundDPlusOne

def sumMap (K : Type v) [Field K] (d : ℕ) : (Fin (d + 1) → K) →ₗ[K] K where
  toFun f := ∑ i : Fin (d + 1), f i
  map_add' f g := Finset.sum_add_distrib
  map_smul' c f := by
    change (∑ i : Fin (d + 1), c * f i) = c * ∑ i : Fin (d + 1), f i
    rw [Finset.mul_sum]

def W (K : Type v) [Field K] (d : ℕ) : Submodule K (Fin (d + 1) → K) :=
  LinearMap.ker (sumMap K d)

def target (K : Type v) [Field K] (d : ℕ) : Fin (d + 1) → K :=
  Pi.single (0 : Fin (d + 1)) (1 : K)

theorem sumMap_target (K : Type v) [Field K] (d : ℕ) :
    sumMap K d (target K d) = 1 := by
  change (∑ i : Fin (d + 1), Pi.single (0 : Fin (d + 1)) (1 : K) i) = 1
  rw [Finset.sum_eq_single (0 : Fin (d + 1))]
  · exact Pi.single_eq_same _ _
  · intro i _ hi
    exact Pi.single_eq_of_ne hi _
  · intro h
    exact False.elim (h (Finset.mem_univ _))

theorem target_not_mem_W (K : Type v) [Field K] (d : ℕ) :
    target K d ∉ W K d := by
  intro hmem
  have h0 : sumMap K d (target K d) = 0 := hmem
  rw [sumMap_target] at h0
  exact one_ne_zero h0

theorem finrank_W (K : Type v) [Field K] (d : ℕ) :
    Module.finrank K (W K d) = d := by
  have hne : sumMap K d (target K d) ≠ 0 := by
    rw [sumMap_target]
    exact one_ne_zero
  have hrange := finrank_range_eq_one_of_ne_zero (sumMap K d) hne
  have hrn := LinearMap.finrank_range_add_finrank_ker (sumMap K d)
  rw [hrange, finrank_fin_fun_eq] at hrn
  change Module.finrank K (LinearMap.ker (sumMap K d)) = d
  omega

/-- Any evaluation set `E` of cardinality `≤ d` fails to separate `target` from `W`. -/
theorem evalRestrict_target_mem_of_card_le (K : Type v) [Field K] (d : ℕ)
    (E : Finset (Fin (d + 1))) (hcard : E.card ≤ d) :
    evalRestrict E (target K d) ∈ Submodule.map (evalRestrict E) (W K d) := by
  have hne : E ≠ Finset.univ := fun h => by
    rw [h, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  have hex : ∃ j₀ : Fin (d + 1), j₀ ∉ E := by
    by_contra hall
    apply hne
    ext i
    refine ⟨fun _ => Finset.mem_univ i, fun _ => ?_⟩
    exact Classical.byContradiction fun hi => hall ⟨i, hi⟩
  rcases hex with ⟨j₀, hj₀⟩
  let S_E : K := ∑ k ∈ E, target K d k
  let w : Fin (d + 1) → K :=
    fun i => if i = j₀ then -S_E else if i ∈ E then target K d i else 0
  refine ⟨w, ?_, ?_⟩
  · change (∑ i : Fin (d + 1), w i) = 0
    have hsplit : ∀ i : Fin (d + 1),
        w i = (if i = j₀ then -S_E else 0) + (if i ∈ E then target K d i else 0) := by
      intro i
      dsimp only [w]
      by_cases hij : i = j₀
      · subst hij
        simp [hj₀]
      · by_cases hiE : i ∈ E <;> simp [hij, hiE]
    have hsum : (∑ i : Fin (d + 1), w i) =
        (∑ i : Fin (d + 1), if i = j₀ then -S_E else 0) +
        (∑ i : Fin (d + 1), if i ∈ E then target K d i else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => hsplit i
    rw [hsum]
    have h1 : (∑ i : Fin (d + 1), if i = j₀ then -S_E else 0) = -S_E := by
      rw [Finset.sum_eq_single j₀]
      · simp
      · intro i _ hi; simp [hi]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have h2 : (∑ i : Fin (d + 1), if i ∈ E then target K d i else 0) = S_E := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [h1, h2, neg_add_cancel]
  · funext ⟨i, hi⟩
    change (if i = j₀ then -S_E else if i ∈ E then target K d i else 0) = target K d i
    have hij : i ≠ j₀ := fun h => hj₀ (h ▸ hi)
    rw [if_neg hij, if_pos hi]

theorem sharp_d_plus_one_lower_bound (K : Type v) [Field K] (d : ℕ)
    (E : Finset (Fin (d + 1)))
    (hsep : evalRestrict E (target K d) ∉ Submodule.map (evalRestrict E) (W K d)) :
    d + 1 ≤ E.card := by
  by_contra hlt
  have hle : E.card ≤ d := by omega
  exact hsep (evalRestrict_target_mem_of_card_le K d E hle)

end SharpBoundDPlusOne

/-! ## Section 4: Disagreement sets, hitting-set characterization, and compact-syntax lower bounds -/

/-- Disagreement set `D_s = {x | s(x) ≠ t(x)}` for arbitrary target `t` and candidate `s`. -/
def disagreementSet {X : Type u} {Y : Type v} (t s : X → Y) : Set X :=
  {x : X | s x ≠ t x}

/-- Pointwise separation of `t` from a function family `S` by an evaluation set `E`. -/
def Separates {X : Type u} {Y : Type v} (E : Set X) (t : X → Y) (S : Set (X → Y)) : Prop :=
  ∀ s ∈ S, ∃ x ∈ E, s x ≠ t x

/-- Hitting-set relation: `E` intersects `D`. -/
def Hits {X : Type u} (E D : Set X) : Prop :=
  (E ∩ D).Nonempty

/-- Exact hitting-set equivalence (constructive, arbitrary `X, Y, S, E`). -/
theorem separates_iff_hits_all_disagreementSets {X : Type u} {Y : Type v}
    (E : Set X) (t : X → Y) (S : Set (X → Y)) :
    Separates E t S ↔ ∀ s ∈ S, Hits E (disagreementSet t s) :=
  Iff.rfl

/-- Connection with restriction non-equality: constructive soundness and classical completeness. -/
theorem restrict_ne_of_separates {X : Type u} {Y : Type v}
    {E : Set X} {t : X → Y} {S : Set (X → Y)} (h : Separates E t S) :
    ∀ s ∈ S, (fun x : E => s x.val) ≠ (fun x : E => t x.val) := by
  intro s hs hEq
  rcases h s hs with ⟨x, hxE, hne⟩
  exact hne (congrFun hEq ⟨x, hxE⟩)

theorem separates_iff_restrict_ne {X : Type u} {Y : Type v}
    (E : Set X) (t : X → Y) (S : Set (X → Y)) :
    Separates E t S ↔ ∀ s ∈ S, (fun x : E => s x.val) ≠ (fun x : E => t x.val) := by
  refine ⟨restrict_ne_of_separates, fun h s hs => ?_⟩
  exact Classical.byContradiction fun hno =>
    h s hs (funext fun ⟨x, hxE⟩ => Classical.byContradiction fun hne => hno ⟨x, hxE, hne⟩)

/-- Feasibility obstruction: if `t ∈ S`, no evaluation set separates `t` from `S` (constructive). -/
theorem not_separates_of_mem {X : Type u} {Y : Type v}
    (E : Set X) {t : X → Y} {S : Set (X → Y)} (ht : t ∈ S) :
    ¬ Separates E t S := by
  intro h
  rcases h t ht with ⟨_, _, hne⟩
  exact hne rfl

/-- Compact-syntax family (linear lower bound `n`): `n` single-comparison formulas `x == i`
    require all `n` evaluation points to separate from `const false`. -/
def pointEqFamily (n : ℕ) : Set (Fin n → Bool) :=
  Set.range (fun i : Fin n => fun x : Fin n => decide (x = i))

theorem pointEqFamily_requires_all_points (n : ℕ) (E : Finset (Fin n))
    (hsep : Separates (E : Set (Fin n)) (fun _ => false) (pointEqFamily n)) :
    n ≤ E.card := by
  have huniv : (Finset.univ : Finset (Fin n)) ⊆ E := by
    intro i _
    rcases hsep (fun x => decide (x = i)) ⟨i, rfl⟩ with ⟨x, hxE, hne⟩
    have htrue : decide (x = i) = true := by
      cases h : decide (x = i)
      · exact False.elim (hne h)
      · rfl
    exact (of_decide_eq_true htrue) ▸ hxE
  have hle := Finset.card_le_card huniv
  rwa [Finset.card_univ, Fintype.card_fin] at hle

/-- Compact-syntax family on the `n`-cube (exponential lower bound `2^n`):
    `n`-bit equality checks `x == a` over `Fin n → Bool` require `2^n` evaluation points. -/
def cubeEqFamily (n : ℕ) : Set ((Fin n → Bool) → Bool) :=
  Set.range (fun a : Fin n → Bool => fun x : Fin n → Bool => decide (x = a))

theorem cubeEqFamily_requires_exp_points (n : ℕ) (E : Finset (Fin n → Bool))
    (hsep : Separates (E : Set (Fin n → Bool)) (fun _ => false) (cubeEqFamily n)) :
    2 ^ n ≤ E.card := by
  have huniv : (Finset.univ : Finset (Fin n → Bool)) ⊆ E := by
    intro a _
    rcases hsep (fun x => decide (x = a)) ⟨a, rfl⟩ with ⟨x, hxE, hne⟩
    have htrue : decide (x = a) = true := by
      cases h : decide (x = a)
      · exact False.elim (hne h)
      · rfl
    exact (of_decide_eq_true htrue) ▸ hxE
  have hle := Finset.card_le_card huniv
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hle
  exact hle

/-! ## Section 5: Constructive CEGIS algorithm retaining complete disagreement sets -/

section FullDisagreementCEGIS

variable {X : Type u} {Y : Type v} [DecidableEq X] [DecidableEq Y]

/-- Finite list-level separation predicate. -/
def ListSeparates (E : Finset X) (t : X → Y) (S : List (X → Y)) : Prop :=
  ∀ s ∈ S, ∃ x ∈ E, s x ≠ t x

/-- Minimum-cardinality separation among subsets drawn from a finite universe list `U`. -/
def IsMinSeparatingOn (U : List X) (E : Finset X) (t : X → Y) (S : List (X → Y)) : Prop :=
  (∀ x ∈ E, x ∈ U) ∧
  ListSeparates E t S ∧
  ∀ E' : Finset X, (∀ x ∈ E', x ∈ U) → ListSeparates E' t S → E.card ≤ E'.card

/-- Computable enumeration of all subsets of a list `U`. -/
def allSubsets : List X → List (Finset X)
  | [] => [∅]
  | x :: xs =>
      let rest := allSubsets xs
      rest ++ rest.map (insert x)

theorem allSubsets_subset_mem :
    ∀ (U : List X) (E : Finset X), E ∈ allSubsets U → ∀ x ∈ E, x ∈ U
  | [], E, hE => by
      simp only [allSubsets, List.mem_singleton] at hE
      rw [hE]
      intro x hx
      simp at hx
  | a :: xs, E, hE => by
      simp only [allSubsets, List.mem_append, List.mem_map] at hE
      rcases hE with hrest | ⟨E', hE', rfl⟩
      · intro x hx
        exact List.mem_cons_of_mem a (allSubsets_subset_mem xs E hrest x hx)
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem a (allSubsets_subset_mem xs E' hE' x hx')

theorem mem_allSubsets_of_subset :
    ∀ (U : List X) (E : Finset X), (∀ x ∈ E, x ∈ U) → E ∈ allSubsets U
  | [], E, hsub => by
      have hE : E = ∅ := by
        ext x
        exact ⟨fun hx => False.elim (List.not_mem_nil (hsub x hx)), fun hx => by simp at hx⟩
      rw [hE]
      exact List.mem_singleton.mpr rfl
  | a :: xs, E, hsub => by
      simp only [allSubsets, List.mem_append, List.mem_map]
      by_cases ha : a ∈ E
      · right
        refine ⟨E.erase a, mem_allSubsets_of_subset xs (E.erase a) ?_, Finset.insert_erase ha⟩
        intro x hx
        have hne : x ≠ a := (Finset.mem_erase.mp hx).1
        have hxE : x ∈ E := (Finset.mem_erase.mp hx).2
        rcases List.mem_cons.mp (hsub x hxE) with rfl | hxs
        · exact False.elim (hne rfl)
        · exact hxs
      · left
        refine mem_allSubsets_of_subset xs E fun x hx => ?_
        rcases List.mem_cons.mp (hsub x hx) with rfl | hxs
        · exact False.elim (ha hx)
        · exact hxs

/-- Computable minimum-cardinality selector on a list of finite sets. -/
def minCardOfList : List (Finset X) → Option (Finset X)
  | [] => none
  | E :: rest =>
      match minCardOfList rest with
      | none => some E
      | some best => if E.card ≤ best.card then some E else some best

theorem minCardOfList_some_mem :
    ∀ (L : List (Finset X)) (E : Finset X), minCardOfList L = some E → E ∈ L
  | [], _, h => (by first | cases h | exact absurd h (by simp))
  | A :: rest, E, h => by
      dsimp only [minCardOfList] at h
      cases hrec : minCardOfList rest with
      | none =>
        rw [hrec] at h
        cases h
        exact List.mem_cons_self
      | some best =>
        rw [hrec] at h
        by_cases hle : A.card ≤ best.card
        · simp only [hle, ↓reduceIte, Option.some.injEq] at h
          rw [← h]
          exact List.mem_cons_self
        · simp only [hle, ↓reduceIte, Option.some.injEq] at h
          rw [← h]
          exact List.mem_cons_of_mem A (minCardOfList_some_mem rest best hrec)

theorem minCardOfList_some_le :
    ∀ (L : List (Finset X)) (E : Finset X),
      minCardOfList L = some E → ∀ E' ∈ L, E.card ≤ E'.card
  | [], _, h => (by first | cases h | exact absurd h (by simp))
  | A :: rest, E, h => by
      dsimp only [minCardOfList] at h
      cases hrec : minCardOfList rest with
      | none =>
        rw [hrec] at h
        cases h
        intro E' hE'
        rcases List.mem_cons.mp hE' with rfl | htail
        · exact le_rfl
        · have hnil : rest = [] := by
            cases rest with
            | nil => rfl
            | cons B bs =>
              dsimp only [minCardOfList] at hrec
              cases h2 : minCardOfList bs <;> rw [h2] at hrec
              · exact (by first | cases hrec | exact absurd hrec (by simp))
              · (try dsimp only at hrec); split_ifs at hrec <;> exact (by first | cases hrec | exact absurd hrec (by simp))
          rw [hnil] at htail
          cases htail
      | some best =>
        rw [hrec] at h
        have ih := minCardOfList_some_le rest best hrec
        by_cases hle : A.card ≤ best.card
        · simp only [hle, ↓reduceIte, Option.some.injEq] at h
          rw [← h]
          intro E' hE'
          rcases List.mem_cons.mp hE' with rfl | htail
          · exact le_rfl
          · exact Nat.le_trans hle (ih E' htail)
        · simp only [hle, ↓reduceIte, Option.some.injEq] at h
          rw [← h]
          intro E' hE'
          rcases List.mem_cons.mp hE' with rfl | htail
          · omega
          · exact ih E' htail

theorem minCardOfList_eq_none_iff :
    ∀ (L : List (Finset X)), minCardOfList L = none ↔ L = []
  | [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | A :: rest => by
      constructor
      · intro h
        dsimp only [minCardOfList] at h
        cases hrec : minCardOfList rest with
        | none => rw [hrec] at h; exact (by first | cases h | exact absurd h (by simp))
        | some best =>
          rw [hrec] at h
          (try dsimp only at h); split_ifs at h <;> exact (by first | cases h | exact absurd h (by simp))
      · intro h
        exact (by first | cases h | exact absurd h (by simp))

/-- Computable minimum hitting-set solver over the complete disagreement sets of `C`. -/
def minSeparatingFrom (U : List X) (t : X → Y) (C : List (X → Y)) : Option (Finset X) :=
  minCardOfList ((allSubsets U).filter (fun E => decide (∀ s ∈ C, ∃ x ∈ E, s x ≠ t x)))

theorem minSeparatingFrom_some_spec (U : List X) (t : X → Y) (C : List (X → Y))
    {E : Finset X} (h : minSeparatingFrom U t C = some E) :
    IsMinSeparatingOn U E t C := by
  have hmem := minCardOfList_some_mem _ E h
  rw [List.mem_filter] at hmem
  refine ⟨allSubsets_subset_mem U E hmem.1, of_decide_eq_true (p := ∀ s ∈ C, ∃ x ∈ E, s x ≠ t x) hmem.2, ?_⟩
  intro E' hE'sub hE'sep
  have hE'mem : E' ∈ (allSubsets U).filter (fun F => decide (∀ s ∈ C, ∃ x ∈ F, s x ≠ t x)) :=
    List.mem_filter.mpr ⟨mem_allSubsets_of_subset U E' hE'sub, decide_eq_true hE'sep⟩
  exact minCardOfList_some_le _ E h E' hE'mem

/-- Core global-optimality principle for full-disagreement-set CEGIS (constructive):
    any minimum separating set for a retained subset `C ⊆ S` that passes global
    verification on `S` is globally minimum for `S`. -/
theorem fullCegis_global_optimality (U : List X) (t : X → Y) {C S : List (X → Y)}
    {E : Finset X}
    (hCS : ∀ s ∈ C, s ∈ S)
    (hminC : IsMinSeparatingOn U E t C)
    (hsepS : ListSeparates E t S) :
    IsMinSeparatingOn U E t S := by
  refine ⟨hminC.1, hsepS, ?_⟩
  intro E' hE'sub hE'sepS
  exact hminC.2.2 E' hE'sub (fun s hsC => hE'sepS s (hCS s hsC))

/-- Computable CEGIS loop retaining full counterexample disagreement sets `D_s` via `C`. -/
def fullCegisLoop (U : List X) (t : X → Y) (S : List (X → Y)) :
    ℕ → List (X → Y) → Option (Finset X)
  | 0, _ => none
  | fuel + 1, C =>
      match minSeparatingFrom U t C with
      | none => none
      | some E =>
          match S.find? (fun s => decide (∀ x ∈ E, s x = t x)) with
          | none => some E
          | some s_ce => fullCegisLoop U t S fuel (s_ce :: C)

/-- Soundness and global optimality of `fullCegisLoop` (constructive, any fuel). -/
theorem fullCegisLoop_sound_optimal (U : List X) (t : X → Y) (S : List (X → Y)) :
    ∀ (fuel : ℕ) (C : List (X → Y)) (E : Finset X),
      (∀ s ∈ C, s ∈ S) →
      fullCegisLoop U t S fuel C = some E →
      IsMinSeparatingOn U E t S
  | 0, _, _, _, h => (by first | cases h | exact absurd h (by simp))
  | fuel + 1, C, E, hCS, h => by
      dsimp only [fullCegisLoop] at h
      cases hmin : minSeparatingFrom U t C with
      | none => rw [hmin] at h; exact (by first | cases h | exact absurd h (by simp))
      | some E₀ =>
        rw [hmin] at h
        have hspec := minSeparatingFrom_some_spec U t C hmin
        cases hfind : S.find? (fun s => decide (∀ x ∈ E₀, s x = t x)) with
        | none =>
          dsimp only at h
          rw [hfind] at h
          have h' : E₀ = E := by injection h
          subst h'
          have hsepS : ListSeparates E₀ t S := by
            intro s hsS
            have hnot := List.find?_eq_none.mp hfind s hsS
            have hnotall : ¬ ∀ x ∈ E₀, s x = t x := fun hall =>
              hnot (decide_eq_true hall)
            exact Classical.byContradiction fun hno =>
              hnotall fun x hx => Classical.byContradiction fun hne => hno ⟨x, hx, hne⟩
          exact fullCegis_global_optimality U t hCS hspec hsepS
        | some s_ce =>
          dsimp only at h
          rw [hfind] at h
          have hs_mem : s_ce ∈ S := List.mem_of_find?_eq_some hfind
          have hCS' : ∀ s ∈ s_ce :: C, s ∈ S := by
            intro s hs
            rcases List.mem_cons.mp hs with rfl | htail
            · exact hs_mem
            · exact hCS s htail
          exact fullCegisLoop_sound_optimal U t S fuel (s_ce :: C) E hCS' h

/-- Refusal on infeasible families: if `t ∈ S`, `fullCegisLoop` never returns a solution. -/
theorem fullCegisLoop_none_of_mem (U : List X) (t : X → Y) (S : List (X → Y))
    (ht : t ∈ S) (fuel : ℕ) :
    fullCegisLoop U t S fuel [] = none := by
  cases h : fullCegisLoop U t S fuel [] with
  | none => rfl
  | some E =>
    have hopt := fullCegisLoop_sound_optimal U t S fuel [] E (fun _ hx => by cases hx) h
    rcases hopt.2.1 t ht with ⟨_, _, hne⟩
    exact False.elim (hne rfl)

/-- Completeness and finite termination of `fullCegisLoop`: whenever every `s ∈ S`
    disagrees with `t` on `U`, `fullCegisLoop` with fuel `|S \ C| + 1` terminates
    and returns a globally minimum separating evaluation set. -/
theorem fullCegisLoop_complete (U : List X) (t : X → Y) (S : List (X → Y))
    (hfeas : ∀ s ∈ S, ∃ x ∈ U, s x ≠ t x) :
    ∀ (fuel : ℕ) (C : List (X → Y)),
      (∀ s ∈ C, s ∈ S) →
      (S.filter (fun s => !(C.any (fun c => decide (∀ x ∈ U, s x = c x))))).length < fuel →
      ∃ E : Finset X, fullCegisLoop U t S fuel C = some E ∧ IsMinSeparatingOn U E t S
  | 0, _, _, hlt => False.elim (Nat.not_lt_zero _ hlt)
  | fuel + 1, C, hCS, hlt => by
      have hU_sep : ListSeparates U.toFinset t C := by
        intro s hsC
        rcases hfeas s (hCS s hsC) with ⟨x, hxU, hne⟩
        exact ⟨x, List.mem_toFinset.mpr hxU, hne⟩
      have hU_mem : U.toFinset ∈
          (allSubsets U).filter (fun F => decide (∀ s ∈ C, ∃ x ∈ F, s x ≠ t x)) :=
        List.mem_filter.mpr
          ⟨mem_allSubsets_of_subset U U.toFinset (fun x hx => List.mem_toFinset.mp hx),
           decide_eq_true hU_sep⟩
      cases hmin : minSeparatingFrom U t C with
      | none =>
        have hnil := (minCardOfList_eq_none_iff _).mp hmin
        rw [hnil] at hU_mem
        cases hU_mem
      | some E₀ =>
        have hspec := minSeparatingFrom_some_spec U t C hmin
        cases hfind : S.find? (fun s => decide (∀ x ∈ E₀, s x = t x)) with
        | none =>
          have hret : fullCegisLoop U t S (fuel + 1) C = some E₀ := by
            simp only [fullCegisLoop, hmin, hfind]
          exact ⟨E₀, hret, fullCegisLoop_sound_optimal U t S (fuel + 1) C E₀ hCS hret⟩
        | some s_ce =>
          have hs_mem : s_ce ∈ S := List.mem_of_find?_eq_some hfind
          have hs_eq : ∀ x ∈ E₀, s_ce x = t x :=
            of_decide_eq_true (List.find?_some (p := fun s : X → Y => decide (∀ x ∈ E₀, s x = t x)) hfind)
          have hnot_eq_C : ∀ c ∈ C, ¬ ∀ x ∈ U, s_ce x = c x := by
            intro c hcC hsame
            rcases hspec.2.1 c hcC with ⟨x, hxE₀, hne⟩
            have hxU : x ∈ U := hspec.1 x hxE₀
            exact hne ((hsame x hxU).symm.trans (hs_eq x hxE₀))
          have hCS' : ∀ s ∈ s_ce :: C, s ∈ S := by
            intro s hs
            rcases List.mem_cons.mp hs with rfl | htail
            · exact hs_mem
            · exact hCS s htail
          have hdrop :
              (S.filter (fun s => !((s_ce :: C).any (fun c => decide (∀ x ∈ U, s x = c x))))).length <
              (S.filter (fun s => !(C.any (fun c => decide (∀ x ∈ U, s x = c x))))).length := by
            let p : (X → Y) → Bool := fun s => !(C.any (fun c => decide (∀ x ∈ U, s x = c x)))
            let q : (X → Y) → Bool := fun s => !((s_ce :: C).any (fun c => decide (∀ x ∈ U, s x = c x)))
            have hpq : ∀ s, q s = true → p s = true := by
              intro s hq
              dsimp only [p, q] at hq ⊢
              simp only [List.any_cons, Bool.not_eq_true', Bool.or_eq_false_iff] at hq
              simp only [Bool.not_eq_true']
              exact hq.2
            have hp_sce : p s_ce = true := by
              dsimp only [p]
              simp only [Bool.not_eq_true', List.any_eq_false]
              intro c hcC
              exact fun h => hnot_eq_C c hcC (of_decide_eq_true h)
            have hq_sce : q s_ce = false := by
              dsimp only [q]
              simp only [List.any_cons, Bool.not_eq_false']
              have hrefl : decide (∀ x ∈ U, True) = true := decide_eq_true (fun _ _ => trivial)
              rw [hrefl]
              rfl
            have hstrict : ∀ (L : List (X → Y)), s_ce ∈ L →
                (L.filter q).length < (L.filter p).length := by
              intro L hL
              induction L with
              | nil => cases hL
              | cons a as ih =>
                simp only [List.filter]
                rcases List.mem_cons.mp hL with rfl | htail
                · rw [hp_sce, hq_sce]
                  have hle_tail : ∀ (M : List (X → Y)), (M.filter q).length ≤ (M.filter p).length := by
                    intro M
                    induction M with
                    | nil => simp
                    | cons b bs ihM =>
                      simp only [List.filter]
                      cases hqb : q b with
                      | false =>
                        cases hpb : p b <;> simp <;> omega
                      | true =>
                        rw [hpq b hqb]
                        simp
                        omega
                  have := hle_tail as
                  simp
                  omega
                · have hih := ih htail
                  cases hqa : q a with
                  | false =>
                    cases hpa : p a <;> simp <;> omega
                  | true =>
                    rw [hpq a hqa]
                    simp
                    omega
            exact hstrict S hs_mem
          have hlt' :
              (S.filter (fun s => !((s_ce :: C).any (fun c => decide (∀ x ∈ U, s x = c x))))).length < fuel := by
            omega
          obtain ⟨E, hE, hopt⟩ := fullCegisLoop_complete U t S hfeas fuel (s_ce :: C) hCS' hlt'
          refine ⟨E, ?_, hopt⟩
          simp only [fullCegisLoop, hmin, hfind]
          exact hE

/-- Top-level executable CEGIS entry point returning a globally minimum separating set
    for `t` against `S` over `U` whenever feasible. -/
def fullCegis (U : List X) (t : X → Y) (S : List (X → Y)) : Option (Finset X) :=
  fullCegisLoop U t S (S.length + 1) []

theorem fullCegis_globally_optimal_of_feasible (U : List X) (t : X → Y) (S : List (X → Y))
    (hfeas : ∀ s ∈ S, ∃ x ∈ U, s x ≠ t x) :
    ∃ E : Finset X, fullCegis U t S = some E ∧ IsMinSeparatingOn U E t S := by
  apply fullCegisLoop_complete U t S hfeas (S.length + 1) [] (fun _ h => by cases h)
  have hle : (S.filter (fun s => !(([] : List (X → Y)).any (fun c => decide (∀ x ∈ U, s x = c x))))).length ≤ S.length :=
    List.length_filter_le _ _
  omega

end FullDisagreementCEGIS

/-! ## Section 6: Countermodels showing single-point CEGIS destroys global optimality -/

/- Minimal 3-point, 2-function countermodel:
    `D_{s₁} = {0, 2}`, `D_{s₂} = {1, 2}`, global optimum `{2}` (cardinality `1`).
    If single-point CEGIS retains only the valid witness `0 ∈ D_{s₁}` from `s₁`,
    then for EVERY valid witness `x₂ ∈ D_{s₂}` (`1` or `2`), every set hitting
    both `{0}` and `{x₂}` has cardinality at least `2 > 1`. -/
namespace CountermodelSinglePointCegis

def p0 : Fin 3 := ⟨0, by decide⟩
def p1 : Fin 3 := ⟨1, by decide⟩
def p2 : Fin 3 := ⟨2, by decide⟩

def t : Fin 3 → Bool := fun _ => false

def s₁ : Fin 3 → Bool := fun x => decide (x = p0 ∨ x = p2)
def s₂ : Fin 3 → Bool := fun x => decide (x = p1 ∨ x = p2)

def S : List (Fin 3 → Bool) := [s₁, s₂]
def U : List (Fin 3) := [p0, p1, p2]

theorem opt_singleton_separates : ListSeparates ({p2} : Finset (Fin 3)) t S := by
  intro s hs
  rcases List.mem_cons.mp hs with rfl | htail
  · exact ⟨p2, Finset.mem_singleton_self p2, by decide⟩
  · rcases List.mem_cons.mp htail with rfl | hnil
    · exact ⟨p2, Finset.mem_singleton_self p2, by decide⟩
    · cases hnil

theorem opt_singleton_min : IsMinSeparatingOn U ({p2} : Finset (Fin 3)) t S := by
  refine ⟨fun x hx => by
      rw [Finset.mem_singleton.mp hx]
      exact List.mem_cons_of_mem p0 (List.mem_cons_of_mem p1 List.mem_cons_self),
    opt_singleton_separates, ?_⟩
  intro E' _ hsep
  rcases hsep s₁ List.mem_cons_self with ⟨x, hxE', _⟩
  have hpos : 0 < E'.card := Finset.card_pos.mpr ⟨x, hxE'⟩
  have h1 : ({p2} : Finset (Fin 3)).card = 1 := Finset.card_singleton p2
  omega

theorem p0_valid_witness_s1 : p0 ∈ disagreementSet t s₁ := by
  change s₁ p0 ≠ t p0
  decide

theorem s2_fails_on_p0 : ∀ x ∈ ({p0} : Finset (Fin 3)), s₂ x = t x := by
  intro x hx
  rw [Finset.mem_singleton.mp hx]
  decide

/-- Irreversible loss of global optimality: once `{p0}` is retained as the sole witness
    for `s₁`, NO valid choice `x₂ ∈ D_{s₂}` allows a cardinality-1 solution. -/
theorem single_point_retention_destroys_optimality
    (x₂ : Fin 3) (hx₂ : x₂ ∈ disagreementSet t s₂)
    (E : Finset (Fin 3)) (h0 : p0 ∈ E) (h2 : x₂ ∈ E) :
    ({p2} : Finset (Fin 3)).card < E.card := by
  have hne : p0 ≠ x₂ := by
    intro heq
    rw [← heq] at hx₂
    exact hx₂ (by decide)
  have hsub : ({p0, x₂} : Finset (Fin 3)) ⊆ E := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact h0
    · rw [Finset.mem_singleton.mp hy']
      exact h2
  have hpair : ({p0, x₂} : Finset (Fin 3)).card = 2 := by
    rw [Finset.card_pair hne]
  have hle := Finset.card_le_card hsub
  have h1 : ({p2} : Finset (Fin 3)).card = 1 := Finset.card_singleton p2
  omega

end CountermodelSinglePointCegis

/- Unbounded `k`-to-`1` suboptimality countermodel:
    for every `k : ℕ`, on `Fin (k + 1)` with `D_{s_i} = {i.castSucc, Fin.last k}`,
    the global optimum `{Fin.last k}` has cardinality `1`, while retaining the
    valid witness `i.castSucc ∈ D_{s_i}` for each `i : Fin k` forces cardinality `≥ k`. -/
namespace CountermodelSinglePointArbitraryGap

def t (k : ℕ) : Fin (k + 1) → Bool := fun _ => false

def cand (k : ℕ) (i : Fin k) : Fin (k + 1) → Bool :=
  fun x => decide (x = i.castSucc ∨ x = Fin.last k)

def family (k : ℕ) : Set (Fin (k + 1) → Bool) :=
  Set.range (cand k)

theorem global_optimum_card_one (k : ℕ) :
    ({Fin.last k} : Finset (Fin (k + 1))).card = 1 ∧
      Separates (({Fin.last k} : Finset (Fin (k + 1))) : Set (Fin (k + 1))) (t k) (family k) := by
  refine ⟨Finset.card_singleton _, ?_⟩
  rintro _ ⟨i, rfl⟩
  refine ⟨Fin.last k, Finset.mem_singleton_self _, ?_⟩
  change decide (Fin.last k = i.castSucc ∨ Fin.last k = Fin.last k) ≠ false
  simp

theorem castSucc_valid_witness (k : ℕ) (i : Fin k) :
    i.castSucc ∈ disagreementSet (t k) (cand k i) := by
  change decide (i.castSucc = i.castSucc ∨ i.castSucc = Fin.last k) ≠ false
  simp

theorem single_point_retention_forces_card_ge_k (k : ℕ) (E : Finset (Fin (k + 1)))
    (hret : ∀ i : Fin k, i.castSucc ∈ E) :
    k ≤ E.card := by
  let img : Finset (Fin (k + 1)) := Finset.univ.image Fin.castSucc
  have hsub : img ⊆ E := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact hret i
  have hcard_img : img.card = k := by
    rw [Finset.card_image_of_injective _ (Fin.castSucc_injective _), Finset.card_univ, Fintype.card_fin]
  have hle := Finset.card_le_card hsub
  omega

end CountermodelSinglePointArbitraryGap

end CompactSeparation

#print axioms CompactSeparation.finrank_fun_finset
#print axioms CompactSeparation.finrank_le_card_of_injective_restrict
#print axioms CompactSeparation.exists_injective_evalSet
#print axioms CompactSeparation.exists_evalSet_separating_outside_subspace
#print axioms CompactSeparation.exists_evalSet_separating_in_subspace
#print axioms CompactSeparation.SharpBoundD.finrank_W
#print axioms CompactSeparation.SharpBoundD.sharp_d_lower_bound
#print axioms CompactSeparation.SharpBoundDPlusOne.finrank_W
#print axioms CompactSeparation.SharpBoundDPlusOne.sharp_d_plus_one_lower_bound
#print axioms CompactSeparation.separates_iff_hits_all_disagreementSets
#print axioms CompactSeparation.separates_iff_restrict_ne
#print axioms CompactSeparation.not_separates_of_mem
#print axioms CompactSeparation.pointEqFamily_requires_all_points
#print axioms CompactSeparation.cubeEqFamily_requires_exp_points
#print axioms CompactSeparation.fullCegis_global_optimality
#print axioms CompactSeparation.fullCegisLoop_sound_optimal
#print axioms CompactSeparation.fullCegisLoop_none_of_mem
#print axioms CompactSeparation.fullCegis_globally_optimal_of_feasible
#print axioms CompactSeparation.CountermodelSinglePointCegis.opt_singleton_min
#print axioms CompactSeparation.CountermodelSinglePointCegis.single_point_retention_destroys_optimality
#print axioms CompactSeparation.CountermodelSinglePointArbitraryGap.global_optimum_card_one
#print axioms CompactSeparation.CountermodelSinglePointArbitraryGap.single_point_retention_forces_card_ge_k