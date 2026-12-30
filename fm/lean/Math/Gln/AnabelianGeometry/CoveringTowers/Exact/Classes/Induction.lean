import Gln.AnabelianGeometry.CoveringTowers.Exact.Classes.Clifford

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Classes

open Matrix

variable {U K : Type} [Group U] [Field K] {n m : ℕ}

structure Induced (L : Subgroup U) [Fintype (U ⧸ L)] (φ : U → Matrix (Fin n) (Fin n) K)
    (θ : U →* Matrix (Fin m) (Fin m) K) where
  proj : Matrix (Fin n) (Fin m) K
  incl : Matrix (Fin m) (Fin n) K
  isHomOn : IsHomOn L φ
  coefficient : ∀ x, proj * (θ x * incl) = φ x
  sum_eq_one : ∑ y : U ⧸ L, θ y.out * incl * (proj * θ y.out⁻¹) = 1

variable {L : Subgroup U} [Fintype (U ⧸ L)] {φ : U → Matrix (Fin n) (Fin n) K}

theorem IsHomOn.exists_induced (hφ : IsHomOn L φ) :
    ∃ θ : U →* Matrix (Fin (L.index * n)) (Fin (L.index * n)) K, Nonempty (Induced L φ θ) := by
  obtain ⟨ε⟩ : Nonempty (Fin (L.index * n) ≃ (U ⧸ L) × Fin n) :=
    Finite.card_eq.1 (by simp [Subgroup.index])
  have key (x z : U) : ∑ y : U ⧸ L, φ (x * y.out) * φ (y.out⁻¹ * z) = φ (x * z) := by
    rw [Fintype.sum_eq_single (z : U ⧸ L) fun s hs => by rw [hφ.out_inv_mul hs, mul_zero],
      ← hφ.mul_right _ (out_inv_mul_mem L z), mul_assoc, mul_inv_cancel_left]
  have entry (x z : U) (a b : Fin n) :
      ∑ k, φ (x * (ε k).1.out) a (ε k).2 * φ ((ε k).1.out⁻¹ * z) (ε k).2 b = φ (x * z) a b := by
    rw [← key, ← ε.symm.sum_comp]
    simp [Fintype.sum_prod_type, Matrix.sum_apply, mul_apply]
  have one (i j) : φ ((ε i).1.out⁻¹ * (ε j).1.out) (ε i).2 (ε j).2 = (1 : Matrix _ _ K) i j := by
    by_cases h : (ε i).1 = (ε j).1
    · rw [h, inv_mul_cancel, hφ.one]
      exact if_congr (by rw [← ε.injective.eq_iff, Prod.ext_iff, and_iff_right h]) rfl rfl
    · rw [hφ.out_inv_mul (by simpa), one_apply_ne (by rintro rfl; exact h rfl), Matrix.zero_apply]
  let θ : U →* Matrix _ _ K :=
    { toFun x := .of fun i j => φ ((ε i).1.out⁻¹ * x * (ε j).1.out) (ε i).2 (ε j).2
      map_one' := by ext i j; simp [one]
      map_mul' x z := by
        ext i j
        simpa [mul_apply, mul_assoc] using (entry ((ε i).1.out⁻¹ * x) (z * (ε j).1.out) _ _).symm }
  let P (x : U) : Matrix _ _ K := .of fun a j => φ (x * (ε j).1.out) a (ε j).2
  let I (x : U) : Matrix _ _ K := .of fun i b => φ ((ε i).1.out⁻¹ * x) (ε i).2 b
  have hI (x : U) : θ x * I 1 = I x := by
    ext i b
    exact (entry ((ε i).1.out⁻¹ * x) 1 _ _).trans (by simp [I])
  have hP (x : U) : P 1 * θ x = P x := by
    ext a j
    simpa [mul_apply, mul_assoc, θ, P] using entry 1 (x * (ε j).1.out) a (ε j).2
  refine ⟨θ, ⟨P 1, I 1, hφ, fun x => ?_, ?_⟩⟩
  · rw [hI]
    ext a b
    exact (entry 1 x a b).trans (by rw [one_mul])
  · ext i j
    simp only [hI, hP]
    rw [← one, ← key, Matrix.sum_apply, Matrix.sum_apply]
    rfl

namespace Induced

variable {θ : U →* Matrix (Fin m) (Fin m) K} (I : Induced L φ θ)

theorem coefficient_mul (x y : U) : I.proj * θ x * (θ y * I.incl) = φ (x * y) := by
  simp only [← I.coefficient, map_mul, Matrix.mul_assoc]

theorem proj_mul_incl : I.proj * I.incl = 1 := by simpa [I.isHomOn.one] using I.coefficient 1

theorem ext_left {k : ℕ} {A B : Matrix (Fin m) (Fin k) K}
    (h : ∀ x, I.proj * θ x * A = I.proj * θ x * B) : A = B := by
  rw [← A.one_mul, ← B.one_mul, ← I.sum_eq_one]
  simp only [Matrix.sum_mul, Matrix.mul_assoc (θ _ * I.incl), h]

theorem ext_right {k : ℕ} {A B : Matrix (Fin k) (Fin m) K}
    (h : ∀ y : U ⧸ L, A * (θ y.out * I.incl) = B * (θ y.out * I.incl)) : A = B := by
  rw [← A.mul_one, ← B.mul_one, ← I.sum_eq_one]
  simp only [Matrix.mul_sum, ← Matrix.mul_assoc _ (θ _ * I.incl), h]

theorem proj_mul {x : U} (hx : x ∈ L) : I.proj * θ x = φ x * I.proj :=
  I.ext_right fun y => by rw [I.coefficient_mul, Matrix.mul_assoc, I.coefficient, I.isHomOn.mul_left hx]

theorem mul_incl {x : U} (hx : x ∈ L) : θ x * I.incl = I.incl * φ x :=
  I.ext_left fun y => by
    rw [I.coefficient_mul, I.isHomOn.mul_right _ hx, ← I.coefficient y]
    simp only [Matrix.mul_assoc]

theorem mul_mul_incl {w y : U} (h : y⁻¹ * w * y ∈ L) :
    θ w * (θ y * I.incl) = θ y * I.incl * φ (y⁻¹ * w * y) := by
  rw [Matrix.mul_assoc, ← I.mul_incl h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← map_mul, ← map_mul]
  simp only [mul_assoc, mul_inv_cancel_left]

include I

theorem le_ker {N : Subgroup U} [hN : N.Normal] (hL : N ≤ L) (h : ∀ x ∈ N, φ x = 1) : N ≤ θ.ker :=
  fun x hx => I.ext_right fun y => by
    rw [I.mul_mul_incl (hL (hN.conj_mem' x hx _)), h _ (hN.conj_mem' x hx _), Matrix.mul_one,
      Matrix.one_mul]

theorem exists_intertwiner (α : MulAut U) (hα : ∀ x ∈ L, α x ∈ L) (B₀ : Matrix (Fin n) (Fin n) K)
    (h : ∀ x ∈ L, φ (α x) * B₀ = B₀ * φ x) : ∃ B, (∀ x, θ (α x) * B = B * θ x) ∧
      ∀ x, twistedInduction L α (fun x => (φ x * B₀).trace) x = (θ x * B).trace := by
  obtain ⟨B, hB⟩ : ∃ B, B = ∑ y : U ⧸ L, θ (α y.out) * I.incl * B₀ * (I.proj * θ y.out⁻¹) := ⟨_, rfl⟩
  have key (x : U) : B * (θ x * I.incl) = θ (α x) * I.incl * B₀ := by
    have hx := out_inv_mul_mem L x
    simp only [hB, Matrix.sum_mul, Matrix.mul_assoc _ (I.proj * θ _), I.coefficient_mul]
    rw [Fintype.sum_eq_single (x : U ⧸ L) fun s hs => by rw [I.isHomOn.out_inv_mul hs, Matrix.mul_zero],
      Matrix.mul_assoc, ← h _ hx, ← Matrix.mul_assoc, Matrix.mul_assoc _ I.incl, ← I.mul_incl (hα _ hx),
      ← Matrix.mul_assoc, ← map_mul, ← map_mul, mul_inv_cancel_left]
  refine ⟨B, fun x => I.ext_right fun y => ?_, fun x => ?_⟩
  · rw [Matrix.mul_assoc, key]
    simpa only [map_mul, Matrix.mul_assoc] using (key (x * y.out)).symm
  · rw [twistedInduction, finsum_eq_sum_of_fintype, hB, Matrix.mul_sum, trace_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Matrix.mul_assoc, trace_mul_comm _ (I.proj * _), ← I.coefficient]
    simp only [map_mul, Matrix.mul_assoc]

theorem span_eq_top (hspan : Submodule.span K (Set.range φ) = ⊤)
    (h : ∀ y ∉ L, ∃ (w : U) (c : U → K), c 1 ≠ c y ∧ ∀ x, x⁻¹ * w * x ∈ L ∧ φ (x⁻¹ * w * x) = c x • 1) :
    Submodule.span K (Set.range θ) = ⊤ := by
  classical
  let A := Algebra.adjoin K (Set.range θ)
  have hθ (x : U) : θ x ∈ A := Algebra.subset_adjoin ⟨x, rfl⟩
  have hs (s : Finset (U ⧸ L)) :
      ∃ a ∈ A, a * I.incl = I.incl ∧ ∀ y ∈ s, y.out ∉ L → a * (θ y.out * I.incl) = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, one_mem _, by simp⟩
    | insert y s _ ih =>
      by_cases hy : y.out ∈ L
      · simpa [hy] using ih
      obtain ⟨a, ha, h₁, h₀⟩ := ih
      obtain ⟨w, c, hc, hw⟩ := h _ hy
      have key (x : U) :
          a * (θ w - c y.out • 1) * (θ x * I.incl) = (c x - c y.out) • (a * (θ x * I.incl)) := by
        rw [Matrix.mul_assoc, Matrix.sub_mul, I.mul_mul_incl (hw x).1, (hw x).2]
        simp [Matrix.mul_sub, sub_smul]
      refine ⟨(c 1 - c y.out)⁻¹ • (a * (θ w - c y.out • 1)),
        A.smul_mem (mul_mem ha (sub_mem (hθ w) (A.smul_mem (one_mem _) _))) _, ?_, ?_⟩
      · rw [Matrix.smul_mul, inv_smul_eq_iff₀ (sub_ne_zero.2 hc)]
        simpa [h₁] using key 1
      · simp +contextual [key, h₀]
  have hproj : I.incl * I.proj ∈ A := by
    obtain ⟨a, ha, h₁, h₀⟩ := hs .univ
    convert ha
    refine I.ext_right fun y => ?_
    rw [Matrix.mul_assoc, I.coefficient]
    by_cases hy : y.out ∈ L
    · rw [I.mul_incl hy, ← Matrix.mul_assoc, h₁]
    · rw [h₀ y (by simp) hy, I.isHomOn.zero _ hy, Matrix.mul_zero]
  have hblock (X : Matrix (Fin n) (Fin n) K) : I.incl * X * I.proj ∈ A := by
    induction hspan.ge (Submodule.mem_top (x := X)) using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨x, rfl⟩ := hx
      simpa only [← I.coefficient, Matrix.mul_assoc] using mul_mem (mul_mem hproj (hθ x)) hproj
    | zero => simp
    | add _ _ _ _ h h' => simpa only [Matrix.mul_add, Matrix.add_mul] using add_mem h h'
    | smul c _ _ h => simpa only [Matrix.mul_smul, Matrix.smul_mul] using A.smul_mem h c
  rw [← Burnside.adjoin_range_toSubmodule, Submodule.eq_top_iff']
  intro X
  rw [show X = 1 * X * 1 by simp, ← I.sum_eq_one, Finset.sum_mul, Finset.sum_mul_sum]
  refine A.sum_mem fun y _ => A.sum_mem fun z _ => ?_
  simpa only [Matrix.mul_assoc] using
    mul_mem (mul_mem (hθ y.out) (hblock (I.proj * θ y.out⁻¹ * X * θ z.out * I.incl))) (hθ z.out⁻¹)

theorem exists_eq_coboundary {z : U → Fin m → K} (hz : ∀ x y, z (x * y) = z x + θ x *ᵥ z y)
    (h : ∀ x ∈ L, I.proj *ᵥ z x = 0) : ∃ v, z = fun x => θ x *ᵥ v - v := by
  obtain ⟨v, hv⟩ : ∃ v, ∀ x, (I.proj * θ x) *ᵥ v = I.proj *ᵥ z x := by
    refine ⟨∑ y : U ⧸ L, (θ y.out * I.incl) *ᵥ I.proj *ᵥ z y.out⁻¹, fun x => ?_⟩
    have hx (y : U ⧸ L) : x * y.out ∈ L ↔ y = (x⁻¹ : U) := by
      rw [← out_inv_mul_mem_iff, ← _root_.mul_inv_rev, inv_mem_iff]
    simp only [mulVec_sum, mulVec_mulVec _ (I.proj * θ _) (θ _ * I.incl), I.coefficient_mul]
    rw [Fintype.sum_eq_single ((x⁻¹ : U) : U ⧸ L) fun s hs => by
      rw [I.isHomOn.zero _ (mt (hx s).1 hs), zero_mulVec]]
    have hy := (hx _).2 rfl
    generalize Quotient.out ((x⁻¹ : U) : U ⧸ L) = y at hy
    conv_rhs => rw [← mul_inv_cancel_right x y, hz, mulVec_add, h _ hy, zero_add, mulVec_mulVec,
      I.proj_mul hy, ← mulVec_mulVec]
  refine ⟨v, funext fun x => ?_⟩
  rw [← one_mulVec (z x), ← one_mulVec (_ - v), ← I.sum_eq_one, sum_mulVec, sum_mulVec]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [← mulVec_mulVec _ (θ _ * I.incl)]
  congr 1
  rw [mulVec_sub, mulVec_mulVec, Matrix.mul_assoc, ← map_mul, hv, hv, hz, mulVec_add, mulVec_mulVec,
    add_sub_cancel_left]

end Induced

def Induced.dual {p : ℕ} [Fact p.Prime] {Q L : Subgroup U} [Fintype (Q ⧸ L.subgroupOf Q)]
    {σ : L →* Matrix (Fin n) (Fin n) (PadicAlgCl p)} {θ : Q →* Matrix (Fin m) (Fin m) (PadicAlgCl p)}
    (I : Induced (L.subgroupOf Q) (extendByZero Q σ) θ) :
    Induced (L.subgroupOf Q) (extendByZero Q (contragredient σ)) (contragredient θ) where
  proj := I.inclᵀ
  incl := I.projᵀ
  isHomOn := isHomOn_extendByZero _ _
  coefficient x := by
    change I.inclᵀ * ((θ x⁻¹)ᵀ * I.projᵀ) = _
    rw [← transpose_mul, ← transpose_mul, Matrix.mul_assoc, I.coefficient]
    by_cases h : x.1 ∈ L
    · rw [extendByZero_of_mem _ h, extendByZero_of_mem (x := x⁻¹) _ (L.inv_mem h)]
      rfl
    · simp [extendByZero, h]
  sum_eq_one := by
    simpa [contragredient, transpose_sum, Matrix.mul_assoc] using congr($(I.sum_eq_one)ᵀ)

theorem isUnit_of_intertwines {ι : Type} {θ θ' : ι → Matrix (Fin m) (Fin m) K}
    (hθ : Submodule.span K (Set.range θ) = ⊤) {B : Matrix (Fin m) (Fin m) K}
    (h : ∀ x, θ' x * B = B * θ x) (hB : B ≠ 0) : IsUnit B := by
  refine mulVec_injective_iff_isUnit.1 (LinearMap.ker_eq_bot (f := B.toLin').1 ?_)
  refine (Burnside.eq_bot_or_eq_top hθ fun x v (hv : B *ᵥ v = 0) => ?_).resolve_right
    (by rwa [LinearMap.ker_eq_top, LinearEquiv.map_eq_zero_iff])
  change B *ᵥ _ = 0
  rw [mulVec_mulVec, ← h, ← mulVec_mulVec, hv, mulVec_zero]

end MainClauses.AnabelianReciprocity.Tower.Exact.Classes
