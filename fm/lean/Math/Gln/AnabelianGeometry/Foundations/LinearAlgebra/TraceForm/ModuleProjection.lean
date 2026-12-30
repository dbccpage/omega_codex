import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaFunctions.QuadraticAndSpecializationDefs

noncomputable section

namespace PadicSections.G.MatrixDensityViaProjection

open PadicSections.G.ThetaVarieties Matrix

def ExistsLeftLinearMatrixProjection : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (n : Type) [Fintype n] [DecidableEq n]
    (E : Subalgebra ℚ (Matrix n n F)) (Ψ : Matrix n n F), FiniteDimensional ℚ E →
  IsUnit Ψ.det → Ψ.transpose = -Ψ →
  (∀ a ∈ E, Ψ⁻¹ * a.transpose * Ψ ∈ E ∧ (Ψ⁻¹ * a.transpose * Ψ * a = 0 → a = 0)) →
  ∃ π : Matrix n n F →ₗ[F] Matrix n n F,
    (∀ y, π y ∈ Submodule.span F (E : Set (Matrix n n F))) ∧
    (∀ a ∈ E, ∀ y, π (a * y) = a * π y) ∧ π 1 = 1

section dens

variable {F : Type} [Field F] {n : Type} [Fintype n] [DecidableEq n]

lemma mul_single_one_eq_sum_smul (a : Matrix n n F) (s j : n) :
    a * single s j (1 : F) = ∑ t, a t s • single t j (1 : F) := by
  ext r q
  rw [Matrix.sum_apply]
  by_cases hq : q = j
  · subst hq
    rw [mul_single_apply_same]
    simp [single_apply]
  · rw [mul_single_apply_of_ne (1 : F) s j r q hq a]
    simp [single_apply, Ne.symm hq]

lemma single_eq_smul_single_one (u v : n) (c : F) : single u v c = c • single u v (1 : F) := by
  rw [smul_single, smul_eq_mul, mul_one]

def projectionColumnMatrix (π : Matrix n n F →ₗ[F] Matrix n n F) (i j : n) : Matrix n n F :=
  Matrix.of fun r s => π (single s j 1) r i

lemma key_projection_apply_eq_sum (π : Matrix n n F →ₗ[F] Matrix n n F) (y : Matrix n n F) (r i : n) :
    π y r i = ∑ j, (projectionColumnMatrix π i j * y) r j := by
  conv_lhs => rw [matrix_eq_sum_single y]
  simp only [map_sum, Matrix.sum_apply, Matrix.mul_apply, projectionColumnMatrix, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ => ?_
  rw [single_eq_smul_single_one, map_smul, Matrix.smul_apply, smul_eq_mul, mul_comm]

lemma projectionColumnMatrix_commute (E : Set (Matrix n n F))
    (π : Matrix n n F →ₗ[F] Matrix n n F) (hπ : ∀ a ∈ E, ∀ y, π (a * y) = a * π y)
    (i j : n) (a : Matrix n n F) (ha : a ∈ E) :
    projectionColumnMatrix π i j * a = a * projectionColumnMatrix π i j := by
  ext r s
  have h1 : (a * projectionColumnMatrix π i j) r s = π (a * single s j 1) r i := by
    rw [hπ a ha]
    simp [Matrix.mul_apply, projectionColumnMatrix]
  rw [h1, mul_single_one_eq_sum_smul, map_sum, Matrix.sum_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_smul, Matrix.smul_apply, smul_eq_mul, mul_comm]
  rfl

lemma projection_eq_self_of_mem_bicommutant (E : Set (Matrix n n F))
    (π : Matrix n n F →ₗ[F] Matrix n n F) (hπ : ∀ a ∈ E, ∀ y, π (a * y) = a * π y)
    (h1 : π 1 = 1) (x : Matrix n n F)
    (hx : ∀ c : Matrix n n F, (∀ a ∈ E, c * a = a * c) → c * x = x * c) : π x = x := by
  ext r i
  rw [key_projection_apply_eq_sum]
  have hc : ∀ j, projectionColumnMatrix π i j * x = x * projectionColumnMatrix π i j := fun j =>
    hx _ (fun a ha => projectionColumnMatrix_commute E π hπ i j a ha)
  simp_rw [hc]
  have h1' : ∀ t, (1 : Matrix n n F) t i = ∑ j, (projectionColumnMatrix π i j) t j := by
    intro t
    rw [← h1, key_projection_apply_eq_sum]
    simp
  calc ∑ j, (x * projectionColumnMatrix π i j) r j = ∑ t, x r t * ∑ j, projectionColumnMatrix π i j t j := by
        simp only [Matrix.mul_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
    _ = ∑ t, x r t * (1 : Matrix n n F) t i := by simp_rw [h1']
    _ = x r i := by rw [← Matrix.mul_apply, Matrix.mul_one]

end dens

theorem matrixProjection_ss2 (h : ExistsLeftLinearMatrixProjection) : MatrixSubalgebraTraceFormStatement := by
  intro F _ _ n _ _ E Ψ ε u hfin hΨ hskew hE hε hεε hu h𝒜
  obtain ⟨𝒜, h𝒜s, hrange⟩ := h𝒜
  obtain ⟨π, hπs, hπE, hπ1⟩ := h F n E Ψ hfin hΨ hskew hE
  have hεu : ε * u = 0 := by
    calc ε * u = ε * ((1 - ε) * u * ε) := by rw [hu]
      _ = 0 := by rw [← mul_assoc, ← mul_assoc, mul_sub, mul_one, hεε, sub_self, zero_mul, zero_mul]
  have huε : u * ε = u := by
    calc u * ε = (1 - ε) * u * ε * ε := by rw [hu]
      _ = u := by rw [mul_assoc, hεε, hu]
  have huu : u * u = 0 := by
    calc u * u = u * ε * u := by rw [huε]
      _ = 0 := by rw [mul_assoc, hεu, mul_zero]
  have hfε : (ε + u) * ε = ε + u := by rw [add_mul, hεε, huε]
  have hεf : ε * (ε + u) = ε := by rw [mul_add, hεε, hεu, add_zero]
  have hff : (ε + u) * (ε + u) = ε + u := by
    rw [mul_add, hfε, add_mul (ε) u u, hεu, huu, add_zero, add_zero]
  have hεS : ε ∈ Submodule.span F (E : Set (Matrix n n F)) := Submodule.subset_span hε
  have hcomm : ∀ c : Matrix n n F, (∀ a ∈ E, c * a = a * c) → c * (ε + u) = (ε + u) * c := by
    intro c hc
    have hcB : ∀ b ∈ Submodule.span F (E : Set (Matrix n n F)), c * b = b * c := by
      intro b hb
      induction hb using Submodule.span_induction with
      | mem x hx => exact hc x hx
      | zero => simp
      | add x y _ _ hx hy => rw [mul_add, add_mul, hx, hy]
      | smul r x _ hx => rw [mul_smul_comm, smul_mul_assoc, hx]
    have hR : ∀ v, c *ᵥ ((ε + u) *ᵥ v) ∈ LinearMap.range (ε + u).mulVecLin := by
      have hle : (⨆ a ∈ 𝒜, LinearMap.range a.mulVecLin) ≤
          (⨆ a ∈ 𝒜, LinearMap.range a.mulVecLin).comap c.mulVecLin := by
        refine iSup₂_le fun a ha => ?_
        rintro _ ⟨v, rfl⟩
        rw [Submodule.mem_comap]
        show c *ᵥ (a *ᵥ v) ∈ (⨆ b ∈ 𝒜, LinearMap.range (Matrix.mulVecLin b))
        rw [Matrix.mulVec_mulVec, hcB a (h𝒜s ha), ← Matrix.mulVec_mulVec]
        have hm : a.mulVecLin (c *ᵥ v) ∈ LinearMap.range a.mulVecLin := LinearMap.mem_range_self _ _
        exact (le_iSup₂ (f := fun a (_ : a ∈ 𝒜) => LinearMap.range a.mulVecLin) a ha) hm
      intro v
      have hv : (ε + u) *ᵥ v ∈ ⨆ a ∈ 𝒜, LinearMap.range a.mulVecLin := by
        rw [hrange]; exact ⟨v, rfl⟩
      have h2 := hle hv
      rw [Submodule.mem_comap, hrange] at h2
      exact h2
    apply Matrix.toLin'.injective
    refine LinearMap.ext fun v => ?_
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply]
    obtain ⟨z, hz⟩ := hR v
    have hz' : c *ᵥ ((ε + u) *ᵥ v) = (ε + u) *ᵥ z := hz.symm
    have hfix : (ε + u) *ᵥ (c *ᵥ ((ε + u) *ᵥ v)) = c *ᵥ ((ε + u) *ᵥ v) := by
      rw [hz', Matrix.mulVec_mulVec, hff]
    have hker : (ε + u) *ᵥ (c *ᵥ (v - (ε + u) *ᵥ v)) = 0 := by
      have h0 : ε *ᵥ (v - (ε + u) *ᵥ v) = 0 := by
        rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hεf, sub_self]
      have h1 : ε *ᵥ (c *ᵥ (v - (ε + u) *ᵥ v)) = 0 := by
        rw [Matrix.mulVec_mulVec, ← hc ε hε, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
      calc (ε + u) *ᵥ (c *ᵥ (v - (ε + u) *ᵥ v)) = ((ε + u) * ε) *ᵥ (c *ᵥ (v - (ε + u) *ᵥ v)) := by
            rw [hfε]
        _ = 0 := by rw [← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hfix]
    have hsplit : v = (ε + u) *ᵥ v + (v - (ε + u) *ᵥ v) := by abel
    conv_rhs => rw [hsplit, Matrix.mulVec_add, Matrix.mulVec_add, hker, add_zero]
  have hfix := projection_eq_self_of_mem_bicommutant (E : Set (Matrix n n F)) π hπE hπ1 (ε + u) hcomm
  have hfS : ε + u ∈ Submodule.span F (E : Set (Matrix n n F)) := hfix ▸ hπs (ε + u)
  have : u = (ε + u) - ε := by abel
  rw [this]
  exact Submodule.sub_mem _ hfS hεS

end PadicSections.G.MatrixDensityViaProjection
