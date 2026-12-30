import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.TensorProductDomain

noncomputable section

open Classical

namespace PadicSections.G.AlgebraicPolynomialInjective

open TensorProduct MvPolynomial

variable {L0 Ω : Type} [Field L0] [Field Ω] [Algebra L0 Ω]

theorem alg_poly {ι : Type} (E : IntermediateField L0 Ω) (t : ι → E)
    (hE : ∀ y ∈ E, IsAlgebraic (Algebra.adjoin L0 (Set.range fun j => (t j : Ω))) y) (e : E) :
    @IsAlgebraic (MvPolynomial ι L0) E _ _ (aeval t).toRingHom.toAlgebra e := by
  letI : Algebra (MvPolynomial ι L0) E := (aeval t).toRingHom.toAlgebra
  have h := hE e e.2
  rw [Algebra.adjoin_range_eq_range_aeval] at h
  refine IsAlgebraic.of_ringHom_of_comp_eq (aeval fun j => (t j : Ω)).rangeRestrict E.val h
    (AlgHom.rangeRestrict_surjective _) Subtype.val_injective ?_
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [RingHom.algebraMap_toAlgebra]
  · intro j
    simp [RingHom.algebraMap_toAlgebra]

variable [IsAlgClosed L0]

theorem inj {ι ι' : Type} (E1 E2 : IntermediateField L0 Ω) (t : ι → E1) (s : ι' → E2)
    (hts : AlgebraicIndependent L0 (Sum.elim (fun j => (t j : Ω)) (fun j => (s j : Ω))))
    (h1 : ∀ y ∈ E1, IsAlgebraic (Algebra.adjoin L0 (Set.range fun j => (t j : Ω))) y)
    (h2 : ∀ y ∈ E2, IsAlgebraic (Algebra.adjoin L0 (Set.range fun j => (s j : Ω))) y) :
    Function.Injective (Algebra.TensorProduct.productMap E1.val E2.val) := by
  haveI : IsDomain (E1 ⊗[L0] E2) := PadicSections.G.isDomain_tensorProduct_of_isAlgClosed₂ L0 E1 E2
  let μ := Algebra.TensorProduct.productMap E1.val E2.val
  let ι0 : MvPolynomial (ι ⊕ ι') L0 →ₐ[L0] E1 ⊗[L0] E2 :=
    aeval (Sum.elim (fun j => (t j) ⊗ₜ[L0] (1 : E2)) (fun j => (1 : E1) ⊗ₜ[L0] (s j)))
  letI : Algebra (MvPolynomial (ι ⊕ ι') L0) (E1 ⊗[L0] E2) := ι0.toRingHom.toAlgebra
  have hμι : μ.comp ι0 = aeval (Sum.elim (fun j => (t j : Ω)) (fun j => (s j : Ω))) := by
    apply MvPolynomial.algHom_ext
    intro i
    rcases i with j | j <;> simp [μ, ι0]
  letI : Algebra (MvPolynomial ι L0) E1 := (aeval t).toRingHom.toAlgebra
  letI : Algebra (MvPolynomial ι' L0) E2 := (aeval s).toRingHom.toAlgebra
  have hl : ∀ e : E1, IsAlgebraic (MvPolynomial (ι ⊕ ι') L0) (e ⊗ₜ[L0] (1 : E2)) := by
    intro e
    refine IsAlgebraic.ringHom_of_comp_eq
      (rename Sum.inl : MvPolynomial ι L0 →ₐ[L0] MvPolynomial (ι ⊕ ι') L0)
      (Algebra.TensorProduct.includeLeft : E1 →ₐ[L0] E1 ⊗[L0] E2) (alg_poly E1 t h1 e)
      (rename_injective _ Sum.inl_injective) ?_
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [RingHom.algebraMap_toAlgebra, ι0]
    · intro j
      simp [RingHom.algebraMap_toAlgebra, ι0]
  have hr : ∀ f : E2, IsAlgebraic (MvPolynomial (ι ⊕ ι') L0) ((1 : E1) ⊗ₜ[L0] f) := by
    intro f
    refine IsAlgebraic.ringHom_of_comp_eq
      (rename Sum.inr : MvPolynomial ι' L0 →ₐ[L0] MvPolynomial (ι ⊕ ι') L0)
      (Algebra.TensorProduct.includeRight : E2 →ₐ[L0] E1 ⊗[L0] E2) (alg_poly E2 s h2 f)
      (rename_injective _ Sum.inr_injective) ?_
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [RingHom.algebraMap_toAlgebra, ι0]
    · intro j
      simp [RingHom.algebraMap_toAlgebra, ι0]
  have hall : ∀ z : E1 ⊗[L0] E2, IsAlgebraic (MvPolynomial (ι ⊕ ι') L0) z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact isAlgebraic_zero
    | tmul e f =>
      have : e ⊗ₜ[L0] f = (e ⊗ₜ[L0] (1 : E2)) * ((1 : E1) ⊗ₜ[L0] f) := by
        simp [Algebra.TensorProduct.tmul_mul_tmul]
      rw [this]
      exact (hl e).mul (hr f)
    | add x y hx hy => exact hx.add hy
  rw [injective_iff_map_eq_zero]
  intro z hz
  by_contra hz0
  have hne := Ideal.comap_ne_bot_of_algebraic_mem hz0 (show z ∈ RingHom.ker μ from hz) (hall z)
  apply hne
  rw [eq_bot_iff]
  intro a ha
  rw [Ideal.mem_comap, RingHom.mem_ker] at ha
  have ha' : aeval (Sum.elim (fun j => (t j : Ω)) (fun j => (s j : Ω))) a = 0 := by
    rw [← hμι]
    exact ha
  rw [Ideal.mem_bot]
  exact hts (ha'.trans (map_zero _).symm)

end PadicSections.G.AlgebraicPolynomialInjective
