module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaCone.Forms
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaForms.ReductionAndIntegrality
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial Cardinal

variable {g M : ℕ}

namespace ThetaPresentation

variable (P : ThetaPresentation g M)

private theorem thetaField_mem_modularSub (a : Characteristic g M) : thetaField M a ∈ modularSub g M :=
  Subalgebra.mem_map.mpr ⟨thetaNull M a, thetaNull_mem_modularRing M a, rfl⟩

private theorem eval₂_mem_modularSub (p : MvPolynomial (Characteristic g M) ℤ) :
    eval₂Hom (Int.castRingHom (BaseField g)) (thetaField M) p ∈ modularSub g M := by
  induction p using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p a hp => simpa using mul_mem hp (thetaField_mem_modularSub a)

private theorem isIntegral_allGen (i : P.Index) : IsIntegral (modularSub g M) (P.allGen i) := by
  cases i with
  | inl a => exact isIntegral_algebraMap (x := (⟨thetaField M a, thetaField_mem_modularSub a⟩ : modularSub g M))
  | inr y =>
    obtain ⟨q, hq, hq0⟩ := P.integral y
    let φ := (eval₂Hom (Int.castRingHom (BaseField g)) (thetaField M)).codRestrict (modularSub g M)
      eval₂_mem_modularSub
    refine ⟨q.map φ, hq.map φ, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hq0

private theorem aeval_mem_ring' (G : MvPolynomial P.Index ℤ) : aeval P.allGen G ∈ P.ring := by
  induction G using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (Algebra.subset_adjoin (Set.mem_range_self i))

private theorem modularSub_le_ring : modularSub g M ≤ P.ring := P.le_adjoin

end ThetaPresentation

theorem ThetaPresentation.trdeg_ring_le (htr : ModularTranscendence g M) (P : ThetaPresentation g M) :
    Algebra.trdeg ℚ P.ring ≤ Fintype.card (BaseIndex g) := by
  set S := modularSub g M
  have hSK : Function.Injective (IsScalarTower.toAlgHom ℚ (BaseRing g) (BaseField g)) :=
    IsFractionRing.injective (BaseRing g) (BaseField g)
  have hS : Algebra.trdeg ℚ S = Algebra.trdeg ℚ (modularRing g M) :=
    (Subalgebra.equivMapOfInjective _ _ hSK).symm.trdeg_eq
  let _ : Algebra S P.ring := (Subalgebra.inclusion P.modularSub_le_ring).toRingHom.toAlgebra
  have : IsScalarTower ℚ S P.ring := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul S P.ring :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (Subalgebra.inclusion_injective _)
  let v : P.ring →ₐ[S] BaseField g := { P.ring.val.toRingHom with commutes' := fun _ => rfl }
  have : FaithfulSMul ℚ S :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap ℚ S).injective
  have : Algebra.IsAlgebraic S P.ring := by
    refine ⟨fun x => (IsIntegral.isAlgebraic ?_)⟩
    refine (isIntegral_algHom_iff v Subtype.val_injective).mp ?_
    have hle : P.ring ≤ (integralClosure S (BaseField g)).restrictScalars ℚ :=
      Algebra.adjoin_le (Set.range_subset_iff.mpr P.isIntegral_allGen)
    exact hle x.2
  rw [← trdeg_add_eq ℚ S (A := P.ring), trdeg_eq_zero (R := S) (A := P.ring), add_zero, hS]
  exact htr

theorem ThetaPresentation.trdeg_le (htr : ModularTranscendence g M) (P : ThetaPresentation g M) :
    Algebra.trdeg ℤ (MvPolynomial P.Index ℤ ⧸ P.ideal) ≤ Fintype.card (BaseIndex g) := by
  refine (ciSup_le' fun s => ?_).trans (P.trdeg_ring_le htr)
  let f : (MvPolynomial P.Index ℤ ⧸ P.ideal) →ₐ[ℤ] BaseField g :=
    Ideal.kerLiftAlg (aeval P.allGen : MvPolynomial P.Index ℤ →ₐ[ℤ] BaseField g)
  have hfi : Function.Injective f := Ideal.kerLiftAlg_injective _
  let x : s.1 → MvPolynomial P.Index ℤ ⧸ P.ideal := Subtype.val
  have hf : AlgebraicIndependent ℤ (f ∘ x) := s.2.map' hfi
  have hmem : ∀ r, f r ∈ P.ring := by
    rintro ⟨G⟩
    exact P.aeval_mem_ring' G
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  have hq : AlgebraicIndependent ℚ (f ∘ x) := hf.extendScalars ℚ
  exact (AlgebraicIndependent.of_comp P.ring.val
    (x := fun i : s.1 => (⟨f i, hmem i⟩ : P.ring)) hq).cardinalMk_le_trdeg

end AbcNumberFields.ThetaHeights
