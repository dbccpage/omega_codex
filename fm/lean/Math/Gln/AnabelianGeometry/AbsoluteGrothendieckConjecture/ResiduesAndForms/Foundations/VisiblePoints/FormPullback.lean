import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.VisiblePoints.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussCompletionMoments.MomentData

open MvPolynomial

noncomputable section

namespace AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {d : ℕ} {HH : Type}
  [Field HH] [Algebra (GaussCompletion K d) HH]

theorem pullbackDerivation_algebraMap_eq_zero [CompleteSpace K] [CharZero K] (D' : Fin (d + 1) → Derivation ℤ HH HH)
    (hD : ∀ j f, D' j (algebraMap _ HH f) = algebraMap _ HH (gaussCompletionPderiv K d j f))
    [Algebra K HH] (hKH : ∀ c : K, algebraMap K HH c = extensionConstHom K d HH c) (i : Fin (d + 1))
    (c : K) : D' i (algebraMap K HH c) = 0 := by
  rw [hKH]
  exact extended_derivation_const_eq_zero D' hD i c

def restrictedDerivation [Algebra K HH] {n : ℕ} (v : Fin n → HH) (δ : Derivation ℤ HH HH)
    (hδ : ∀ c : K, δ (algebraMap K HH c) = 0) : Derivation K (pointFunctionField K HH v) HH :=
  Derivation.mk'
    { toFun := fun f => δ (f : HH)
      map_add' := fun f g => by simp
      map_smul' := fun c f => by
        simp only [RingHom.id_apply]
        rw [IntermediateField.coe_smul, Algebra.smul_def, Algebra.smul_def, Derivation.leibniz,
          hδ, smul_zero, add_zero, smul_eq_mul] }
    (fun f g => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, IntermediateField.coe_mul, Derivation.leibniz]
      rfl)

theorem exists_isPullbackCoeff (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K] (hK : isDiscretelyValuedNorm K) (d : ℕ) (HH : Type) [Field HH]
    [Algebra (GaussCompletion K d) HH] [FiniteDimensional (GaussCompletion K d) HH]
    [IsGalois (GaussCompletion K d) HH] (D' : Fin (d + 1) → Derivation ℤ HH HH)
    (Y : Type) [Fintype Y] (u : Y → Fin (d + 1) → HH) (M : Y → HH)
    (Γ : Type) [Fintype Γ] (x : Γ → Fin (d + 1) → K) (h : isHyperplaneMomentData K d HH D' u M x)
    [Algebra K HH] (hKH : ∀ c : K, algebraMap K HH c = extensionConstHom K d HH c) (y : Y)
    (i : Fin (d + 1)) :
    ∃ ℓ : KaehlerDifferential K (pointFunctionField K HH (u y)) →ₗ[pointFunctionField K HH (u y)] HH,
      isPullbackCoeff K HH (u y) (D' i) ℓ := by
  refine ⟨(restrictedDerivation (u y) (D' i) (pullbackDerivation_algebraMap_eq_zero D' h.1 hKH i)).liftKaehlerDifferential, ?_⟩
  intro f
  rw [Derivation.liftKaehlerDifferential_comp_D]
  rfl

theorem formPullbackExists_check : formPullbackExists = type_of% @exists_isPullbackCoeff := rfl

end AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂
