import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.LatticeDescent.ApproximationLemmas
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.PrincipalIdealDomain

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm MvPowerSeries

noncomputable section

def tateConstHom {C' : Type} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}
    (ρ : Fin g → ℝ) : C' →+* polyradiusTateAlgebra C' g ρ where
  toFun := tateConst ρ
  map_one' := tateConst_one
  map_mul' a b := (tateConst_mul a b).symm
  map_zero' := Subtype.ext (by simp [tateConst])
  map_add' a b := Subtype.ext (by simp [tateConst, map_add])

theorem R1_domain (F₁ : Type*) [NontriviallyNormedField F₁] [IsUltrametricDist F₁]
    [CompleteSpace F₁] : IsDomain (polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ))) :=
  (tateAlgebraOneVarPrincipalIdealDomain_thm F₁).1

theorem R1_pid (F₁ : Type*) [NontriviallyNormedField F₁] [IsUltrametricDist F₁]
    [CompleteSpace F₁] : IsPrincipalIdealRing (polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ))) :=
  (tateAlgebraOneVarPrincipalIdealDomain_thm F₁).2

theorem charZero_tateAlgebra_and_tateGaussField {C' : Type} [NontriviallyNormedField C'] [IsUltrametricDist C'] [CharZero C']
    {g : ℕ} {ρ : Fin g → ℝ} {F₁ : Type} [NontriviallyNormedField F₁] [IsUltrametricDist F₁]
    (J : polyradiusTateAlgebra C' g ρ →+* polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ))) :
    CharZero (polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ))) ∧ CharZero (tateGaussField F₁ 1 (fun _ => (1 : ℝ))) := by
  let φ : C' →+* tateGaussField F₁ 1 (fun _ => (1 : ℝ)) :=
    (algebraMap (polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ))) (tateGaussField F₁ 1 (fun _ => (1 : ℝ)))).comp
      (J.comp (tateConstHom ρ))
  have hφ : Function.Injective φ := φ.injective
  have hψ : Function.Injective (J.comp (tateConstHom ρ)) := fun a b h => hφ (by
    simp only [φ, RingHom.comp_apply] at h ⊢
    rw [h])
  exact ⟨charZero_of_injective_ringHom hψ, charZero_of_injective_ringHom hφ⟩

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial
