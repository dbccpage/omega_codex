import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFamilies.ArithmeticForms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SectionToBlock.AlgebraicGenerators

namespace AbsoluteGrothendieck.W71.Pn
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Polynomial AbsoluteGrothendieck.W71.GaussFamilies
open scoped IntermediateField
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem alg_down2 {CC : Type} [NontriviallyNormedField CC] {K L : Subfield CC} {x : CC}
    (hint : IsIntegral K x) (hLe : L = Subfield.closure ((K : Set CC) ∪ {x})) {s : CC} (hs : isAlgebraicOverSubfield L s) :
    isAlgebraicOverSubfield K s := by
  set M := IntermediateField.adjoin K {x}
  have : FiniteDimensional K M := IntermediateField.adjoin.finiteDimensional hint
  have hFF : ∀ a ∈ L, a ∈ M := by
    intro a ha
    rw [hLe, ← adjoin_singleton_toSubfield_eq_closure] at ha
    exact (IntermediateField.mem_toSubfield _ _).1 ha
  obtain ⟨q, hq0, hqc, hqs⟩ := hs
  have hl : q ∈ Polynomial.lifts (algebraMap M CC) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n; exact ⟨⟨_, hFF _ (hqc n)⟩, rfl⟩
  obtain ⟨q', hq'⟩ := (Polynomial.mem_lifts q).mp hl
  have hM : IsAlgebraic M s := by
    refine ⟨q', ?_, ?_⟩
    · rintro rfl; apply hq0; rw [← hq', Polynomial.map_zero]
    · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hq']; exact hqs
  rw [isAlgebraicOverSubfield_iff_isIntegral, ← isAlgebraic_iff_isIntegral]
  exact hM.restrictScalars K

theorem inertia_eq_of_smul_eq (u u' : padicInertiaSubgroup p) (h : ∀ z : ℂ_[p], u • z = u' • z) : u = u' := by
  have h1 : ((u⁻¹ * u' : padicInertiaSubgroup p) : padicAbsGaloisGroup p) = 1 := by
    apply padicAbsGalois_eq_one_of_forall_smul_eq
    intro z
    change (u⁻¹ * u') • z = z
    exact (mul_smul u⁻¹ u' z).trans ((congrArg (fun w : ℂ_[p] => u⁻¹ • w) (h z).symm).trans (inv_smul_smul u z))
  have h2 : u⁻¹ * u' = 1 := Subtype.ext h1
  rw [← mul_inv_cancel_left u u', h2, mul_one]

end
end AbsoluteGrothendieck.W71.Pn
