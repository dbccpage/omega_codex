import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.PartialLFunctions
import Gln.AutomorphicForms.GeneralLinear.IsobaricUniqueness.IdeleOrders

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped ComplexConjugate Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.NonvanishingCuspidalProperties
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis GeneralLinearForms.RankinSelbergIntegrals

theorem satakeSystemTheory_G3 (hapi : SatakeTheoryBasicProperties) (h3 : St_G3) (k : Type) [Field k] [NumberField k] : satakeSystemTheory.G3 k := by
  intro S a b ha hb
  have hA := hapi k
  have hcj : ∀ v ∉ S, SatakeSystemBackground.cj b v = (b v).map (·⁻¹) := fun v hv => ((hA.uni S b hb v hv).1).symm
  obtain ⟨f, hf⟩ := ha
  obtain ⟨g, hg⟩ := hb
  have hE : ∀ L, IsEuler S (fun v => eulerFactorPolynomial (ten (a v) ((b v).map (·⁻¹)))) L →
      IsEuler S (fun v => eulerFactorPolynomial (ten (a v) (SatakeSystemBackground.cj b v))) L := by
    intro L hL s hs
    convert hL s hs using 2 with v
    dsimp only; rw [hcj v.1 v.2]
  obtain ⟨H, hH, hH0, h⟩ := (h3 k) f g S a b hf hg
  rcases h with ⟨u, hu, hL⟩ | ⟨hnu, hL⟩
  · refine ⟨H, u, 1, hH, hH0, ?_, Or.inl ⟨rfl, fun v hv => hu v hv⟩⟩
    simpa only [pow_one] using hE _ hL
  · refine ⟨H, 0, 0, hH, hH0, ?_, Or.inr ⟨rfl, fun hab => hnu ⟨0, fun v hv => ?_⟩⟩⟩
    · simpa only [pow_zero, div_one] using hE _ hL
    · rw [← hab v hv]; simp [qs]

theorem main : SatakeTheoryBasicProperties → St_G3 → St_ok0 := fun h h3 => ⟨h, satakeSystemTheory_G3 h h3⟩

end GeneralLinearForms.Proofs₂.NonvanishingCuspidalProperties
