import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CappedGroup.Restriction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Statement

namespace AbsoluteGrothendieck.CrossedProductTowers.GM
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
variable {H1 H' : Subgroup (padicInertiaSubgroup p)} (h : H' ≤ H1) (ρ : H1 →* MulAut F)

theorem marked_hypotheses_restrict_open_subgroup_atEveryPrime (hH' : IsOpen (H' : Set (padicInertiaSubgroup p))) {g n : ℕ} {α β : Fin g → F} {x : Fin n → F}
    (hyp : MarkedGaloisHypothesesAtEveryPrime p H1 F ρ α β x) : MarkedGaloisHypothesesAtEveryPrime p H' F (ρ.comp (Subgroup.inclusion h)) α β x := by
  obtain ⟨⟨hp2, _, hP, hF, hA, hG⟩, hM, hMk⟩ := hyp
  refine ⟨⟨hp2, hH', hP, hF, ?_, ?_⟩, hM, ?_⟩
  · have hi : Continuous fun q : H' × F => ((Subgroup.inclusion h q.1, q.2) : H1 × F) :=
      ((Continuous.subtype_mk (continuous_subtype_val.comp continuous_fst) _)).prodMk continuous_snd
    exact hA.comp hi
  · intro U hU
    obtain ⟨H, hHo, _, hK, hφ⟩ := hG U hU
    refine ⟨H ⊓ H', hHo.inter hH', inf_le_right, fun σ hσ u => hK _ hσ.1 u, fun φ hφh => ?_⟩
    obtain ⟨n, c, ψ, k, hψ, hsum⟩ := hφ φ hφh
    refine ⟨n, c, ψ, k, fun i => ?_, hsum⟩
    refine ⟨(hψ i).1, fun σ hσ u hu => (hψ i).2 (Subgroup.inclusion h σ) hσ.1 u hu⟩
  · intro c
    obtain ⟨e, hec, he1, heσ⟩ := hMk c
    exact ⟨e, hec, he1, fun σ => heσ (Subgroup.inclusion h σ)⟩

end

end AbsoluteGrothendieck.CrossedProductTowers.GM
