import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Part08
import Gln.AnabelianGeometry.Foundations.Valuations.TransportOfStructure.DiscTransport
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

section Ov
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  (M : GaussModel b F)

theorem ov_push_discTransport (s : ConstantPreservingAut₃ Ω F) (he : PreservesIntegralConstants b M.t s.σ) (w : M.SpecialFibrePlace) (j : Fin M.n)
    (h : ∀ z, z ∈ M.V j ↔ s.σ.symm z ∈ M.V w.1) (Q : HPlace Ω F) (hQ : M.PlaceReducesTo₂ Q w) :
    M.PlaceReducesTo₂ (HPlace.push s Q) (DiscTransport M he w j h) := by
  intro a ha
  have ha0 := symm_mem_It_ch_of_discTransport M he w j h a ha
  obtain ⟨c, hQc, hwc⟩ := hQ _ ha0
  obtain ⟨c', hc', hO⟩ := he.1 c.1
  refine ⟨⟨c', hO.1 c.2⟩, ?_, ?_⟩
  · have := PadicSections.G.LtL_Tr_val s.σ Q.1 (HPlace.push s Q).1 (fun z => Iff.rfl) (s.σ.symm a) c.1 c' hc' hQc
    simp only [RingEquiv.apply_symm_apply] at this
    exact this
  · have e1 : M.red j a =
        ComponentResidueFieldEquiv M s.σ w.1 j h (M.red w.1 (s.σ.symm a)) := by
      have := red_map_eq_componentResidueFieldEquiv M s.σ w.1 j h (s.σ.symm a)
      simpa using this
    have key := PadicSections.G.LtL_Tr_val (ComponentResidueFieldEquiv M s.σ w.1 j h) w.2.1 (DiscTransport M he w j h).2.1
      (fun z => Iff.rfl) _ (b.r c) (b.r ⟨c', hO.1 c.2⟩)
      (componentResidueFieldEquiv_algebraMap_r M s.σ w.1 j h c ⟨c', hO.1 c.2⟩ hc') hwc
    rw [← e1] at key
    exact key

theorem push_df (s : ConstantPreservingAut₃ Ω F) (Q Q' : HPlace Ω F) :
    Pic.push s (df Q Q') = df (HPlace.push s Q) (HPlace.push s Q') := by
  change (QuotientAddGroup.mk (HDiv.push s (Finsupp.single Q 1 - Finsupp.single Q' 1)) : Pic Ω F) = _
  rw [map_sub]
  simp [df, HDiv.push, Finsupp.mapDomain_single]

end Ov
end PadicSections.G.LocalCurveModels
