import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Part08
import Gln.AnabelianGeometry.Foundations.Valuations.TransportOfStructure.Part02
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

section Gd
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  (M : GaussModel b F)

theorem gd_discTransport {e : F ≃+* F} (he : PreservesIntegralConstants b M.t e) (w : M.SpecialFibrePlace) (j : Fin M.n)
    (h : ∀ z, z ∈ M.V j ↔ e.symm z ∈ M.V w.1) (hw : M.Gd w) : M.Gd (DiscTransport M he w j h) := by
  refine ⟨fun w'' hS => ?_, ?_⟩
  · obtain ⟨j'', W''⟩ := w''
    obtain ⟨i'', hi''⟩ := exists_index_mem_V_iff_symm M (preservesIntegralConstants_symm he) j''
    have h'' : ∀ z, z ∈ M.V j'' ↔ e.symm z ∈ M.V i'' := fun z => by rw [hi'']; simp
    have hk' : ∀ c : κ, ∃ c' : κ, (ComponentResidueFieldEquiv M e i'' j'' h'').symm.symm (algebraMap κ _ c) =
        algebraMap κ _ c' := by
      intro c
      obtain ⟨x, rfl⟩ := b.ok.2.1 c
      obtain ⟨x', hx', hO⟩ := he.1 x.1
      exact ⟨b.r ⟨x', hO.1 x.2⟩, by simpa using componentResidueFieldEquiv_algebraMap_r M e i'' j'' h'' x ⟨x', hO.1 x.2⟩ hx'⟩
    let w3 : M.SpecialFibrePlace := ⟨i'', PadicSections.G.PlaceTransport (ComponentResidueFieldEquiv M e i'' j'' h'').symm hk' W''⟩
    have hS3 : M.SameChartValues w w3 := by
      intro a ha
      obtain ⟨c, h1, h2⟩ := hS (e a) (map_mem_It_ch_discTransport M he w j h a ha)
      obtain ⟨x, rfl⟩ := b.ok.2.1 c
      obtain ⟨x0, hx0, hO⟩ := he.2.1 x.1
      have hx0' : e (algebraMap Ω F x0) = algebraMap Ω F x.1 := by rw [← hx0]; simp
      refine ⟨b.r ⟨x0, hO.1 x.2⟩, ?_, ?_⟩
      · have hy : (ComponentResidueFieldEquiv M e w.1 j h).symm (algebraMap κ _ (b.r x)) =
            algebraMap κ _ (b.r ⟨x0, hO.1 x.2⟩) := by
          rw [RingEquiv.symm_apply_eq]
          exact (componentResidueFieldEquiv_algebraMap_r M e w.1 j h ⟨x0, hO.1 x.2⟩ x hx0').symm
        have e1 : M.red j (e a) = ComponentResidueFieldEquiv M e w.1 j h (M.red w.1 a) := red_map_eq_componentResidueFieldEquiv M e w.1 j h a
        have h1' : ArtinSchreierPicard.Val (DiscTransport M he w j h).2 (ComponentResidueFieldEquiv M e w.1 j h (M.red w.1 a)) (b.r x) := by
          rw [← e1]; exact h1
        have key := PadicSections.G.LtL_Tr_val (ComponentResidueFieldEquiv M e w.1 j h).symm (DiscTransport M he w j h).2.1 w.2.1
          (fun z => by
            rw [RingEquiv.symm_symm]
            exact Iff.symm ((PadicSections.G.placeTransport_mem (ComponentResidueFieldEquiv M e w.1 j h)
              (exists_componentResidueFieldEquiv_symm_algebraMap M he w.1 j h) w.2 _).trans (by rw [RingEquiv.symm_apply_apply])))
          _ (b.r x) (b.r ⟨x0, hO.1 x.2⟩) hy h1'
        simp only [RingEquiv.symm_apply_apply] at key
        exact key
      · have hy : (ComponentResidueFieldEquiv M e i'' j'' h'').symm (algebraMap κ _ (b.r x)) =
            algebraMap κ _ (b.r ⟨x0, hO.1 x.2⟩) := by
          rw [RingEquiv.symm_apply_eq]
          exact (componentResidueFieldEquiv_algebraMap_r M e i'' j'' h'' ⟨x0, hO.1 x.2⟩ x hx0').symm
        have e2 : M.red j'' (e a) = ComponentResidueFieldEquiv M e i'' j'' h'' (M.red i'' a) := red_map_eq_componentResidueFieldEquiv M e i'' j'' h'' a
        have h2' : ArtinSchreierPicard.Val W'' (ComponentResidueFieldEquiv M e i'' j'' h'' (M.red i'' a)) (b.r x) := by
          rw [← e2]; exact h2
        have key := PadicSections.G.LtL_Tr_val (ComponentResidueFieldEquiv M e i'' j'' h'').symm W''.1 w3.2.1
          (fun z => Iff.rfl) _ (b.r x) (b.r ⟨x0, hO.1 x.2⟩) hy h2'
        simp only [RingEquiv.symm_apply_apply] at key
        exact key
    have h3 : w3 = w := hw.1 w3 hS3
    have key : ∀ (v : M.SpecialFibrePlace) (hv : v = w) (jj : Fin M.n) (hj : ∀ z, z ∈ M.V jj ↔ e.symm z ∈ M.V v.1),
        DiscTransport M he v jj hj = DiscTransport M he w j h := by
      intro v hv
      subst hv
      intro jj hj
      have : jj = j := M.ff.2.2.1 (by ext z; exact (hj z).trans (h z).symm)
      subst this
      rfl
    have h4 : (⟨j'', W''⟩ : M.SpecialFibrePlace) = DiscTransport M he w3 j'' h'' := by
      refine Sigma.ext rfl (heq_of_eq ?_)
      apply Subtype.ext
      ext z
      show z ∈ W''.1 ↔ (ComponentResidueFieldEquiv M e i'' j'' h'').symm.symm ((ComponentResidueFieldEquiv M e i'' j'' h'').symm z) ∈ W''.1
      simp
    rw [h4]
    exact key w3 h3 j'' h''
  · obtain ⟨a, ha, hu⟩ := hw.2
    refine ⟨e a, map_mem_It_ch_discTransport M he w j h a ha, ?_⟩
    have e1 : M.red j (e a) = ComponentResidueFieldEquiv M e w.1 j h (M.red w.1 a) := red_map_eq_componentResidueFieldEquiv M e w.1 j h a
    show IsUnif (DiscTransport M he w j h).2 (M.red j (e a))
    rw [e1]
    exact PadicSections.G.LtL_Tr_unif (ComponentResidueFieldEquiv M e w.1 j h) w.2.1 (DiscTransport M he w j h).2.1
      (fun z => Iff.rfl) _ hu

end Gd
end PadicSections.G.LocalCurveModels
