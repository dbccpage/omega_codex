import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.Statement
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.FunctionField03
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusUniqueness.LinearDisjointness

namespace PadicSections.G.LtL_X1_C3

open PadicSections.B

theorem clause3 {κ F K L : Type} [Field κ] [Field F] [Field K] [Field L] [Algebra κ F] [Algebra κ K]
    [Algebra K L] [Algebra F L] (hE : PadicSections.V.IsConstantFieldExtension κ F K L)
    (hc : ∀ c, algebraMap F L (algebraMap κ F c) = algebraMap K L (algebraMap κ K c))
    (s : F ≃+* F) (g : K ≃+* K)
    (hsg : ∀ c, ∃ c', s (algebraMap κ F c) = algebraMap κ F c' ∧ g (algebraMap κ K c) = algebraMap κ K c')
    (hon : ∀ c', ∃ c, g (algebraMap κ K c) = algebraMap κ K c') :
    ∃ s' : ConstantPreservingAut₃ K L, PadicSections.G.ArtinSchreierPicard.OnK s' g ∧ ∀ z, s'.σ (algebraMap F L z) = algebraMap F L (s z) := by
  classical
  have hs1 : ∀ a : κ, ∃ d : κ, s (algebraMap κ F d) = algebraMap κ F a := by
    intro a
    obtain ⟨d, hd⟩ := hon a
    obtain ⟨c', h1, h2⟩ := hsg d
    refine ⟨d, ?_⟩
    rw [h1]
    rw [hd] at h2
    rw [(algebraMap κ K).injective h2]
  have hli2 : ∀ (m : ℕ) (v : Fin m → F), LinearIndependent κ v →
      LinearIndependent K (fun i => ((algebraMap F L).comp (s : F →+* F)) (v i)) := by
    intro m v hv
    have hsv : LinearIndependent κ (fun i => s (v i)) := by
      rw [Fintype.linearIndependent_iff] at hv ⊢
      intro a ha i
      choose d hd using hs1
      have h0 : s (∑ j, algebraMap κ F (d (a j)) * v j) = 0 := by
        rw [map_sum]
        simp only [map_mul, hd]
        simpa [Algebra.smul_def] using ha
      have h1 : ∑ j, d (a j) • v j = 0 := by
        simpa [Algebra.smul_def] using (map_eq_zero_iff s s.injective).mp h0
      have h2 := hv _ h1 i
      have := hd (a i)
      rw [h2, map_zero, map_zero] at this
      exact (algebraMap κ F).injective (by rw [← this, map_zero])
    exact PadicSections.G.ConstantExtensionFunctionField₂.linearIndependent_constantFieldExtension hE _ hsv
  have hli1 : ∀ (m : ℕ) (v : Fin m → F), LinearIndependent κ v →
      LinearIndependent K (fun i => (algebraMap F L) (v i)) :=
    fun m v hv => PadicSections.G.ConstantExtensionFunctionField₂.linearIndependent_constantFieldExtension hE v hv
  have hc2 : ∀ c : κ, ((algebraMap F L).comp (s : F →+* F)) (algebraMap κ F c) =
      algebraMap K L (((g : K →+* K).comp (algebraMap κ K)) c) := by
    intro c
    obtain ⟨c', h1, h2⟩ := hsg c
    simp only [RingHom.comp_apply, RingHom.coe_coe]
    rw [h1, h2, hc]
  have htop2 : IntermediateField.adjoin K (Set.range ((algebraMap F L).comp (s : F →+* F))) = ⊤ := by
    have : Set.range ((algebraMap F L).comp (s : F →+* F)) = Set.range (algebraMap F L) := by
      ext y; constructor
      · rintro ⟨x, rfl⟩; exact ⟨s x, rfl⟩
      · rintro ⟨x, rfl⟩; exact ⟨s.symm x, by simp⟩
    rw [this]; exact hE.1
  obtain ⟨e, hea, hej⟩ := PadicSections.G.LinearDisjointnessClosedField.iso2 (algebraMap κ K) ((g : K →+* K).comp (algebraMap κ K))
    (algebraMap F L) ((algebraMap F L).comp (s : F →+* F)) hc hc2 hE.1 htop2 hli1 hli2 g (fun _ => rfl)
  refine ⟨⟨e, fun c => ⟨g c, hea c⟩, fun c => ⟨g.symm c, ?_⟩⟩, fun c => hea c, fun z => hej z⟩
  rw [RingEquiv.symm_apply_eq, hea, RingEquiv.apply_symm_apply]

end PadicSections.G.LtL_X1_C3
