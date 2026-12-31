import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPointsOfDiscs.Statement
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

namespace GaussValuationTranscendence
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem transcendental_of_Gs₂ (hF : IsFunField Ω F) {x : F} {V : ValuationSubring F} (h : LiesOverGaussPoint₂ b x V) : Transcendental Ω x := by
  intro halg
  obtain ⟨c, rfl⟩ := hF.2.2 x halg
  have hx : algebraMap Ω F c ∈ V := by
    have h1 := h.2 0 b.O.zero_mem
    rw [map_zero, sub_zero] at h1
    exact (V.valuation_le_one_iff _).1 h1.le
  have hc := (h.1 c).1 hx
  have := h.2 c hc
  rw [sub_self, map_zero] at this
  exact zero_ne_one this

theorem fin (hA : PlaceLiesOverDiscGaussPoint) (hB : ExistsFunctionAddingDisc) (k : FinitePadicSubfield l) (t : F) (hF : IsFunField Ω F) (ht : Transcendental Ω t) :
    ∀ T : Finset (ValuationSubring F), (∀ V ∈ T, ∃ u, LiesOverGaussPoint₂ b u V) →
      ∃ t' ∈ Subfield.closure (insert t (algebraMap Ω F '' {c | b.j c ∈ k.1})), Transcendental Ω t' ∧
        ∀ V ∈ T, LiesOverGaussPoint₂ b t' V := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨t, Subfield.subset_closure (Set.mem_insert _ _), ht, by simp⟩
  | insert V T hVT ih =>
    intro hG
    obtain ⟨f, hfG, hfT, hfS⟩ := ih (fun W hW => hG W (Finset.mem_insert_of_mem hW))
    obtain ⟨u, hu⟩ := hG V (Finset.mem_insert_self V T)
    obtain ⟨c, r, hr, hV⟩ := hA l Ω κ F b f u V hF hfT hu
    obtain ⟨g, hgC, hgW, hgV⟩ := hB l Ω κ F b k f c r V hF hfT hr hV
    refine ⟨g, ?_, transcendental_of_Gs₂ hF hgV, ?_⟩
    · have hle : Subfield.closure (insert f (algebraMap Ω F '' {c | b.j c ∈ k.1})) ≤
          Subfield.closure (insert t (algebraMap Ω F '' {c | b.j c ∈ k.1})) := by
        rw [Subfield.closure_le]
        rintro z (rfl | hz)
        · exact hfG
        · exact Subfield.subset_closure (Set.mem_insert_of_mem _ hz)
      exact hle hgC
    · intro W hW
      rcases Finset.mem_insert.1 hW with rfl | hW
      · exact hgV
      · exact hgW W (hfS W hW)

end GaussValuationTranscendence

theorem gaussPointsOfDiscs_of_disc_of_addingDisc (hA : PlaceLiesOverDiscGaussPoint) (hB : ExistsFunctionAddingDisc) : M5 := by
  intro l _ Ω κ F _ _ _ _ b k t S hF ht hS hG
  obtain ⟨T, rfl⟩ := hS.exists_finset_coe
  obtain ⟨t', h1, h2, h3⟩ := GaussValuationTranscendence.fin hA hB k t hF ht T (fun V hV => hG V hV)
  exact ⟨t', h1, h2, fun V hV => h3 V hV⟩

end PadicSections.G.LocalCurveModels
