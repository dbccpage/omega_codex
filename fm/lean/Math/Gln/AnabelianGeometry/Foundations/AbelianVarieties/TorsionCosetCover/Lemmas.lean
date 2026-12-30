import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionCosetCover.Statement
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionDensity.TrivialSpecialization
import Gln.AnabelianGeometry.Foundations.Assembly.ThetaFunctions.Products

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem torsionCosetCover_first_lemma : BoA := by
  intro p K k Ω _ _ _ _ _ _ _ h T hT σ X
  show ZarhinThetaJacobians.cl T (σ • Quotient.out (ZarhinThetaJacobians.cl T X)) = ZarhinThetaJacobians.cl T (σ • X)
  have h1 : Quotient.out (ZarhinThetaJacobians.cl T X) - X ∈ T.Λ :=
    (QuotientAddGroup.eq_iff_sub_mem).1 (Quotient.out_eq (ZarhinThetaJacobians.cl T X))
  have h2 := (hT.o4 σ).1 _ h1
  rw [smul_sub] at h2
  exact (QuotientAddGroup.eq_iff_sub_mem).2 h2

theorem torsionCosetCover_second_lemma : BoB := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT x
  obtain ⟨L, hL, hfx⟩ := hT.o5h x
  refine ⟨PadicSections.G.TrivialSpecialisation.trivialSpecialisation₂, PadicSections.G.TrivialSpecialisation.ov_trivialSpecialisation _, ?_⟩
  rw [(hT.o6a L hL x hfx).2 _ (PadicSections.G.TrivialSpecialisation.ov_trivialSpecialisation L)]

theorem torsionCosetCover_third_lemma : BoC := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT m hm X hX
  have hCl : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (PadicSections.G.Products₂.c0 p K k Ω hp hU).1
  have hbot : T.fl (m • X) = ⊥ := hT.o5c _ hX
  intro a ha
  have hsep := hT.o12 m hm X a ha
  rw [hbot] at hsep
  have hi0 : IsIntegral (⊥ : IntermediateField K Ω) a := hsep.isIntegral
  have hI : Algebra.IsIntegral K (⊥ : IntermediateField K Ω) := inferInstance
  have hi : IsIntegral K a := isIntegral_trans (R := K) a hi0
  exact PadicSections.G.BaseAlgebraicClosureImage.mem_of_int (k0 K k Ω) hCl.1 hi.tower_top

theorem torsionCosetCover_fifth_lemma : BoE := by
  intro p K k Ω _ _ _ _ _ _ _ h T hT F
  refine ⟨⨆ q : F, T.fl (Quotient.out q.1), IntermediateField.fg_iSup fun q => hT.o5a _, ?_⟩
  intro σ hσ q hq
  have hfix : ∀ a ∈ T.fl (Quotient.out q), σ a = a := fun a ha =>
    hσ a ((le_iSup (fun q : F => T.fl (Quotient.out q.1)) ⟨q, hq⟩) ha)
  have h1 := hT.o5e _ σ hfix
  show ZarhinThetaJacobians.cl T (σ • Quotient.out q) = q
  have h2 : ZarhinThetaJacobians.cl T (σ • Quotient.out q) = ZarhinThetaJacobians.cl T (Quotient.out q) :=
    (QuotientAddGroup.eq_iff_sub_mem).2 h1
  rw [h2]
  exact Quotient.out_eq q

theorem torsionCosetCover_seventh_lemma : BoG := by
  intro K k Ω _ _ _ _ _ _ _ T A B hA hB
  obtain ⟨𝓕, h𝓕, rfl⟩ := hA
  obtain ⟨𝓕', h𝓕', rfl⟩ := hB
  refine ⟨𝓕 ∪ 𝓕', fun f hf => ?_, ?_⟩
  · rcases hf with hf | hf
    · exact h𝓕 f hf
    · exact h𝓕' f hf
  · ext y
    simp only [Set.mem_inter_iff, Set.mem_union]
    constructor
    · rintro ⟨h1, h2⟩ f (hf | hf)
      · exact h1 f hf
      · exact h2 f hf
    · intro h
      exact ⟨fun f hf => h f (Or.inl hf), fun f hf => h f (Or.inr hf)⟩

end PadicSections.G.Mv
