import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.DataProperties

set_option autoImplicit false
open scoped Classical
open ArtinGalois.Data DworkFamily.St

noncomputable section
namespace ArtinGaloisProofs.b1_b21

theorem global_char (hB : LemmaB1_1) (F : Fld) (hF : FiniteDimensional ℚ F) (l : ℕ) (hl : l.Prime)
    (Z : Finset PlaceOfAlgebraicClosure) (χ : PlaceOfAlgebraicClosure → AbsGaloisRat → ZMod l)
    (hmax : ∀ v ∈ Z, ∀ P, v = .inl P → P.IsMaximal) (hd : ∀ v ∈ Z, ∀ v' ∈ Z, IsSamePlace F v v' → v = v')
    (hadd : ∀ v ∈ Z, ∀ a ∈ DecompositionGroupAt₂ F v, ∀ b ∈ DecompositionGroupAt₂ F v, χ v (a * b) = χ v a + χ v b)
    (hcont : ∀ v ∈ Z, ∃ F1 : Fld, FiniteDimensional ℚ F1 ∧ ∀ a ∈ DecompositionGroupAt₂ F v, ∀ h ∈ DecompositionGroupAt₂ F v ⊓ Gal F1,
      χ v (a * h) = χ v a) :
    ∃ ψ : AbsGaloisRat → ZMod l, (∀ a ∈ Gal F, ∀ b ∈ Gal F, ψ (a * b) = ψ a + ψ b) ∧
      (∃ F1 : Fld, FiniteDimensional ℚ F1 ∧ ∀ a ∈ Gal F, ∀ h ∈ Gal F ⊓ Gal F1, ψ (a * h) = ψ a) ∧
      ∀ v ∈ Z, ∀ g ∈ DecompositionGroupAt₂ F v, ψ g = χ v g := by
  have h1 := (hB F hF l hl 1 (fun _ => 1) (by intros; simp) ⟨F, hF, by intros; rfl⟩ (by
    have hne : (Gal F : Set AbsGaloisRat).Nonempty := ⟨1, (Gal F).one_mem⟩
    rw [Set.Nonempty.image_const hne]; simp)).1
  obtain ⟨c, hc, hcoh⟩ := h1 Z (fun v g _ => χ v g) hmax hd (by
    intro v hv
    refine ⟨?_, ?_⟩
    · intro a ha b hb; funext i; simp [Matrix.one_mulVec, hadd v hv a ha b hb]
    · obtain ⟨F1, hF1, h⟩ := hcont v hv
      exact ⟨F1, hF1, fun a ha g hg => by funext i; simp [h a ha g hg]⟩)
  refine ⟨fun g => c g 0, ?_, ?_, ?_⟩
  · intro a ha b hb
    have := hc.1 a ha b hb
    simp only [Matrix.one_mulVec] at this
    simp [this]
  · obtain ⟨F1, hF1, h⟩ := hc.2
    exact ⟨F1, hF1, fun a ha g hg => by simp [h a ha g hg]⟩
  · intro v hv g hg
    obtain ⟨m, hm⟩ := hcoh v hv
    have := congrFun (hm g hg) 0
    simp only [Matrix.one_mulVec, sub_self] at this
    simpa [sub_eq_zero] using this

end ArtinGaloisProofs.b1_b21
