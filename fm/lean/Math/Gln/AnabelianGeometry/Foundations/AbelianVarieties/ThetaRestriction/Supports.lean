import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace RationalSupport

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem supp_pt (L : IntermediateField K Ω)
    (hPc : ∀ V : C.CurvePlace₂, ((∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L, σ c = c) → C.gp σ V = V) ↔ C.IsRationalPointOver L V) ∧
      ({W | ∃ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L, σ c = c) ∧ C.gp σ V = W}.Finite →
        ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L, σ c = c) → C.gp σ V = V))
    (X : C.Dv) (hX : ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L, σ c = c) → C.gs σ X = X) :
    ∀ W ∈ X.support, C.IsRationalPointOver L W := by
  intro W hW
  apply (hPc W).1.1
  apply (hPc W).2
  apply X.support.finite_toSet.subset
  rintro _ ⟨σ, hσ, rfl⟩
  rw [Finset.mem_coe, Finsupp.mem_support_iff]
  have h1 := B.HDiv.push_apply (C.lift σ) X W
  have h2 : B.HDiv.push (C.lift σ) X = X := hX σ hσ
  rw [h2] at h1
  change X (B.HPlace.push (C.lift σ) W) ≠ 0
  rw [h1]; exact Finsupp.mem_support_iff.1 hW

theorem pt_mono (L L' : IntermediateField K Ω) (hLL : L ≤ L')
    (hPv : ∀ (M : IntermediateField K Ω) (V : C.CurvePlace₂), C.IsRationalPointOver M V ↔ ∀ f ∈ C.F₀, f ∈ V.1 → C.vl V f ∈ M)
    (V : C.CurvePlace₂) (hV : C.IsRationalPointOver L V) : C.IsRationalPointOver L' V :=
  (hPv L' V).2 fun f hf hfV => hLL ((hPv L V).1 hV f hf hfV)

theorem frameSign_ne_zero (Φ : C.Frm) (Z : C.Dv) (V : C.CurvePlace₂) : Cv.sg Φ Z V ≠ 0 := by
  unfold Cv.sg; exact zpow_ne_zero _ (by norm_num)

theorem forall_mem_support_pnt (P : C.CurvePlace₂ → Prop) (W : C.CurvePlace₂) (hW : P W) : ∀ V ∈ (C.pnt W).support, P V := by
  intro V hV
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hV)]; exact hW

end RationalSupport

end PadicSections.G.ThetaVarieties
