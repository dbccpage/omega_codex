import Gln.ArtinConjecture.GaloisFields.TraceFormula.HybridData.SliceMeasureExistence
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
open NumberField MeasureTheory Matrix Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_l7n_exp7
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8
open ArtinGalois.AutomorphicHeckeAnalysis.SliceMeasureTransport


theorem slice_eq {k : Fld} [NumberField k] [IsCMField k] {r : ℕ} (Z : Fix k r) (j : ℕ)
    (hj : ∀ (Sg Sg' : Finset (RamanujanSelberg.Pl k)) (w : RamanujanSelberg.G k r → ℂ) (L : ℕ) (B : ℝ) (ν ν' : Measure (Dat k)) (d d' : Dat k → ℂ),
      Z.Unr Sg → Z.Unr Sg' → Z.InPoincareClosure Sg w → Z.InPoincareClosure Sg' w → 0 < L → Lev L w → 0 ≤ B → Z.Sob j B w →
      Z.IsWhittakerSpectralMeasure Sg w ν d → Z.IsWhittakerSpectralMeasure Sg' w ν' d' → ∀ (m : ℕ) (π : Fin m → Form k) (F : (Fin m → ℝ) → ℂ), Measurable F →
        (∃ B, ∀ t, ‖F t‖ ≤ B) → ∫ x, lift Sg π F x * d x ∂ν = ∫ x, lift Sg' π F x * d' x ∂ν')
    (w : RamanujanSelberg.G k r → ℂ) (hw : w = 0 ∨ ∃ (L : ℕ) (B : ℝ), 0 < L ∧ Lev L w ∧ Z.Sob j B w)
    (Sg Sg' : Finset (RamanujanSelberg.Pl k)) (ν ν' : Measure (Dat k)) (d d' : Dat k → ℂ)
    (h1 : Z.Unr Sg ∧ Z.InPoincareClosure Sg w ∧ Z.IsWhittakerSpectralMeasure Sg w ν d) (h2 : Z.Unr Sg' ∧ Z.InPoincareClosure Sg' w ∧ Z.IsWhittakerSpectralMeasure Sg' w ν' d')
    (m : ℕ) (π : Fin m → Form k) (F : (Fin m → ℝ) → ℂ) (hF : Measurable F) (hFb : ∃ B, ∀ t, ‖F t‖ ≤ B) :
    ∫ x, lift Sg π F x * d x ∂ν = ∫ x, lift Sg' π F x * d' x ∂ν' := by
  rcases hw with rfl | ⟨L, B, hL, hLev, hSob⟩
  · exact hj Sg Sg' 0 1 0 ν ν' d d' h1.1 h2.1 h1.2.1 h2.2.1 one_pos (lev_zero 1) le_rfl (sobolev_zero Z j) h1.2.2 h2.2.2 m π F hF hFb
  · exact hj Sg Sg' w L (max B 0) ν ν' d d' h1.1 h2.1 h1.2.1 h2.2.1 hL hLev (le_max_right _ _) (sobolev_max_zero Z hSob)
      h1.2.2 h2.2.2 m π F hF hFb
end ArtinGaloisProofs.a12_l7n_exp7

namespace ArtinGaloisProofs.a12_l7n_exp7
theorem tail_abs {ι : Type} (a : ι → ℂ) (f : ι → ℝ) (C : ℝ) (hC : 0 ≤ C) (hf0 : ∀ t, 0 ≤ f t) (hfs : Summable f)
    (hb : ∀ t, ‖a t‖ ≤ C * f t) (T₀ : Finset ι) (p : ι → Prop) (hp : ∀ t ∈ T₀, p t) {A A₁ : ℂ}
    (hA : HasSum a A) (hA₁ : HasSum (fun t : {t // p t} => a t.1) A₁) :
    ‖A₁ - A‖ ≤ C * ∑' t : {t // t ∉ T₀}, f t := by
  have h1 : HasSum ({t | p t}.indicator a) A₁ := (hasSum_subtype_iff_indicator (s := {t | p t})).1 hA₁
  have h2 : HasSum (fun t => a t - {t | p t}.indicator a t) (A - A₁) := hA.sub h1
  have hg : HasSum (({t | t ∉ T₀} : Set ι).indicator (fun t => C * f t)) (C * ∑' t : {t // t ∉ T₀}, f t) := by
    have := ((hfs.subtype {t | t ∉ T₀}).hasSum).mul_left C
    exact (hasSum_subtype_iff_indicator (s := {t | t ∉ T₀})).1 this
  have key := h2.norm_le_of_bounded hg (fun t => by
    by_cases hpt : p t
    · have : ({t | p t}.indicator a t) = a t := Set.indicator_of_mem (show t ∈ {t | p t} from hpt) a
      rw [this, sub_self, norm_zero]
      exact Set.indicator_nonneg (fun t _ => mul_nonneg hC (hf0 t)) t
    · have ht : t ∉ T₀ := fun h => hpt (hp t h)
      rw [Set.indicator_of_notMem (show t ∉ {t | p t} from hpt), sub_zero,
        Set.indicator_of_mem (show t ∈ {t | t ∉ T₀} from ht)]
      exact hb t)
  rw [norm_sub_rev]; exact key
end ArtinGaloisProofs.a12_l7n_exp7
