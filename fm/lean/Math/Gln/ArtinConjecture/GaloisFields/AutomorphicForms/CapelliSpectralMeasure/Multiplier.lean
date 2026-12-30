import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CapelliSpectralMeasure.Basic
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CapelliSmoothing
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements

def mA {k : Type} [Field k] [NumberField k] (e : Dat k → ℂ) (A : ℝ) (x : Dat k) : ℂ :=
  -(e x) * Set.indicator {y | ‖e y‖ ≤ A} (fun _ => (1 : ℂ)) x

lemma BM_mA_of_measurable {k : Type} [Field k] [NumberField k] {e : Dat k → ℂ} (he : Measurable e) (A : ℝ) : IsBoundedMeasurable₃ (mA e A) := by
  refine ⟨he.neg.mul (measurable_const.indicator (measurableSet_le he.norm measurable_const)), max A 0, fun x => ?_⟩
  unfold mA
  by_cases h : ‖e x‖ ≤ A
  · simp [h]
  · simp [Set.indicator_of_notMem (show x ∉ {y | ‖e y‖ ≤ A} from h)]

lemma key_step {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {r : ℕ} (Z : Fix k r) (hr : 0 < r)
    (hKey : Key) (hAF3 : EigenfunctionInfiniteCenterAlt) (hComp : Comp) (Sg : Finset (RamanujanSelberg.Pl k)) (p : InfinitePlace k) (cj : Bool) (u : ℂ)
    (e : Dat k → ℂ) (he : Measurable e)
    (hprod : ∀ S x, IsDatumOfIsobaricSum Sg r S x → e x = ∏ i, ((formInfinitesimalCharacter (S.f i) (if cj then ComplexEmbedding.conjugate p.embedding
      else p.embedding)).map (u - ·)).prod)
    (F : Dat k → ℂ) (hF : IsBoundedMeasurable₃ F) (A : ℝ) (hFA : ∀ x, F x ≠ 0 → (∃ S, IsDatumOfIsobaricSum Sg r S x) ∧ ‖e x‖ ≤ A)
    (α β : RamanujanSelberg.G k r → ℂ) (hα : IsAdelicTestFunction₂ Sg α) (hβ : IsAdelicTestFunction₂ Sg β) (j₃ : ℕ)
    (hb : ∀ f, HasContinuousRightDerivatives j₃ f → Continuous (cap p cj u f) ∧ Z.R β f = Z.R α (cap p cj u f))
    (w w' : RamanujanSelberg.G k r → ℂ) (hw : Z.L2 Sg w) (hw' : Z.L2 Sg w') (hcw : HasContinuousRightDerivatives j₃ w) (ν₀ ν₁ : Measure (Dat k)) (d₀ d₁ : Dat k → ℂ)
    (h0 : Z.IsMixedSpectralMeasure Sg (Z.R α (cap p cj u w)) w' ν₀ d₀) (h1 : Z.IsMixedSpectralMeasure Sg (Z.R α w) w' ν₁ d₁) :
    ∫ x, F x * d₀ x ∂ν₀ = ∫ x, F x * e x * d₁ x ∂ν₁ := by
  have hKA := hKey k r Z hr Sg 2 ![fun _ => 1, mA e A] ![β, α] F hF (by
      intro i; fin_cases i
      · exact ⟨⟨measurable_const, 1, fun _ => by simp⟩, hβ⟩
      · exact ⟨BM_mA_of_measurable he A, hα⟩) (by
      intro x hx f τ hf hE hf0 hN
      obtain ⟨⟨S, hS⟩, hxA⟩ := hFA x hx
      have hm : mA e A x = -(e x) := by
        unfold mA; simp [Set.indicator_of_mem (show x ∈ {y | ‖e y‖ ≤ A} from hxA)]
      have hcf : HasContinuousRightDerivatives j₃ f := Cr_of_Smo hf.1
      have hfc : Continuous f := continuous_of_Smo hf.1
      obtain ⟨hΩc, hΩ⟩ := hb f hcf
      obtain ⟨δ, hδ, hδe⟩ := hComp k r Z hr Sg α β α (star (-(e x))) hα hβ hα
      have hφ : Continuous (cap p cj u f - e x • f) := hΩc.sub (hfc.const_smul _)
      have hin : (∑ i, (![fun _ => 1, mA e A] : Fin 2 → Dat k → ℂ) i x • Z.R ((![β, α] : Fin 2 → RamanujanSelberg.G k r → ℂ) i) f) =
          Z.R α (cap p cj u f - e x • f) := by
        rw [R_lin Z hα hΩc hfc (e x), ← hΩ, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, one_smul, hm, neg_smul, sub_eq_add_neg]
      rw [hin, Fin.sum_univ_two] at hN
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, star_one, one_smul, hm] at hN
      rw [hδe _ hφ, hprod S x hS] at hN
      exact hAF3 k r Z hr Sg x S f δ p cj u τ hf hE hf0 hS hδ hN)
    w w' ![ν₀, ν₁] ![d₀, d₁] hw hw' (by
      intro i; fin_cases i
      · simpa [(hb w hcw).2] using h0
      · simpa using h1)
  rw [Fin.sum_univ_two] at hKA
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at hKA
  have hpt : (fun x => F x * mA e A x * d₁ x) = fun x => -(F x * e x * d₁ x) := by
    funext x
    by_cases hx : F x = 0
    · simp [hx]
    · have hm : mA e A x = -(e x) := by
        unfold mA; simp [Set.indicator_of_mem (show x ∈ {y | ‖e y‖ ≤ A} from (hFA x hx).2)]
      rw [hm]; ring
  rw [hpt, integral_neg] at hKA
  linear_combination hKA

end ArtinGaloisProofs.CapelliSmoothing
