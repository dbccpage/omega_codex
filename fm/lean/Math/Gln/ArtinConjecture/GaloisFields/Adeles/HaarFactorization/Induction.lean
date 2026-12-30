import Gln.ArtinConjecture.GaloisFields.Adeles.HaarFactorization.BaseCase
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical SimpleTraceFormula
noncomputable section
namespace ArtinGaloisProofs.GlobalFubiniFactorization
open ArtinGalois.PW ArtinGalois.AutomorphicAnalyticInputs
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
attribute [-instance] ArtinGalois.AdelicMeasuresSpectralDensities.instMeasurableSpaceGT
attribute [local instance] ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.instMMat

variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {N : ℕ}

theorem not_mem_T {v u : (places k).V} (h : u ≠ v) {w : RamanujanSelberg.Pl k} (hw : w = u.1 ∨ w = conjOf u.1) : w ∉ T v :=
  fun hT => pair_disj h hw (mem_T.1 hT)

theorem step_off (v : (places k).V) (E₀ : Finset (places k).V) (hv : v ∉ E₀)
    (F : (InfinitePlace k → Matrix (Fin N) (Fin N) ℂ) → ℂ) (f : (places k).V → RamanujanSelberg.G k N → ℂ)
    (hf0 : ∀ u ∈ E₀, ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.LocalAt u (f u)) :
    IsIndependentOfPlaces (T v) (fun y => F (fun w => ArtinGalois.SliceCentralCharacter.cI w y) * (∏ u ∈ E₀, f u y) *
      (ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.IntegralOffPlacesIndicator (insert v E₀) y : ℂ)) := by
  intro y y' hy hc
  have hF : (fun w => ArtinGalois.SliceCentralCharacter.cI w y) = (fun w => ArtinGalois.SliceCentralCharacter.cI w y') := funext hc
  have hP : ∏ u ∈ E₀, f u y = ∏ u ∈ E₀, f u y' := Finset.prod_congr rfl fun u hu => hf0 u hu y y'
      (hy u.1 (not_mem_T (ne_of_mem_of_not_mem hu hv) (Or.inl rfl)))
      (hy _ (not_mem_T (ne_of_mem_of_not_mem hu hv) (Or.inr rfl)))
  have key : ∀ w : RamanujanSelberg.Pl k, (∀ v' ∈ insert v E₀, w ≠ v'.1 ∧ w ≠ conjOf v'.1) → cpt w y = cpt w y' := fun w hw =>
    hy w fun hT => by
      rcases mem_T.1 hT with h | h
      · exact (hw v (Finset.mem_insert_self _ _)).1 h
      · exact (hw v (Finset.mem_insert_self _ _)).2 h
  have hK : (ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.IntegralOffPlacesIndicator (insert v E₀) y : ℂ) = ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.IntegralOffPlacesIndicator (insert v E₀) y' := by
    unfold ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.IntegralOffPlacesIndicator
    by_cases h1 : ∀ w : RamanujanSelberg.Pl k, (∀ v' ∈ insert v E₀, w ≠ v'.1 ∧ w ≠ conjOf v'.1) → cpt w y ∈ RamanujanSelberg.KO w N
    · rw [if_pos h1, if_pos (fun w hw => by rw [← key w hw]; exact h1 w hw)]
    · rw [if_neg h1, if_neg (fun H => h1 (fun w hw => by rw [key w hw]; exact H w hw))]
  show F _ * _ * _ = F _ * _ * _
  rw [hF, hP, hK]

theorem integralOffPlacesIndicator_insert_mul_indT (v : (places k).V) (E₀ : Finset (places k).V) (hv : v ∉ E₀) (y : RamanujanSelberg.G k N) :
    (ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.IntegralOffPlacesIndicator (insert v E₀) y : ℂ) * integralAtPlacesIndicator (T v) y = (ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.IntegralOffPlacesIndicator E₀ y : ℂ) := by
  have iff : (∀ w : RamanujanSelberg.Pl k, (∀ v' ∈ E₀, w ≠ v'.1 ∧ w ≠ conjOf v'.1) → cpt w y ∈ RamanujanSelberg.KO w N) ↔
      ((∀ w : RamanujanSelberg.Pl k, (∀ v' ∈ insert v E₀, w ≠ v'.1 ∧ w ≠ conjOf v'.1) → cpt w y ∈ RamanujanSelberg.KO w N) ∧
        ∀ w ∈ T v, cpt w y ∈ RamanujanSelberg.KO w N) := by
    constructor
    · intro H
      refine ⟨fun w hw => H w fun u hu => hw u (Finset.mem_insert_of_mem hu), fun w hT => H w fun u hu => ?_⟩
      have hne : u ≠ v := ne_of_mem_of_not_mem hu hv
      exact ⟨fun e => not_mem_T hne (Or.inl e) hT, fun e => not_mem_T hne (Or.inr e) hT⟩
    · rintro ⟨H1, H2⟩ w hw
      by_cases hT : w ∈ T v
      · exact H2 w hT
      · refine H1 w fun u hu => ?_
        rcases Finset.mem_insert.1 hu with rfl | hu
        · exact ⟨fun e => hT (by rw [e]; exact mem_placesAbove_self _), fun e => hT (by rw [e]; exact conjOf_mem_placesAbove _)⟩
        · exact hw u hu
  unfold ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.IntegralOffPlacesIndicator integralAtPlacesIndicator
  by_cases h1 : (∀ w : RamanujanSelberg.Pl k, (∀ v' ∈ insert v E₀, w ≠ v'.1 ∧ w ≠ conjOf v'.1) → cpt w y ∈ RamanujanSelberg.KO w N) <;>
  by_cases h2 : (∀ w ∈ T v, cpt w y ∈ RamanujanSelberg.KO w N)
  · rw [if_pos h1, if_pos h2, if_pos (iff.2 ⟨h1, h2⟩)]; simp
  · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 (iff.1 h).2)]; simp
  · rw [if_neg h1, if_pos h2, if_neg (fun h => h1 (iff.1 h).1)]; simp
  · rw [if_neg h1, if_neg h2, if_neg (fun h => h1 (iff.1 h).1)]; simp

theorem main (μ : Measure (RamanujanSelberg.G k N)) [μ.IsHaarMeasure] (κ : ℂ)
    (μI : Measure (InfinitePlace k → Matrix (Fin N) (Fin N) ℂ))
    (hb : ∀ F : (InfinitePlace k → Matrix (Fin N) (Fin N) ℂ) → ℂ,
      ∫ y, F (fun w => ArtinGalois.SliceCentralCharacter.cI w y) * indAll y ∂μ = κ * ∫ m, F m ∂μI)
    (E : Finset (places k).V) : ∀ (F : (InfinitePlace k → Matrix (Fin N) (Fin N) ℂ) → ℂ)
      (f : (places k).V → RamanujanSelberg.G k N → ℂ), (∀ v ∈ E, ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.LocalAt v (f v)) →
      ∫ y, F (fun w => ArtinGalois.SliceCentralCharacter.cI w y) * (∏ v ∈ E, f v y) * (ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.IntegralOffPlacesIndicator E y : ℂ) ∂μ =
        κ * (∫ m, F m ∂μI) * ∏ v ∈ E, ArtinGalois.AutomorphicHeckeAnalysis.ProductMeasureFubini.productMeasureIntegralAbovePlace (μW N) v (f v) := by
  induction E using Finset.induction_on with
  | empty =>
    intro F f _
    rw [Finset.prod_empty, mul_one, ← hb F]
    refine integral_congr_ae (.of_forall fun y => ?_)
    by_cases h : ∀ w, cpt w y ∈ RamanujanSelberg.KO w N
    · simp [ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.IntegralOffPlacesIndicator, indAll, h]
    · simp [ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.IntegralOffPlacesIndicator, indAll, h]
  | insert v E₀ hv ih =>
    intro F f hf
    have hf0 : ∀ u ∈ E₀, ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.LocalAt u (f u) := fun u hu => hf u (Finset.mem_insert_of_mem hu)
    have e1 : ∀ y, F (fun w => ArtinGalois.SliceCentralCharacter.cI w y) * (∏ u ∈ insert v E₀, f u y) *
        (ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.IntegralOffPlacesIndicator (insert v E₀) y : ℂ) =
        (F (fun w => ArtinGalois.SliceCentralCharacter.cI w y) * (∏ u ∈ E₀, f u y) * (ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.IntegralOffPlacesIndicator (insert v E₀) y : ℂ)) * f v y :=
      fun y => by rw [Finset.prod_insert hv]; ring
    have e2 : ∀ y, (F (fun w => ArtinGalois.SliceCentralCharacter.cI w y) * (∏ u ∈ E₀, f u y) * (ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.IntegralOffPlacesIndicator (insert v E₀) y : ℂ)) *
        integralAtPlacesIndicator (T v) y = F (fun w => ArtinGalois.SliceCentralCharacter.cI w y) * (∏ u ∈ E₀, f u y) * (ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.IntegralOffPlacesIndicator E₀ y : ℂ) :=
      fun y => by rw [mul_assoc, integralOffPlacesIndicator_insert_mul_indT v E₀ hv y]
    rw [integral_congr_ae (.of_forall e1),
      sp μ v _ (f v) (step_off v E₀ hv F f hf0) (hf v (Finset.mem_insert_self _ _)),
      integral_congr_ae (.of_forall e2), ih F f hf0, Finset.prod_insert hv]
    ring

end ArtinGaloisProofs.GlobalFubiniFactorization
