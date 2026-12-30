import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.UniformPureSystems
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_l7n
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.L8

section mix
variable {k : Fld} [NumberField k] [IsCMField k] {g : GlobalChoices k} {n : ℕ}

theorem mix_self (P : Finset (places k).V) (D : FiniteLocalData g n) : FiniteLocalData.mix P D D = D := by
  cases D; simp [FiniteLocalData.mix]

theorem mix_empty (D D' : FiniteLocalData g n) : FiniteLocalData.mix ∅ D' D = D := by
  cases D; simp [FiniteLocalData.mix]

theorem admissible_mix (P : Finset (places k).V) (D D' : FiniteLocalData g n) (h : D.IsAdmissibleLocalData₂) (h' : D'.IsAdmissibleLocalData₂) : (FiniteLocalData.mix P D' D).IsAdmissibleLocalData₂ := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [h1, h1'] with v hv hv'
    by_cases hP : v ∈ P
    · simpa [FiniteLocalData.mix, hP] using hv'
    · simpa [FiniteLocalData.mix, hP] using hv
  · intro v hs
    by_cases hP : v ∈ P
    · have he : (FiniteLocalData.mix P D' D).Φs v hs = D'.Φs v hs := by simp [FiniteLocalData.mix, hP]
      rw [he]; exact h2' v hs
    · have he : (FiniteLocalData.mix P D' D).Φs v hs = D.Φs v hs := by simp [FiniteLocalData.mix, hP]
      rw [he]; exact h2 v hs
  · intro v hs
    by_cases hP : v ∈ P
    · have he : (FiniteLocalData.mix P D' D).Φi v hs = D'.Φi v hs := by simp [FiniteLocalData.mix, hP]
      rw [he]; exact h3' v hs
    · have he : (FiniteLocalData.mix P D' D).Φi v hs = D.Φi v hs := by simp [FiniteLocalData.mix, hP]
      rw [he]; exact h3 v hs

theorem at_symm (D D' : FiniteLocalData g n) (v : (places k).V) (h : D.AgreeAtPlace₂ D' v) : D'.AgreeAtPlace₂ D v :=
  ⟨fun hs => (h.1 hs).symm, fun hs => (h.2 hs).symm⟩

theorem at_mix_ne (Q : Finset (places k).V) (D D' : FiniteLocalData g n) (v w : (places k).V) (hw : w ≠ v) :
    (FiniteLocalData.mix Q D' D).AgreeAtPlace₂ (FiniteLocalData.mix (insert v Q) D' D) w := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> simp [FiniteLocalData.mix, Finset.mem_insert, hw]

theorem at_mix_in (Q : Finset (places k).V) (D D' : FiniteLocalData g n) (v : (places k).V) (hv : v ∈ Q) :
    (FiniteLocalData.mix Q D' D).AgreeAtPlace₂ D' v := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> simp [FiniteLocalData.mix, hv]

theorem at_mix_out (Q : Finset (places k).V) (D D' : FiniteLocalData g n) (v : (places k).V) (hv : v ∉ Q) :
    (FiniteLocalData.mix Q D' D).AgreeAtPlace₂ D v := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> simp [FiniteLocalData.mix, hv]

theorem good_mix (Good : (places k).V → FiniteLocalData g n → Prop)
    (hLocalGLSubgroup : ∀ v (E E' : FiniteLocalData g n), E.AgreeAtPlace₂ E' v → Good v E → Good v E')
    (D D' : FiniteLocalData g n) (hGD : ∀ v, Good v D) (hGD' : ∀ v, Good v D') (Q : Finset (places k).V) (v : (places k).V) :
    Good v (FiniteLocalData.mix Q D' D) := by
  by_cases hv : v ∈ Q
  · exact hLocalGLSubgroup v D' _ (at_symm _ _ v (at_mix_in Q D D' v hv)) (hGD' v)
  · exact hLocalGLSubgroup v D _ (at_symm _ _ v (at_mix_out Q D D' v hv)) (hGD v)
end mix

section chain
variable {k : Fld} [NumberField k] [IsCMField k] {g : GlobalChoices k} {n : ℕ} {m : ℕ} (π : Fin m → Form k)
  (Lam : FiniteLocalData g n → ConfigurationMeasure k → Prop) (mv : (places k).V → FiniteLocalData g n → (Fin m → ℝ) → ℂ) (P : Finset (places k).V)
  (D D' : FiniteLocalData g n) (Good : (places k).V → FiniteLocalData g n → Prop)

theorem chain (hloc : ∀ v (E E' : FiniteLocalData g n), E.AgreeAtPlace₂ E' v → mv v E = mv v E')
    (hLocalGLSubgroup : ∀ v (E E' : FiniteLocalData g n), E.AgreeAtPlace₂ E' v → Good v E → Good v E')
    (hGD : ∀ v, Good v D) (hGD' : ∀ v, Good v D')
    (hcD : ∀ v, Continuous (mv v D)) (hcD' : ∀ v, Continuous (mv v D'))
    (hone : ∀ v (E E' : FiniteLocalData g n), v ∈ P → E.IsAdmissibleLocalData₂ → E'.IsAdmissibleLocalData₂ → (∀ w ≠ v, E.AgreeAtPlace₂ E' w) → Good v E → Good v E' →
      ∀ Λ Λ' : ConfigurationMeasure k, Lam E Λ → Lam E' Λ' →
      ∀ F : (Fin m → ℝ) → ℂ, Continuous F → HasCompactSupport F →
        ∫ t, F t * mv v E' t * Λ.d π t ∂Λ.ν π = ∫ t, F t * mv v E t * Λ'.d π t ∂Λ'.ν π)
    (htriv0 : ∀ Λ Λ' : ConfigurationMeasure k, Lam D Λ → Lam D Λ' → ∀ F : (Fin m → ℝ) → ℂ, Measurable F → (∃ B, ∀ t, ‖F t‖ ≤ B) →
        ∫ t, F t * Λ.d π t ∂Λ.ν π = ∫ t, F t * Λ'.d π t ∂Λ'.ν π)
    (hex : ∀ Q : Finset (places k).V, ∃ Λ, Lam (FiniteLocalData.mix Q D' D) Λ) (hD : D.IsAdmissibleLocalData₂) (hD' : D'.IsAdmissibleLocalData₂)
    (ΛD : ConfigurationMeasure k) (hΛD : Lam D ΛD) :
    ∀ Q : Finset (places k).V, Q ⊆ P → ∀ Λh : ConfigurationMeasure k, Lam (FiniteLocalData.mix Q D' D) Λh →
      ∀ F : (Fin m → ℝ) → ℂ, Continuous F → HasCompactSupport F →
        ∫ t, F t * (∏ v ∈ Q, mv v D' t) * ΛD.d π t ∂ΛD.ν π = ∫ t, F t * (∏ v ∈ Q, mv v D t) * Λh.d π t ∂Λh.ν π := by
  intro Q
  induction Q using Finset.induction_on with
  | empty =>
    intro _ Λh hΛh F hF hFc
    simp only [Finset.prod_empty, mul_one]
    rw [mix_empty] at hΛh
    exact htriv0 ΛD Λh hΛD hΛh F hF.measurable
      (hF.bounded_above_of_compact_support hFc)
  | insert v Q hv ih =>
    intro hQ Λh hΛh F hF hFc
    have hvP : v ∈ P := hQ (Finset.mem_insert_self v Q)
    have hQP : Q ⊆ P := (Finset.subset_insert v Q).trans hQ
    obtain ⟨Λ1, hΛ1⟩ := hex Q
    have e1 := ih hQP Λ1 hΛ1 (fun t => F t * mv v D' t) (hF.mul (hcD' v)) hFc.mul_right
    have e2 := hone v (FiniteLocalData.mix Q D' D) (FiniteLocalData.mix (insert v Q) D' D) hvP (admissible_mix _ _ _ hD hD') (admissible_mix _ _ _ hD hD')
      (fun w hw => at_mix_ne Q D D' v w hw) (good_mix Good hLocalGLSubgroup D D' hGD hGD' Q v)
      (good_mix Good hLocalGLSubgroup D D' hGD hGD' (insert v Q) v) Λ1 Λh hΛ1 hΛh (fun t => F t * ∏ w ∈ Q, mv w D t)
      (hF.mul (continuous_finsetProd _ fun w _ => hcD w)) hFc.mul_right
    rw [hloc v (FiniteLocalData.mix (insert v Q) D' D) D' (at_mix_in _ D D' v (Finset.mem_insert_self v Q)),
      hloc v (FiniteLocalData.mix Q D' D) D (at_mix_out Q D D' v hv)] at e2
    simp only [Finset.prod_insert hv]
    calc ∫ t, F t * (mv v D' t * ∏ w ∈ Q, mv w D' t) * ΛD.d π t ∂ΛD.ν π
        = ∫ t, F t * mv v D' t * (∏ w ∈ Q, mv w D' t) * ΛD.d π t ∂ΛD.ν π := by congr 1; funext t; ring
      _ = ∫ t, F t * mv v D' t * (∏ w ∈ Q, mv w D t) * Λ1.d π t ∂Λ1.ν π := e1
      _ = ∫ t, F t * (∏ w ∈ Q, mv w D t) * mv v D' t * Λ1.d π t ∂Λ1.ν π := by congr 1; funext t; ring
      _ = ∫ t, F t * (∏ w ∈ Q, mv w D t) * mv v D t * Λh.d π t ∂Λh.ν π := e2
      _ = ∫ t, F t * (mv v D t * ∏ w ∈ Q, mv w D t) * Λh.d π t ∂Λh.ν π := by congr 1; funext t; ring

theorem fin_id (hloc : ∀ v (E E' : FiniteLocalData g n), E.AgreeAtPlace₂ E' v → mv v E = mv v E')
    (hLocalGLSubgroup : ∀ v (E E' : FiniteLocalData g n), E.AgreeAtPlace₂ E' v → Good v E → Good v E')
    (hGD : ∀ v, Good v D) (hGD' : ∀ v, Good v D')
    (hcD : ∀ v, Continuous (mv v D)) (hcD' : ∀ v, Continuous (mv v D'))
    (hone : ∀ v (E E' : FiniteLocalData g n), v ∈ P → E.IsAdmissibleLocalData₂ → E'.IsAdmissibleLocalData₂ → (∀ w ≠ v, E.AgreeAtPlace₂ E' w) → Good v E → Good v E' →
      ∀ Λ Λ' : ConfigurationMeasure k, Lam E Λ → Lam E' Λ' →
      ∀ F : (Fin m → ℝ) → ℂ, Continuous F → HasCompactSupport F →
        ∫ t, F t * mv v E' t * Λ.d π t ∂Λ.ν π = ∫ t, F t * mv v E t * Λ'.d π t ∂Λ'.ν π)
    (htriv0 : ∀ Λ Λ' : ConfigurationMeasure k, Lam D Λ → Lam D Λ' → ∀ F : (Fin m → ℝ) → ℂ, Measurable F → (∃ B, ∀ t, ‖F t‖ ≤ B) →
        ∫ t, F t * Λ.d π t ∂Λ.ν π = ∫ t, F t * Λ'.d π t ∂Λ'.ν π)
    (htop : ∀ Λ Λ' : ConfigurationMeasure k, Lam (FiniteLocalData.mix P D' D) Λ → Lam D' Λ' → ∀ F : (Fin m → ℝ) → ℂ, Measurable F → (∃ B, ∀ t, ‖F t‖ ≤ B) →
        ∫ t, F t * Λ.d π t ∂Λ.ν π = ∫ t, F t * Λ'.d π t ∂Λ'.ν π)
    (hex : ∀ Q : Finset (places k).V, ∃ Λ, Lam (FiniteLocalData.mix Q D' D) Λ) (hD : D.IsAdmissibleLocalData₂) (hD' : D'.IsAdmissibleLocalData₂)
    (ΛD : ConfigurationMeasure k) (hΛD : Lam D ΛD) (ΛD' : ConfigurationMeasure k) (hΛD' : Lam D' ΛD')
    (F : (Fin m → ℝ) → ℂ) (hF : Continuous F) (hFc : HasCompactSupport F) :
    ∫ t, F t * (∏ v ∈ P, mv v D' t) * ΛD.d π t ∂ΛD.ν π = ∫ t, F t * (∏ v ∈ P, mv v D t) * ΛD'.d π t ∂ΛD'.ν π := by
  obtain ⟨Λh, hΛh⟩ := hex P
  rw [chain π Lam mv P D D' Good hloc hLocalGLSubgroup hGD hGD' hcD hcD' hone htriv0 hex hD hD' ΛD hΛD P subset_rfl Λh hΛh F hF hFc]
  have hc : Continuous (fun t => F t * ∏ v ∈ P, mv v D t) := hF.mul (continuous_finsetProd _ fun w _ => hcD w)
  exact htop Λh ΛD' hΛh hΛD' _
    hc.measurable (hc.bounded_above_of_compact_support hFc.mul_right)
end chain
end ArtinGaloisProofs.a12_l7n
