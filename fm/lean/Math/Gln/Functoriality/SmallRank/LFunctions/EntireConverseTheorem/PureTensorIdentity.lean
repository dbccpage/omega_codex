import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.WhittakerSeries
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.Statement
section
open NumberField Filter MeasureTheory Complex Matrix
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.C.CogdellPiatetskiShapiroConverse.PureTensorIdentity
open UnitaryConverseTheorem UnitaryConverseTheorem.Cp UnitaryConverseTheorem.Cp.WhittakerSeries
open UnitaryConverseTheorem.Cp
open AutomorphicRepresentationsGL hiding WBC
open AutomorphicRepresentationsGL.Loc (cp eventually_localComponent_mem_integral₂ cp_jF_snd localComponent_finiteEmbedding_of_ne₂)
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.FlathNumberField (jG ArchimedeanCompletionProduct)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb)
open SymplecticTransfer (rt rightTranslate_apply₂ rightTranslate_one₃ rightTranslate_mul₂)
open RankinSelbergTheory (em iT ad χb PartialWhittakerCoefficient pW IsRationalFundamentalDomain Au IsSmoothBoundedCuspidal Fix Adm Fac)
section gen
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
end gen
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
variable {k : Fld} [NumberField k] {n : ℕ}
variable {D : Dat k n} (L : D.L)
def cK (y : G k (n + 1)) : ℂ := ∏ u ∈ D.S, ((D.t u).χ (ul (cp u y.2)))⁻¹
theorem globalWhittakerTensor_translate_level (b W ξ) {y : G k (n + 1)} (hy : InLevelAtPlaces L y) :
    IsTranslateMultiple y (cK (D := D) y) (GlobalWhittakerTensor L b W ξ) (GlobalWhittakerTensor L b (rt y.1 W) (rt y.2 ξ)) := fun z => by
  have h : ∀ u ∈ D.S, (L u).w b (cp u (z * y).2) = ((D.t u).χ (ul (cp u y.2)))⁻¹ * (L u).w b (cp u z.2) := fun u hu => by
    rw [Prod.snd_mul, map_mul]; exact (L u).rk b _ (hy u hu) _
  simp only [GlobalWhittakerTensor, cK]
  rw [Finset.prod_congr rfl h, Finset.prod_mul_distrib]
  simp only [rightTranslate_apply₂, Prod.fst_mul, Prod.snd_mul]
  ring
theorem globalWhittakerTensor_translate_infinite (b W ξ) (x : RankinSelbergTheory.ArchimedeanGL₃ k n) : IsTranslateMultiple (em n.le_succ ((x, 1) : G k n)) 1 (GlobalWhittakerTensor L b W ξ)
    (GlobalWhittakerTensor L b (rt (em n.le_succ ((x, 1) : G k n)).1 W) ξ) := fun z => by
  have e : (z * em n.le_succ ((x, 1) : G k n)).2 = z.2 := by rw [Prod.snd_mul, em_fst, mul_one]
  simp only [GlobalWhittakerTensor, e, one_mul]
  rfl
theorem globalWhittakerTensor_translate_local (b W) {ξ} (hξ : ξ ∈ Pif (LocalWhittakerSpaces D.φ)) {v : AutomorphicTensorProduct.Pl k} (hv : v ∈ D.S) {j} (hj : j ∈ (D.t v).J) :
    IsTranslateMultiple (em n.le_succ (finitePlaceEmbeddingGL v j)) ((D.t v).χ j)⁻¹ (GlobalWhittakerTensor L b W ξ) (GlobalWhittakerTensor L b W ξ) := by
  have ey : em n.le_succ (finitePlaceEmbeddingGL v j) = (1, emb n.le_succ (finitePlaceEmbeddingGL v j).2) := by rw [← UnitaryConverseTheorem.one_prod_finiteEmbedding_snd, em_one]
  have hc : ∀ (u : AutomorphicTensorProduct.Pl k) (a : GL (Fin n) (FiniteAdeles₄ k)), cp u (emb n.le_succ a) = emb n.le_succ (cp u a) := fun u a =>
    _root_.RankinSelbergTheory.RootExchange₂.emb_map (ev u) n.le_succ a
  have h1 : ∀ u, u ≠ v → cp u (emb n.le_succ (finitePlaceEmbeddingGL v j).2) = 1 := fun u hu => by rw [hc, localComponent_finiteEmbedding_of_ne₂ hu, map_one]
  have h2 : cp v (emb n.le_succ (finitePlaceEmbeddingGL v j).2) = emb n.le_succ j := by rw [hc, cp_jF_snd]
  have hK : InLevelAtPlaces L (em n.le_succ (finitePlaceEmbeddingGL v j)) := fun u hu => by
    rw [ey]
    by_cases e : u = v
    · subst e; rw [show _ = cp u (emb n.le_succ (finitePlaceEmbeddingGL u j).2) from rfl, h2]; exact emb_K (L u) hj
    · rw [show _ = cp u (emb n.le_succ (finitePlaceEmbeddingGL v j).2) from rfl, h1 u e]; exact one_mem _
  have t := globalWhittakerTensor_translate_level L b W ξ hK
  have e1 : rt (em n.le_succ (finitePlaceEmbeddingGL v j)).1 W = W := by rw [ey]; exact rightTranslate_one₃ W
  have e2 : rt (em n.le_succ (finitePlaceEmbeddingGL v j)).2 ξ = ξ := by
    refine (UnitaryConverseTheorem.rt_congr_off_finset (P := LocalWhittakerSpaces D.φ) hξ (h' := 1) fun u hu => ?_).trans (rightTranslate_one₃ ξ)
    rw [ey, map_one]
    exact h1 u fun e => hu (e ▸ hv)
  have e3 : cK (D := D) (em n.le_succ (finitePlaceEmbeddingGL v j)) = ((D.t v).χ j)⁻¹ := by
    rw [cK, ey, Finset.prod_eq_single_of_mem v hv]
    · show ((D.t v).χ (ul (cp v (emb n.le_succ (finitePlaceEmbeddingGL v j).2))))⁻¹ = _
      rw [h2, upperLeftBlock_embedding]
    · intro u hu e
      show ((D.t u).χ (ul (cp u (emb n.le_succ (finitePlaceEmbeddingGL v j).2))))⁻¹ = 1
      rw [h1 u e, upperLeftBlock_one₂, simpleSupercuspidal_character_one, inv_one]
  rw [e1, e2, e3] at t
  exact t
end CyclicBaseChange.C.CogdellPiatetskiShapiroConverse.PureTensorIdentity

end
end
section
open NumberField Filter MeasureTheory Complex Matrix
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.C.CogdellPiatetskiShapiroConverse.PureTensorIdentity
open UnitaryConverseTheorem UnitaryConverseTheorem.Cp UnitaryConverseTheorem.Cp.WhittakerSeries
open UnitaryConverseTheorem.Cp
open AutomorphicRepresentationsGL hiding WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.FlathNumberField (jG ArchimedeanCompletionProduct)
open SymplecticTransfer (rt rightTranslate_apply₂ rightTranslate_one₃)
open RankinSelbergTheory (em iT ad χb PartialWhittakerCoefficient pW IsRationalFundamentalDomain Au IsSmoothBoundedCuspidal Fix Adm Fac)
section gen
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
end gen
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
variable {k : Fld} [NumberField k] {n : ℕ} {D : Dat k n} (L : D.L)
theorem globalWhittakerTensor_add (b W ξ ξ') : GlobalWhittakerTensor L b W (ξ + ξ') = GlobalWhittakerTensor L b W ξ + GlobalWhittakerTensor L b W ξ' := funext fun g => by
  simp only [GlobalWhittakerTensor, Pi.add_apply]; ring
theorem globalWhittakerTensor_smul (b W) (c : ℂ) (ξ) : GlobalWhittakerTensor L b W (c • ξ) = c • GlobalWhittakerTensor L b W ξ := funext fun g => by
  simp only [GlobalWhittakerTensor, Pi.smul_apply, smul_eq_mul]; ring
theorem globalWhittakerTensor_zero (b W) : GlobalWhittakerTensor L b W 0 = 0 := funext fun g => by simp [GlobalWhittakerTensor]
theorem orth_St (hU : Unfolding₂) (hM : MellinInversion) (hn : 1 ≤ n) {μ : Measure (G k n)} [hμ : μ.IsHaarMeasure] {Dn DN : Set (G k n)}
    (hDn : IsRationalFundamentalDomain n μ Dn) (hDN : IsRationalFundamentalDomain 0 μ DN) {W} (hW : W ∈ D.𝒲) {ξ} (gA : ∀ W ∈ D.𝒲, IsGaugeBounded true (GlobalWhittakerTensor L true W ξ))
    (gB : ∀ W ∈ D.𝒲, IsGaugeBounded false (UnitaryConverseTheorem.Cp.dualWhittaker₃ (GlobalWhittakerTensor L false W ξ))) {π : Cusp k (Fin n)} {w : RankinSelbergTheory.ArchimedeanGL₃ k n → ℂ} {C : ℂ}
    (hE : ∀ W ∈ D.𝒲, ∀ W', Adm false π W' → ∃ (I : ℂ → ℂ) (x₁ : ℝ), Differentiable ℂ I ∧ RankinSelbergTheory.Poly I ∧ ∀ s : ℂ, x₁ < s.re →
      I s = ∫ h in DN, GlobalWhittakerTensor L true W ξ (em n.le_succ h) * pW w W' h * (ad h : ℂ) ^ (s - 1 / 2) ∂μ ∧
      I (1 - s) = C * ∫ h in DN, UnitaryConverseTheorem.Cp.dualWhittaker₃ (GlobalWhittakerTensor L false W ξ) (em n.le_succ h) * UnitaryConverseTheorem.Cp.dualWhittaker₃ (pW w W') h * (ad h : ℂ) ^ (s - 1 / 2) ∂μ)
    {φ} (hφ : φ ∈ PureWhittakerCuspForms π w) (θ : ℝ → ℂ) (hθ : Continuous θ) (hθ' : HasCompactSupport θ) :
    IntegrableOn (fun h => fU C (GlobalWhittakerTensor L true W ξ) (GlobalWhittakerTensor L false W ξ) h * φ h * θ (Real.log (ad h))) Dn μ ∧
      ∫ h in Dn, fU C (GlobalWhittakerTensor L true W ξ) (GlobalWhittakerTensor L false W ξ) h * φ h * θ (Real.log (ad h)) ∂μ = 0 := by
  obtain ⟨-, s, x, W', a, e⟩ := hφ
  have := _root_.RankinSelbergTheory.L2.haar_right μ
  set T : G k n := (x, 1) with hT
  have hW₁ : rt (em n.le_succ T).1 W ∈ D.𝒲 := D.fam.rt W hW _
  obtain ⟨I, x₁, hI, hP, hE'⟩ := hE _ hW₁ W' a
  set c := Real.log (ad T) with hc
  have hθ₂ : HasCompactSupport fun t => θ (t + c) := hθ'.comp_homeomorph (Homeomorph.addRight c)
  have core := ortho hU hM hn (fd_mulR hDn T) hDN (gA _ hW₁) (gB _ hW₁) (_root_.RankinSelbergTheory.L2.smoothCuspidal_rightTranslate s T) e hI hP hE'
    (fun t => θ (t + c)) (hθ.comp (continuous_id.add continuous_const)) hθ₂
  set Ψ : G k n → ℂ := fun h => fU C (GlobalWhittakerTensor L true W ξ) (GlobalWhittakerTensor L false W ξ) h * φ h * θ (Real.log (ad h)) with hΨ
  have e1 : ∀ h, Ψ (h * T) = fU C (GlobalWhittakerTensor L true (rt (em n.le_succ T).1 W) ξ) (GlobalWhittakerTensor L false (rt (em n.le_succ T).1 W) ξ) h *
      rt T φ h * θ (Real.log (ad h) + c) := fun h => by
    have f1 : fU C (GlobalWhittakerTensor L true W ξ) (GlobalWhittakerTensor L false W ξ) (h * T) = 1 * fU C (GlobalWhittakerTensor L true (rt (em n.le_succ T).1 W) ξ)
        (GlobalWhittakerTensor L false (rt (em n.le_succ T).1 W) ξ) h := fU_mul_right_of_TR (globalWhittakerTensor_translate_infinite L true W ξ x) (globalWhittakerTensor_translate_infinite L false W ξ x) h
    simp only [hΨ, rightTranslate_apply₂]
    rw [f1, one_mul, _root_.RankinSelbergTheory.ad_mul, Real.log_mul (_root_.RankinSelbergTheory.ad_pos h).ne' (_root_.RankinSelbergTheory.ad_pos T).ne']
  have mp := measurePreserving_mul_right μ T
  have me := measurableEmbedding_mulRight T
  have c1 : IntegrableOn (Ψ ∘ (· * T)) ((· * T) ⁻¹' Dn) μ := by
    have : Ψ ∘ (· * T) = fun h => Ψ (h * T) := rfl
    rw [this]
    simp only [e1]
    exact core.1
  refine ⟨(mp.integrableOn_comp_preimage me).1 c1, ?_⟩
  rw [← mp.setIntegral_preimage_emb me Ψ Dn]
  simp only [e1]
  exact core.2
theorem pure_one (hC' : UnitaryConverseTheorem.Cp.Conv) (hU : Unfolding₂) (hM : MellinInversion) (hS : Spec) (hn : 1 ≤ n) {ξ} (hξ : ξ ∈ Pif (LocalWhittakerSpaces D.φ))
    (gA : ∀ W ∈ D.𝒲, IsGaugeBounded true (GlobalWhittakerTensor L true W ξ)) (gB : ∀ W ∈ D.𝒲, IsGaugeBounded false (UnitaryConverseTheorem.Cp.dualWhittaker₃ (GlobalWhittakerTensor L false W ξ))) {C : ℂ}
    (hC : ∀ (μ : Measure (G k n)) DN, μ.IsHaarMeasure → IsRationalFundamentalDomain 0 μ DN → ∀ π : Cusp k (Fin n), π.Unitary →
      ∃ w : RankinSelbergTheory.ArchimedeanGL₃ k n → ℂ, w ≠ 0 ∧ Fac false π w ∧ ∀ W ∈ D.𝒲, ∀ W', Adm false π W' →
        ∃ (I : ℂ → ℂ) (x₁ : ℝ), Differentiable ℂ I ∧ RankinSelbergTheory.Poly I ∧ ∀ s : ℂ, x₁ < s.re →
      I s = ∫ h in DN, GlobalWhittakerTensor L true W ξ (em n.le_succ h) * pW w W' h * (ad h : ℂ) ^ (s - 1 / 2) ∂μ ∧
      I (1 - s) = C * ∫ h in DN, UnitaryConverseTheorem.Cp.dualWhittaker₃ (GlobalWhittakerTensor L false W ξ) (em n.le_succ h) * UnitaryConverseTheorem.Cp.dualWhittaker₃ (pW w W') h * (ad h : ℂ) ^ (s - 1 / 2) ∂μ)
    {W} (hW : W ∈ D.𝒲) : fU C (GlobalWhittakerTensor L true W ξ) (GlobalWhittakerTensor L false W ξ) 1 = 0 := by
  let μ : Measure (G k n) := Measure.haar
  have hμ : μ.IsHaarMeasure := inferInstance
  obtain ⟨hfd, -⟩ := _root_.RankinSelbergTheory.L2.exists_fundamentalDomain_holds k n μ hμ
  obtain ⟨Dn, hDn⟩ := hfd n
  obtain ⟨DN, hDN⟩ := hfd 0
  obtain ⟨v, hv⟩ := D.ne
  obtain ⟨au, mg, lv⟩ := fU_au_modG_and_exists_open_fix hC' hn (gA W hW) (gB W hW) C
  refine congrFun (hS k n hn _ v (D.t v) μ Dn hμ hDn au mg lv (fun j hj h =>
    fU_mul_right_of_TR (globalWhittakerTensor_translate_local L true W hξ hv hj) (globalWhittakerTensor_translate_local L false W hξ hv hj) h) fun π hπ => ?_) 1
  obtain ⟨w, w0, hF, hE⟩ := hC μ DN hμ hDN π ⟨0, by simp, hπ⟩
  obtain ⟨φ, hφ, h0⟩ := St_ne (by omega) ⟨0, by simp, hπ⟩ w0 hF
  exact ⟨PureWhittakerCuspForms π w, ⟨φ, hφ, h0⟩, fun φ hφ => ⟨hφ.1, hφ.2.1, rightTranslate_mem_stable_subspace hφ, fun θ hθ hθ' =>
    orth_St L hU hM hn hDn hDN hW gA gB hE hφ θ hθ hθ'⟩⟩
theorem tUV : SeriesEqualityImplication := by
  intro hLoc hGau hConv hUnf hMel hSpec hEul hIn k _ n D L
  obtain ⟨C, hC⟩ := hEul hIn k n D L
  refine ⟨C, ?_⟩
  have hn : 1 ≤ n := le_trans (by norm_num) D.hn
  have hP := (hLoc hIn k n D).1
  have gau := hGau hIn k n D L
  have gA : ∀ W ∈ D.𝒲, ∀ ξ ∈ Pif (LocalWhittakerSpaces D.φ), IsGaugeBounded true (GlobalWhittakerTensor L true W ξ) := fun W hW ξ hξ => (gau W hW ξ hξ true).1
  have gB : ∀ W ∈ D.𝒲, ∀ ξ ∈ Pif (LocalWhittakerSpaces D.φ), IsGaugeBounded false (UnitaryConverseTheorem.Cp.dualWhittaker₃ (GlobalWhittakerTensor L false W ξ)) := fun W hW ξ hξ => (gau W hW ξ hξ false).2
  have gen : ∀ W ∈ D.𝒲, ∀ ξ ∈ Pif (LocalWhittakerSpaces D.φ), fU C (GlobalWhittakerTensor L true W ξ) (GlobalWhittakerTensor L false W ξ) 1 = 0 := fun W hW ξ hξ => by
    refine Pif_ind (P := LocalWhittakerSpaces D.φ) (p := fun ξ => fU C (GlobalWhittakerTensor L true W ξ) (GlobalWhittakerTensor L false W ξ) 1 = 0) (fun xi hxi => ?_) ?_
      (fun x hx y hy a b => ?_) (fun c x hx a => ?_) hξ
    · refine pure_one L hConv hUnf hMel hSpec hn hxi.mem (fun W hW => gA W hW _ hxi.mem) (fun W hW => gB W hW _ hxi.mem) ?_ hW
      intro μ DN hμ hDN π u
      obtain ⟨w, w0, hF, hE⟩ := hC μ DN hμ hDN π u
      exact ⟨w, w0, hF, fun W hW W' a => by
        obtain ⟨I, x₁, h1, h2, h3⟩ := hE W hW xi hxi W' a
        exact ⟨I, x₁, h1, h2, h3⟩⟩
    · have := fU_smul_smul 0 C (0 : G k (n + 1) → ℂ) 0 1
      simp only [smul_zero, zero_mul] at this
      simpa only [globalWhittakerTensor_zero] using this
    · rw [globalWhittakerTensor_add, globalWhittakerTensor_add, fU_add_add hConv hn (gA W hW x hx) (gA W hW y hy) (gB W hW x hx) (gB W hW y hy), a, b, add_zero]
    · rw [globalWhittakerTensor_smul, globalWhittakerTensor_smul, fU_smul_smul, a, mul_zero]
  intro W hW ξ hξ g hg
  have h0 := gen _ (D.fam.rt W hW g.1) _ (rInv_Pif_of_locFam hP g.2 ξ hξ)
  have a := (globalWhittakerTensor_translate_level L true W ξ hg).whittakerSeries_mul_right_of_translate 1
  have b := (globalWhittakerTensor_translate_level L false W ξ hg).translate_tilde.whittakerSeries_mul_right_of_translate 1
  rw [one_mul] at a b
  rw [fU, map_one, _root_.RankinSelbergTheory.adelicInvTranspose_one, sub_eq_zero] at h0
  rw [a, b, h0]
  ring
end CyclicBaseChange.C.CogdellPiatetskiShapiroConverse.PureTensorIdentity
namespace CyclicBaseChange.C.CogdellPiatetskiShapiroConverse
open UnitaryConverseTheorem UnitaryConverseTheorem.Cp
theorem tUV : SeriesEqualityImplication := PureTensorIdentity.tUV
end CyclicBaseChange.C.CogdellPiatetskiShapiroConverse

end
end
