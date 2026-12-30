import Gln.Functoriality.TensorProducts.Converse.PureWhittakerFunctions
section
open NumberField Filter MeasureTheory Complex Matrix
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FontaineMazurTheory.Cp.WhittakerTranslates
open UnitaryConverseTheorem UnitaryConverseTheorem.Cp UnitaryConverseTheorem.Cp.WhittakerSeries
open CyclicBaseChange.C (IAb NiceX ArchEntireContinuation)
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
variable {D : ConverseTheoremStandardData k n} (L : D.L)
def cK (y : G k (n + 1)) : ℂ := ∏ u ∈ D.S, ((D.t u).χ (ul (cp u y.2)))⁻¹
theorem tr_of_memLocalCompactSubgroups (b W ξ) {y : G k (n + 1)} (hy : MemLocalCompactSubgroups L y) :
    IsTranslateMultiple y (cK (D := D) y) (GlobalPureWhittaker L b W ξ) (GlobalPureWhittaker L b (rt y.1 W) (rt y.2 ξ)) := fun z => by
  have h : ∀ u ∈ D.S, (L u).w b (cp u (z * y).2) = ((D.t u).χ (ul (cp u y.2)))⁻¹ * (L u).w b (cp u z.2) := fun u hu => by
    rw [Prod.snd_mul, map_mul]; exact (L u).rk b _ (hy u hu) _
  simp only [GlobalPureWhittaker, cK]
  rw [Finset.prod_congr rfl h, Finset.prod_mul_distrib]
  simp only [rightTranslate_apply₂, Prod.fst_mul, Prod.snd_mul]
  ring
theorem tr_globalPureWhittaker_archimedean (b W ξ) (x : RankinSelbergTheory.ArchimedeanGL₃ k n) : IsTranslateMultiple (em n.le_succ ((x, 1) : G k n)) 1 (GlobalPureWhittaker L b W ξ)
    (GlobalPureWhittaker L b (rt (em n.le_succ ((x, 1) : G k n)).1 W) ξ) := fun z => by
  have e : (z * em n.le_succ ((x, 1) : G k n)).2 = z.2 := by rw [Prod.snd_mul, em_fst, mul_one]
  simp only [GlobalPureWhittaker, e, one_mul]
  rfl
theorem tr_globalPureWhittaker_of_mem_type (b W) {ξ} (hξ : ξ ∈ Pif D.d.P) {v : AutomorphicTensorProduct.Pl k} (hv : v ∈ D.S) {j} (hj : j ∈ (D.t v).J) :
    IsTranslateMultiple (em n.le_succ (finitePlaceEmbeddingGL v j)) ((D.t v).χ j)⁻¹ (GlobalPureWhittaker L b W ξ) (GlobalPureWhittaker L b W ξ) := by
  have ey : em n.le_succ (finitePlaceEmbeddingGL v j) = (1, emb n.le_succ (finitePlaceEmbeddingGL v j).2) := by rw [← UnitaryConverseTheorem.one_prod_finiteEmbedding_snd, em_one]
  have hc : ∀ (u : AutomorphicTensorProduct.Pl k) (a : GL (Fin n) (FiniteAdeles₄ k)), cp u (emb n.le_succ a) = emb n.le_succ (cp u a) := fun u a =>
    _root_.RankinSelbergTheory.RootExchange₂.emb_map (ev u) n.le_succ a
  have h1 : ∀ u, u ≠ v → cp u (emb n.le_succ (finitePlaceEmbeddingGL v j).2) = 1 := fun u hu => by rw [hc, localComponent_finiteEmbedding_of_ne₂ hu, map_one]
  have h2 : cp v (emb n.le_succ (finitePlaceEmbeddingGL v j).2) = emb n.le_succ j := by rw [hc, cp_jF_snd]
  have hK : MemLocalCompactSubgroups L (em n.le_succ (finitePlaceEmbeddingGL v j)) := fun u hu => by
    rw [ey]
    by_cases e : u = v
    · subst e; rw [show _ = cp u (emb n.le_succ (finitePlaceEmbeddingGL u j).2) from rfl, h2]; exact emb_K (L u) hj
    · rw [show _ = cp u (emb n.le_succ (finitePlaceEmbeddingGL v j).2) from rfl, h1 u e]; exact one_mem _
  have t := tr_of_memLocalCompactSubgroups L b W ξ hK
  have e1 : rt (em n.le_succ (finitePlaceEmbeddingGL v j)).1 W = W := by rw [ey]; exact rightTranslate_one₃ W
  have e2 : rt (em n.le_succ (finitePlaceEmbeddingGL v j)).2 ξ = ξ := by
    refine (UnitaryConverseTheorem.rt_congr_off_finset (P := D.d.P) hξ (h' := 1) fun u hu => ?_).trans (rightTranslate_one₃ ξ)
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
end FontaineMazurTheory.Cp.WhittakerTranslates
end
end
section
open NumberField Filter MeasureTheory Complex Matrix
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FontaineMazurTheory.Cp.WhittakerTranslates
open UnitaryConverseTheorem UnitaryConverseTheorem.Cp UnitaryConverseTheorem.Cp.WhittakerSeries
open CyclicBaseChange.C (IAb NiceX ArchEntireContinuation)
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
variable {k : Fld} [NumberField k] {n : ℕ} {D : ConverseTheoremStandardData k n} (L : D.L)
theorem globalPureWhittaker_add (b W ξ ξ') : GlobalPureWhittaker L b W (ξ + ξ') = GlobalPureWhittaker L b W ξ + GlobalPureWhittaker L b W ξ' := funext fun g => by
  simp only [GlobalPureWhittaker, Pi.add_apply]; ring
theorem globalPureWhittaker_smul (b W) (c : ℂ) (ξ) : GlobalPureWhittaker L b W (c • ξ) = c • GlobalPureWhittaker L b W ξ := funext fun g => by
  simp only [GlobalPureWhittaker, Pi.smul_apply, smul_eq_mul]; ring
theorem globalPureWhittaker_zero (b W) : GlobalPureWhittaker L b W 0 = 0 := funext fun g => by simp [GlobalPureWhittaker]
theorem orth_St (hU : Unfolding₂) (hM : MellinInversion) (hn : 1 ≤ n) {μ : Measure (G k n)} [hμ : μ.IsHaarMeasure] {Dn DN : Set (G k n)}
    (hDn : IsRationalFundamentalDomain n μ Dn) (hDN : IsRationalFundamentalDomain 0 μ DN) {W} (hW : W ∈ D.𝒲) {ξ} (gA : ∀ W ∈ D.𝒲, IsGaugeBounded true (GlobalPureWhittaker L true W ξ))
    (gB : ∀ W ∈ D.𝒲, IsGaugeBounded false (UnitaryConverseTheorem.Cp.dualWhittaker₃ (GlobalPureWhittaker L false W ξ))) {π : Cusp k (Fin n)} {w : RankinSelbergTheory.ArchimedeanGL₃ k n → ℂ} {C : ℂ}
    (hE : ∀ W ∈ D.𝒲, ∀ W', Adm false π W' → ∃ (I : ℂ → ℂ) (x₁ : ℝ), Differentiable ℂ I ∧ RankinSelbergTheory.Poly I ∧ ∀ s : ℂ, x₁ < s.re →
      I s = ∫ h in DN, GlobalPureWhittaker L true W ξ (em n.le_succ h) * pW w W' h * (ad h : ℂ) ^ (s - 1 / 2) ∂μ ∧
      I (1 - s) = C * ∫ h in DN, UnitaryConverseTheorem.Cp.dualWhittaker₃ (GlobalPureWhittaker L false W ξ) (em n.le_succ h) * UnitaryConverseTheorem.Cp.dualWhittaker₃ (pW w W') h * (ad h : ℂ) ^ (s - 1 / 2) ∂μ)
    {φ} (hφ : φ ∈ PureWhittakerCuspForms π w) (θ : ℝ → ℂ) (hθ : Continuous θ) (hθ' : HasCompactSupport θ) :
    IntegrableOn (fun h => fU C (GlobalPureWhittaker L true W ξ) (GlobalPureWhittaker L false W ξ) h * φ h * θ (Real.log (ad h))) Dn μ ∧
      ∫ h in Dn, fU C (GlobalPureWhittaker L true W ξ) (GlobalPureWhittaker L false W ξ) h * φ h * θ (Real.log (ad h)) ∂μ = 0 := by
  obtain ⟨-, s, x, W', a, e⟩ := hφ
  have := _root_.RankinSelbergTheory.L2.haar_right μ
  set T : G k n := (x, 1) with hT
  have hW₁ : rt (em n.le_succ T).1 W ∈ D.𝒲 := D.fam.rt W hW _
  obtain ⟨I, x₁, hI, hP, hE'⟩ := hE _ hW₁ W' a
  set c := Real.log (ad T) with hc
  have hθ₂ : HasCompactSupport fun t => θ (t + c) := hθ'.comp_homeomorph (Homeomorph.addRight c)
  have core := ortho hU hM hn (fd_mulR hDn T) hDN (gA _ hW₁) (gB _ hW₁) (_root_.RankinSelbergTheory.L2.smoothCuspidal_rightTranslate s T) e hI hP hE'
    (fun t => θ (t + c)) (hθ.comp (continuous_id.add continuous_const)) hθ₂
  set Ψ : G k n → ℂ := fun h => fU C (GlobalPureWhittaker L true W ξ) (GlobalPureWhittaker L false W ξ) h * φ h * θ (Real.log (ad h)) with hΨ
  have e1 : ∀ h, Ψ (h * T) = fU C (GlobalPureWhittaker L true (rt (em n.le_succ T).1 W) ξ) (GlobalPureWhittaker L false (rt (em n.le_succ T).1 W) ξ) h *
      rt T φ h * θ (Real.log (ad h) + c) := fun h => by
    have f1 : fU C (GlobalPureWhittaker L true W ξ) (GlobalPureWhittaker L false W ξ) (h * T) = 1 * fU C (GlobalPureWhittaker L true (rt (em n.le_succ T).1 W) ξ)
        (GlobalPureWhittaker L false (rt (em n.le_succ T).1 W) ξ) h := fU_mul_right_of_TR (tr_globalPureWhittaker_archimedean L true W ξ x) (tr_globalPureWhittaker_archimedean L false W ξ x) h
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
theorem pure_one (hC' : UnitaryConverseTheorem.Cp.Conv) (hU : Unfolding₂) (hM : MellinInversion) (hS : Spec) (hn : 1 ≤ n) {ξ} (hξ : ξ ∈ Pif D.d.P)
    (gA : ∀ W ∈ D.𝒲, IsGaugeBounded true (GlobalPureWhittaker L true W ξ)) (gB : ∀ W ∈ D.𝒲, IsGaugeBounded false (UnitaryConverseTheorem.Cp.dualWhittaker₃ (GlobalPureWhittaker L false W ξ))) {C : ℂ}
    (hC : ∀ (μ : Measure (G k n)) DN, μ.IsHaarMeasure → IsRationalFundamentalDomain 0 μ DN → ∀ π : Cusp k (Fin n), π.Unitary →
      ∃ w : RankinSelbergTheory.ArchimedeanGL₃ k n → ℂ, w ≠ 0 ∧ Fac false π w ∧ ∀ W ∈ D.𝒲, ∀ W', Adm false π W' →
        ∃ (I : ℂ → ℂ) (x₁ : ℝ), Differentiable ℂ I ∧ RankinSelbergTheory.Poly I ∧ ∀ s : ℂ, x₁ < s.re →
      I s = ∫ h in DN, GlobalPureWhittaker L true W ξ (em n.le_succ h) * pW w W' h * (ad h : ℂ) ^ (s - 1 / 2) ∂μ ∧
      I (1 - s) = C * ∫ h in DN, UnitaryConverseTheorem.Cp.dualWhittaker₃ (GlobalPureWhittaker L false W ξ) (em n.le_succ h) * UnitaryConverseTheorem.Cp.dualWhittaker₃ (pW w W') h * (ad h : ℂ) ^ (s - 1 / 2) ∂μ)
    {W} (hW : W ∈ D.𝒲) : fU C (GlobalPureWhittaker L true W ξ) (GlobalPureWhittaker L false W ξ) 1 = 0 := by
  let μ : Measure (G k n) := Measure.haar
  have hμ : μ.IsHaarMeasure := inferInstance
  obtain ⟨hfd, -⟩ := _root_.RankinSelbergTheory.L2.exists_fundamentalDomain_holds k n μ hμ
  obtain ⟨Dn, hDn⟩ := hfd n
  obtain ⟨DN, hDN⟩ := hfd 0
  obtain ⟨v, hv⟩ := D.ne
  obtain ⟨au, mg, lv⟩ := fU_au_modG_and_exists_open_fix hC' hn (gA W hW) (gB W hW) C
  refine congrFun (hS k n hn _ v (D.t v) μ Dn hμ hDn au mg lv (fun j hj h =>
    fU_mul_right_of_TR (tr_globalPureWhittaker_of_mem_type L true W hξ hv hj) (tr_globalPureWhittaker_of_mem_type L false W hξ hv hj) h) fun π hπ => ?_) 1
  obtain ⟨w, w0, hF, hE⟩ := hC μ DN hμ hDN π ⟨0, by simp, hπ⟩
  obtain ⟨φ, hφ, h0⟩ := St_ne (by omega) ⟨0, by simp, hπ⟩ w0 hF
  exact ⟨PureWhittakerCuspForms π w, ⟨φ, hφ, h0⟩, fun φ hφ => ⟨hφ.1, hφ.2.1, rightTranslate_mem_stable_subspace hφ, fun θ hθ hθ' =>
    orth_St L hU hM hn hDn hDN hW gA gB hE hφ θ hθ hθ'⟩⟩
theorem tUV : SeriesEqualityOfInputs := by
  intro hLoc hGau hConv hUnf hMel hSpec hEul hIn k _ n D L
  obtain ⟨C, hC⟩ := hEul hIn k n D L
  refine ⟨C, ?_⟩
  have hn : 1 ≤ n := le_trans (by norm_num) D.hn
  have hP := (hLoc hIn k n D).lf
  have gau := hGau hIn k n D L
  have gA : ∀ W ∈ D.𝒲, ∀ ξ ∈ Pif D.d.P, IsGaugeBounded true (GlobalPureWhittaker L true W ξ) := fun W hW ξ hξ => (gau W hW ξ hξ true).1
  have gB : ∀ W ∈ D.𝒲, ∀ ξ ∈ Pif D.d.P, IsGaugeBounded false (UnitaryConverseTheorem.Cp.dualWhittaker₃ (GlobalPureWhittaker L false W ξ)) := fun W hW ξ hξ => (gau W hW ξ hξ false).2
  have gen : ∀ W ∈ D.𝒲, ∀ ξ ∈ Pif D.d.P, fU C (GlobalPureWhittaker L true W ξ) (GlobalPureWhittaker L false W ξ) 1 = 0 := fun W hW ξ hξ => by
    refine Pif_ind (P := D.d.P) (p := fun ξ => fU C (GlobalPureWhittaker L true W ξ) (GlobalPureWhittaker L false W ξ) 1 = 0) (fun xi hxi => ?_) ?_
      (fun x hx y hy a b => ?_) (fun c x hx a => ?_) hξ
    · refine pure_one L hConv hUnf hMel hSpec hn hxi.mem (fun W hW => gA W hW _ hxi.mem) (fun W hW => gB W hW _ hxi.mem) ?_ hW
      intro μ DN hμ hDN π u
      obtain ⟨w, w0, hF, hE⟩ := hC μ DN hμ hDN π u
      exact ⟨w, w0, hF, fun W hW W' a => by
        obtain ⟨I, x₁, h1, h2, h3⟩ := hE W hW xi hxi W' a
        exact ⟨I, x₁, h1, h2, h3⟩⟩
    · have := fU_smul_smul 0 C (0 : G k (n + 1) → ℂ) 0 1
      simp only [smul_zero, zero_mul] at this
      simpa only [globalPureWhittaker_zero] using this
    · rw [globalPureWhittaker_add, globalPureWhittaker_add, fU_add_add hConv hn (gA W hW x hx) (gA W hW y hy) (gB W hW x hx) (gB W hW y hy), a, b, add_zero]
    · rw [globalPureWhittaker_smul, globalPureWhittaker_smul, fU_smul_smul, a, mul_zero]
  intro W hW ξ hξ g hg
  have h0 := gen _ (D.fam.rt W hW g.1) _ (rInv_Pif_of_locFam hP g.2 ξ hξ)
  have a := (tr_of_memLocalCompactSubgroups L true W ξ hg).whittakerSeries_mul_right_of_translate 1
  have b := (tr_of_memLocalCompactSubgroups L false W ξ hg).translate_tilde.whittakerSeries_mul_right_of_translate 1
  rw [one_mul] at a b
  rw [fU, map_one, _root_.RankinSelbergTheory.adelicInvTranspose_one, sub_eq_zero] at h0
  rw [a, b, h0]
  ring
end FontaineMazurTheory.Cp.WhittakerTranslates
namespace FontaineMazurTheory.Cp
open UnitaryConverseTheorem UnitaryConverseTheorem.Cp
theorem tUV : SeriesEqualityOfInputs := WhittakerTranslates.tUV
end FontaineMazurTheory.Cp
end
end
section
open NumberField Filter MeasureTheory Complex Matrix
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FontaineMazurTheory.Cp.ConverseAutomorphicFunction
open UnitaryConverseTheorem UnitaryConverseTheorem.Cp UnitaryConverseTheorem.Cp.MirabolicAutomorphy
open CyclicBaseChange.C (IAb NiceX ArchEntireContinuation)
open UnitaryConverseTheorem.Cp
open AutomorphicRepresentationsGL hiding WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (jG ArchimedeanCompletionProduct φK)
open RankinSelbergTheory (em iT ad χb)
open RankinSelbergTheory.EisensteinWhittakerGL2 (evU)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
variable {k : Fld} [NumberField k] {n : ℕ}
def IsCloseToOneAtPlaces₃ {D : ConverseTheoremStandardData k n} (L : D.L) (e : k) : Prop := ∀ u ∈ D.S, ‖toV u e - 1‖ ≤ (SymplecticTransfer.qv u)⁻¹ ^ (L u).r
theorem kap {D : ConverseTheoremStandardData k n} (L : D.L) {e : kˣ} (he : IsCloseToOneAtPlaces₃ L (e : k)) :
    (Function.mulSupport fun v : SymplecticTransfer.Pf k D.S => (D.ω.loc v.1 (evU v.1 (principalIdele₂ k e).2) : ℂ)).Finite ∧
    (D.ω.χ ((principalIdele₂ k e).1, 1) : ℂ) * ∏ᶠ v : SymplecticTransfer.Pf k D.S, (D.ω.loc v.1 (evU v.1 (principalIdele₂ k e).2) : ℂ) = 1 := by
  obtain ⟨h1, h2⟩ := RankinSelbergTheory.UnramifiedPrincipalSeriesFamily.finChar1 D.ω (principalIdele₂ k e).2
  refine ⟨(h1.preimage Subtype.val_injective.injOn).subset fun v hv => hv, ?_⟩
  have hS : ∀ u ∈ D.S, (D.ω.loc u (evU u (principalIdele₂ k e).2) : ℂ) = 1 := fun u hu => by
    have := (L u).cen (evU u (principalIdele₂ k e).2) (he u hu)
    exact congrArg Units.val this
  have e1 : ∏ᶠ v : SymplecticTransfer.Pf k D.S, (D.ω.loc v.1 (evU v.1 (principalIdele₂ k e).2) : ℂ) = ∏ᶠ v, (D.ω.loc v (evU v (principalIdele₂ k e).2) : ℂ) := by
    rw [finprod_subtype_eq_finprod_cond (f := fun v => (D.ω.loc v (evU v (principalIdele₂ k e).2) : ℂ)) (p := fun v => v ∉ D.S)]
    refine finprod_congr fun v => ?_
    by_cases hv : v ∈ D.S
    · simp [hv, hS v hv]
    · simp [hv]
  rw [e1, ← h2, ← Units.val_mul, ← map_mul, show (((principalIdele₂ k e).1, 1) * (1, (principalIdele₂ k e).2) : IdeleGroup₃ k) = principalIdele₂ k e from
    Prod.ext (mul_one _) (one_mul _), D.ω.triv]
  rfl
theorem globalPureWhittaker_scalar_mul {D : ConverseTheoremStandardData k n} (L : D.L) (hcc : ∀ v (hv : v ∉ D.S), IsLocalCentralCharacter (D.d.LocalStandardModule v) (lch D.ω v)) {W} (hW : W ∈ D.𝒲)
    {ξ} (hξ : ξ ∈ Pif D.d.P) (b) {e : kˣ} (he : IsCloseToOneAtPlaces₃ L (e : k)) (y) :
    GlobalPureWhittaker L b W ξ (rationalToAdelicGL₄ k _ (GeneralLinearGroup.scalar _ e) * y) = GlobalPureWhittaker L b W ξ y := by
  obtain ⟨f1, f2⟩ := kap L he
  rw [← adelicScalar_principalIdele]
  set z := principalIdele₂ k e
  have hξc := restrictedTensor_scalar_mul_eq_centralCharacter (fun v => D.ω.loc v) (fun v W' hW' => span_cc (hcc v.1 v.2) hW') z.2 f1 hξ y.2
  have hWc := D.fam.cen W hW z y.1
  have hw : ∀ u ∈ D.S, (L u).w b (cp u (scA z * y).2) = (L u).w b (cp u y.2) := fun u hu => by
    obtain ⟨m1, m2⟩ := sc_K (L u) (evU u z.2) (he u hu)
    rw [Prod.snd_mul, map_mul, show (scA z : AutomorphicRepresentationsGL.GA k (Fin (n + 1))).2 = GeneralLinearGroup.scalar _ z.2 from rfl, localComponent_scalar₂,
      AutomorphicRepresentationsGL.scalar_comm, (L u).rk b _ m1, m2]
    simp
  unfold GlobalPureWhittaker
  rw [Finset.prod_congr rfl hw, Prod.fst_mul, hWc, Prod.snd_mul, show (scA z : AutomorphicRepresentationsGL.GA k (Fin (n + 1))).2 = GeneralLinearGroup.scalar _ z.2 from rfl, hξc]
  linear_combination (W y.1 * ξ y.2 * ∏ u ∈ D.S, (L u).w b (cp u y.2)) * f2
theorem ser_sc {D : ConverseTheoremStandardData k n} (L : D.L) (hcc : ∀ v (hv : v ∉ D.S), IsLocalCentralCharacter (D.d.LocalStandardModule v) (lch D.ω v)) {W} (hW : W ∈ D.𝒲)
    {ξ} (hξ : ξ ∈ Pif D.d.P) (b) {e : kˣ} (he : IsCloseToOneAtPlaces₃ L (e : k)) (y) :
    ser (GlobalPureWhittaker L b W ξ) (rationalToAdelicGL₄ k _ (GeneralLinearGroup.scalar _ e) * y) = ser (GlobalPureWhittaker L b W ξ) y := by
  unfold ser
  refine tsum_congr fun q => ?_
  rw [← adelicScalar_principalIdele, ← mul_assoc, ← adelicScalar_comm, adelicScalar_principalIdele, mul_assoc, globalPureWhittaker_scalar_mul L hcc hW hξ b he]
end FontaineMazurTheory.Cp.ConverseAutomorphicFunction
end
end
section
open NumberField Filter MeasureTheory Complex Matrix
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FontaineMazurTheory.Cp.ConverseAutomorphicFunction
open UnitaryConverseTheorem UnitaryConverseTheorem.Cp UnitaryConverseTheorem.Cp.MirabolicAutomorphy
open CyclicBaseChange.C (IAb NiceX ArchEntireContinuation)
open UnitaryConverseTheorem.Cp
open AutomorphicRepresentationsGL hiding WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (jG ArchimedeanCompletionProduct φK)
open RankinSelbergTheory (em iT ad χb)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb xk xM xk_val_eq_xM xM_apply_eq_dite)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
section loc
variable {K : Type} [Field K] [NumberField K] {n m : ℕ} {v : AdelicSymplecticBasics.Pl K} {t : SimpleTraceFormula.SimpleSupercuspidalType v n} {ω : (Fv K v)ˣ →* ℂˣ} {f : ℤ}
end loc
section
variable {k : Fld} [NumberField k] {n m : ℕ}
theorem nLo_K {D : ConverseTheoremStandardData k n} (L : D.L) (c : Fin n → k) (hc : ∀ u ∈ D.S, ∀ i, ‖toV u (c i)‖ ≤ (SymplecticTransfer.qv u)⁻¹ ^ (L u).r)
    {u} (hu : u ∈ D.S) : cp u (rationalToAdelicGL₄ k _ (lastRowLowerUnipotent c)).2 ∈ (L u).K' := by
  rw [localComponent_rational]
  have e : ∀ i j, (GeneralLinearGroup.map (toV u) (lastRowLowerUnipotent c)).val i j = toV u (xM (Nat.lt_succ_self n) (-c) j i) := fun _ _ => rfl
  refine lo_K (L u) (Matrix.ext fun i j => ?_) (fun i => ?_) (fun i => ?_) ?_
  · rw [Matrix.submatrix_apply, e, xM_apply_eq_dite, dif_neg (by simp; omega)]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  · rw [e, xM_apply_eq_dite, dif_neg (by simp)]
    simp [(Fin.castSucc_lt_last i).ne']
  · rw [e, xM_apply_eq_dite, dif_pos ⟨by simp, by simp⟩]
    simpa using hc u hu i
  · rw [e, xM_apply_eq_dite, dif_neg (by simp)]
    simp
structure Ctx {D : ConverseTheoremStandardData k n} (L : D.L) (W : RankinSelbergTheory.ArchimedeanGL₃ k (n + 1) → ℂ) : Prop where
  hW : W ∈ D.𝒲
  cc : ∀ v (hv : v ∉ D.S), IsLocalCentralCharacter (D.d.LocalStandardModule v) (lch D.ω v)
  lf : LocFam D.d.P
  gt : ∀ ξ ∈ Pif D.d.P, IsGaugeBounded true (GlobalPureWhittaker L true W ξ)
  gf : ∀ ξ ∈ Pif D.d.P, IsGaugeBounded false (dualWhittaker₃ (GlobalPureWhittaker L false W ξ))
  uv : ∃ C : ℂ, ∀ ξ ∈ Pif D.d.P, ∀ g, MemLocalCompactSubgroups L g → ser (GlobalPureWhittaker L true W ξ) g = C * ser (dualWhittaker₃ (GlobalPureWhittaker L false W ξ)) (iT g)
variable {D : ConverseTheoremStandardData k n} {L : D.L} {W : RankinSelbergTheory.ArchimedeanGL₃ k (n + 1) → ℂ}
theorem memLocalCompactSubgroups_rat_mul {γ : GL (Fin (n + 1)) k} (hγ : ∀ u ∈ D.S, cp u (rationalToAdelicGL₄ k _ γ).2 ∈ (L u).K') {h} (hh : MemLocalCompactSubgroups L h) :
    MemLocalCompactSubgroups L (rationalToAdelicGL₄ k _ γ * h) := fun u hu => by
  rw [Prod.snd_mul, map_mul]
  exact mul_mem (hγ u hu) (hh u hu)
theorem U_lo (H : Ctx L W) {ξ} (hξ : ξ ∈ Pif D.d.P) (c : Fin n → k)
    (hc : ∀ u ∈ D.S, ∀ i, ‖toV u (c i)‖ ≤ (SymplecticTransfer.qv u)⁻¹ ^ (L u).r) {h} (hh : MemLocalCompactSubgroups L h) :
    ser (GlobalPureWhittaker L true W ξ) (rationalToAdelicGL₄ k _ (lastRowLowerUnipotent c) * h) = ser (GlobalPureWhittaker L true W ξ) h := by
  obtain ⟨C, hC⟩ := H.uv
  rw [hC ξ hξ _ (memLocalCompactSubgroups_rat_mul (fun u hu => nLo_K L c hc hu) hh), hC ξ hξ _ hh, RankinSelbergTheory.adelicInvTranspose_mul, iT_lastRowLowerUnipotent, whittakerSeries_rational_unipotentRadical_mul (H.gf ξ hξ)]
theorem U_gam (H : Ctx L W) {ξ} (hξ : ξ ∈ Pif D.d.P) (γ : GL (Fin (n + 1)) k)
    (hγ : ∀ u ∈ D.S, cp u (rationalToAdelicGL₄ k _ γ).2 ∈ (L u).K') {h} (hh : MemLocalCompactSubgroups L h) :
    ser (GlobalPureWhittaker L true W ξ) (rationalToAdelicGL₄ k _ γ * h) = ser (GlobalPureWhittaker L true W ξ) h := by
  obtain ⟨u0, hu0⟩ := D.ne
  have E : ∀ u ∈ D.S, (∀ i : Fin n, ‖toV u (γ.val (Fin.last n) i.castSucc)‖ ≤ (SymplecticTransfer.qv u)⁻¹ ^ (L u).r) ∧
      ‖toV u (γ.val (Fin.last n) (Fin.last n)) - 1‖ ≤ (SymplecticTransfer.qv u)⁻¹ ^ (L u).r := fun u hu => by
    have := K_ent (L u) (hγ u hu)
    rw [localComponent_rational] at this
    exact ⟨fun i => (this.1 i).2, this.2⟩
  have N1 : ∀ u ∈ D.S, ‖toV u (γ.val (Fin.last n) (Fin.last n))‖ = 1 := fun u hu => by
    have h1 : ‖toV u (γ.val (Fin.last n) (Fin.last n)) - 1‖ < ‖(1 : Fv k u)‖ := by
      rw [norm_one]; exact (E u hu).2.trans_lt (q_lt (L u))
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h1.ne
    rwa [sub_add_cancel, max_eq_right h1.le, norm_one] at this
  have e0 : γ.val (Fin.last n) (Fin.last n) ≠ 0 := fun h0 => by
    have := N1 u0 hu0
    rw [h0, map_zero, norm_zero] at this
    exact zero_ne_one this
  obtain ⟨a, g, eq⟩ := dec γ (Units.mk0 _ e0) rfl
  have hS : IsCloseToOneAtPlaces₃ L ((Units.mk0 _ e0 : kˣ) : k) := fun u hu => (E u hu).2
  have hc : ∀ u ∈ D.S, ∀ i : Fin n, ‖toV u (-(γ.val (Fin.last n) i.castSucc) / (Units.mk0 _ e0 : kˣ))‖ ≤ (SymplecticTransfer.qv u)⁻¹ ^ (L u).r :=
    fun u hu i => by
      rw [map_div₀, map_neg, norm_div, norm_neg, Units.val_mk0, N1 u hu, div_one]
      exact (E u hu).1 i
  calc _ = ser (GlobalPureWhittaker L true W ξ) (rationalToAdelicGL₄ k _ (GeneralLinearGroup.scalar _ (Units.mk0 _ e0)) * (rationalToAdelicGL₄ k _ (xk (Nat.lt_succ_self n) a) *
        (rationalToAdelicGL₄ k _ (emb n.le_succ g) * (rationalToAdelicGL₄ k _ (lastRowLowerUnipotent fun j => -(γ.val (Fin.last n) j.castSucc) / (Units.mk0 _ e0 : kˣ)) * h)))) := by
        conv_lhs => rw [eq]
        simp only [map_mul, mul_assoc]
    _ = _ := by
        rw [ser_sc L H.cc H.hW hξ true hS, whittakerSeries_rational_unipotentRadical_mul (H.gt ξ hξ), ser_emb (H.gt ξ hξ), U_lo H hξ _ hc hh]
def Phi (L : D.L) (W : RankinSelbergTheory.ArchimedeanGL₃ k (n + 1) → ℂ) (ξ : GLFiniteAdeles k (n + 1) → ℂ) (g : G k (n + 1)) : ℂ :=
  ser (GlobalPureWhittaker L true W ξ) ((rationalToAdelicGL₄ k _ (Classical.epsilon fun γ : GL (Fin (n + 1)) k => MemLocalCompactSubgroups L ((rationalToAdelicGL₄ k _ γ)⁻¹ * g)))⁻¹ * g)
theorem phi_eq (H : Ctx L W) {ξ} (hξ : ξ ∈ Pif D.d.P) (γ : GL (Fin (n + 1)) k) (g) (hγ : MemLocalCompactSubgroups L ((rationalToAdelicGL₄ k _ γ)⁻¹ * g)) :
    Phi L W ξ g = ser (GlobalPureWhittaker L true W ξ) ((rationalToAdelicGL₄ k _ γ)⁻¹ * g) := by
  set γ0 := Classical.epsilon fun γ : GL (Fin (n + 1)) k => MemLocalCompactSubgroups L ((rationalToAdelicGL₄ k _ γ)⁻¹ * g) with hγ0
  have h0 : MemLocalCompactSubgroups L ((rationalToAdelicGL₄ k _ γ0)⁻¹ * g) :=
    Classical.epsilon_spec (p := fun γ : GL (Fin (n + 1)) k => MemLocalCompactSubgroups L ((rationalToAdelicGL₄ k _ γ)⁻¹ * g)) ⟨γ, hγ⟩
  have e : (rationalToAdelicGL₄ k _ γ0)⁻¹ * g = rationalToAdelicGL₄ k _ (γ0⁻¹ * γ) * ((rationalToAdelicGL₄ k _ γ)⁻¹ * g) := by
    rw [map_mul, map_inv]; group
  have hd : ∀ u ∈ D.S, cp u (rationalToAdelicGL₄ k _ (γ0⁻¹ * γ)).2 ∈ (L u).K' := fun u hu => by
    have e2 : (rationalToAdelicGL₄ k _ (γ0⁻¹ * γ)).2 = ((rationalToAdelicGL₄ k _ γ0)⁻¹ * g).2 * (((rationalToAdelicGL₄ k _ γ)⁻¹ * g).2)⁻¹ := by
      rw [e, Prod.snd_mul (rationalToAdelicGL₄ k _ (γ0⁻¹ * γ)), mul_inv_cancel_right]
    rw [e2, map_mul, map_inv]
    exact mul_mem (h0 u hu) (inv_mem (hγ u hu))
  show ser (GlobalPureWhittaker L true W ξ) ((rationalToAdelicGL₄ k _ γ0)⁻¹ * g) = _
  rw [e, U_gam H hξ _ hd hγ]
theorem memLocalCompactSubgroups_one : MemLocalCompactSubgroups L (1 : G k (n + 1)) := fun u _ => by
  show cp u 1 ∈ _
  rw [map_one]; exact one_mem _
theorem phi_eq_series_globalPureWhittaker (H : Ctx L W) {ξ} (hξ : ξ ∈ Pif D.d.P) (g) (hg : MemLocalCompactSubgroups L g) : Phi L W ξ g = ser (GlobalPureWhittaker L true W ξ) g := by
  rw [phi_eq H hξ 1 g (by simpa using hg), map_one, inv_one, one_mul]
theorem phi_rat (H : Ctx L W) {ξ} (hξ : ξ ∈ Pif D.d.P) (η : GL (Fin (n + 1)) k) {g}
    (hW : ∃ γ : GL (Fin (n + 1)) k, MemLocalCompactSubgroups L ((rationalToAdelicGL₄ k _ γ)⁻¹ * g)) : Phi L W ξ (rationalToAdelicGL₄ k _ η * g) = Phi L W ξ g := by
  obtain ⟨γ, hγ⟩ := hW
  have e : (rationalToAdelicGL₄ k _ (η * γ))⁻¹ * (rationalToAdelicGL₄ k _ η * g) = (rationalToAdelicGL₄ k _ γ)⁻¹ * g := by
    rw [map_mul]; group
  rw [phi_eq H hξ γ g hγ, phi_eq H hξ (η * γ) _ (by rw [e]; exact hγ), e]
theorem series_globalPureWhittaker_rightTranslate (ξ : GLFiniteAdeles k (n + 1) → ℂ) {h} (hh : h ∈ AutomorphicRepresentationsGL.FiniteAdelicGLAwayFrom D.S (n + 1)) (x : G k (n + 1)) :
    ser (GlobalPureWhittaker L true W (SymplecticTransfer.rt h ξ)) x = ser (GlobalPureWhittaker L true W ξ) (x * ((1, h) : G k (n + 1))) := by
  unfold ser GlobalPureWhittaker
  refine tsum_congr fun q => ?_
  have e : ∀ u ∈ D.S, (L u).w true (cp u (em n.le_succ (rationalToAdelicGL₄ k _ q.out) * (x * ((1, h) : G k (n + 1)))).2) =
      (L u).w true (cp u (em n.le_succ (rationalToAdelicGL₄ k _ q.out) * x).2) := fun u hu => by
    rw [← mul_assoc, Prod.snd_mul, map_mul, LocalHarmonicAnalysis.NumberFieldFlath.mem_trivialAtSubgroup_iff₂.1 hh u hu, mul_one]
  rw [Finset.prod_congr rfl e]
  simp only [SymplecticTransfer.rightTranslate_apply₂, Prod.fst_mul, Prod.snd_mul, mul_one, mul_assoc]
theorem memLocalCompactSubgroups_mul_away {g} (hg : MemLocalCompactSubgroups L g) {h} (hh : h ∈ AutomorphicRepresentationsGL.FiniteAdelicGLAwayFrom D.S (n + 1)) : MemLocalCompactSubgroups L (g * ((1, h) : G k (n + 1))) := fun u hu => by
  rw [Prod.snd_mul, map_mul, LocalHarmonicAnalysis.NumberFieldFlath.mem_trivialAtSubgroup_iff₂.1 hh u hu, mul_one]
  exact hg u hu
theorem phi_rightTranslate₂ (H : Ctx L W) {ξ} (hξ : ξ ∈ Pif D.d.P) {h} (hh : h ∈ AutomorphicRepresentationsGL.FiniteAdelicGLAwayFrom D.S (n + 1)) {g}
    (hW : ∃ γ : GL (Fin (n + 1)) k, MemLocalCompactSubgroups L ((rationalToAdelicGL₄ k _ γ)⁻¹ * g)) :
    Phi L W (SymplecticTransfer.rt h ξ) g = Phi L W ξ (g * ((1, h) : G k (n + 1))) := by
  set γ0 := Classical.epsilon fun γ : GL (Fin (n + 1)) k => MemLocalCompactSubgroups L ((rationalToAdelicGL₄ k _ γ)⁻¹ * g) with hγ0
  have h0 : MemLocalCompactSubgroups L ((rationalToAdelicGL₄ k _ γ0)⁻¹ * g) :=
    Classical.epsilon_spec (p := fun γ : GL (Fin (n + 1)) k => MemLocalCompactSubgroups L ((rationalToAdelicGL₄ k _ γ)⁻¹ * g)) hW
  have h1 : MemLocalCompactSubgroups L ((rationalToAdelicGL₄ k _ γ0)⁻¹ * (g * ((1, h) : G k (n + 1)))) := by
    rw [← mul_assoc]; exact memLocalCompactSubgroups_mul_away h0 hh
  show ser (GlobalPureWhittaker L true W (SymplecticTransfer.rt h ξ)) ((rationalToAdelicGL₄ k _ γ0)⁻¹ * g) = _
  rw [series_globalPureWhittaker_rightTranslate _ hh, phi_eq H hξ γ0 _ h1, mul_assoc]
end
end FontaineMazurTheory.Cp.ConverseAutomorphicFunction
end
end
section
open NumberField Filter MeasureTheory Complex Matrix Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FontaineMazurTheory.Cp.ConverseAutomorphicFunction
open UnitaryConverseTheorem UnitaryConverseTheorem.Cp UnitaryConverseTheorem.Cp.MirabolicAutomorphy
open CyclicBaseChange.C (IAb NiceX ArchEntireContinuation)
open UnitaryConverseTheorem.Cp
open AutomorphicRepresentationsGL hiding WBC
open AutomorphicRepresentationsGL.Loc (cp continuous_localComponent₂)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (jG ArchimedeanCompletionProduct φK)
open RankinSelbergTheory (em iT ad χb)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb xk xM xk_val_eq_xM xM_apply_eq_dite)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
section arch
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
end arch
variable {k : Fld} [NumberField k] {n : ℕ} {D : ConverseTheoremStandardData k n} {L : D.L} {W : RankinSelbergTheory.ArchimedeanGL₃ k (n + 1) → ℂ}
theorem isOpen_S (L : D.L) : IsOpen {x : GLFiniteAdeles k (n + 1) | ∀ u ∈ D.S, cp u x ∈ (L u).K'} := by
  have : {x : GLFiniteAdeles k (n + 1) | ∀ u ∈ D.S, cp u x ∈ (L u).K'} = ⋂ u ∈ D.S, (cp (ι := Fin (n + 1)) u) ⁻¹' ((L u).K' : Set _) := by
    ext x; simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage, SetLike.mem_coe]
  rw [this]
  exact isOpen_biInter_finset fun u _ => (L u).op.preimage (continuous_localComponent₂ u)
theorem exists_rat_inv_mul_memLocalCompactSubgroups (L : D.L) (g : G k (n + 1)) : ∃ γ : GL (Fin (n + 1)) k, MemLocalCompactSubgroups L ((rationalToAdelicGL₄ k _ γ)⁻¹ * g) := by
  have ho : IsOpen {y : ∀ v : D.S, GLv (Fin (n + 1)) v.1 | ∀ v, (y v)⁻¹ * cp v.1 g.2 ∈ (L v.1).K'} := by
    have : {y : ∀ v : D.S, GLv (Fin (n + 1)) v.1 | ∀ v, (y v)⁻¹ * cp v.1 g.2 ∈ (L v.1).K'} =
        ⋂ v, (fun y : ∀ v : D.S, GLv (Fin (n + 1)) v.1 => (y v)⁻¹ * cp v.1 g.2) ⁻¹' ((L v.1).K' : Set _) := by
      ext y; simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage, SetLike.mem_coe]
    rw [this]
    exact isOpen_iInter_of_finite fun v => (L v.1).op.preimage ((continuous_apply v).inv.mul continuous_const)
  obtain ⟨γ, hγ⟩ := (SimpleTraceFormula.Soft.waX (K := k) (n := n + 1) D.S).exists_mem_open ho
    ⟨fun v => cp v.1 g.2, fun v => by simp [one_mem]⟩
  refine ⟨γ, fun u hu => ?_⟩
  have := hγ ⟨u, hu⟩
  rw [Prod.snd_mul, map_mul, Prod.snd_inv, map_inv]
  exact this
theorem phi_cont (H : Ctx L W) {ξ} (hξ : ξ ∈ Pif D.d.P) (hU : Continuous (ser (GlobalPureWhittaker L true W ξ))) :
    Continuous (Phi L W ξ) := by
  rw [continuous_iff_continuousAt]
  intro g0
  obtain ⟨γ, hγ⟩ := exists_rat_inv_mul_memLocalCompactSubgroups L g0
  have hc : Continuous fun g : G k (n + 1) => (rationalToAdelicGL₄ k _ γ)⁻¹ * g := continuous_const.mul continuous_id
  have hO : {g : G k (n + 1) | MemLocalCompactSubgroups L ((rationalToAdelicGL₄ k _ γ)⁻¹ * g)} ∈ 𝓝 g0 :=
    ((isOpen_S L).preimage (continuous_snd.comp hc)).mem_nhds hγ
  refine ((hU.comp hc).continuousAt).congr ?_
  filter_upwards [hO] with g hg
  exact (phi_eq H hξ γ g hg).symm
theorem phi_moderateGrowth₂ (H : Ctx L W) {ξ} (hξ : ξ ∈ Pif D.d.P) (hM : UnitaryConverseTheorem.HasLocallyUniformModerateGrowth (ser (GlobalPureWhittaker L true W ξ))) : UnitaryConverseTheorem.HasLocallyUniformModerateGrowth (Phi L W ξ) := by
  intro Ω hΩ
  have hopen : ∀ γ : GL (Fin (n + 1)) k, IsOpen {x : GLFiniteAdeles k (n + 1) | ∀ u ∈ D.S, cp u ((rationalToAdelicGL₄ k _ γ)⁻¹.2 * x) ∈ (L u).K'} := fun γ =>
    (isOpen_S L).preimage (continuous_const.mul continuous_id)
  obtain ⟨t, ht⟩ := hΩ.elim_finite_subcover _ hopen fun x _ => by
    obtain ⟨γ, hγ⟩ := exists_rat_inv_mul_memLocalCompactSubgroups L ((1, x) : G k (n + 1))
    exact Set.mem_iUnion.2 ⟨γ, hγ⟩
  have hb : ∀ γ : GL (Fin (n + 1)) k, ∃ C A : ℝ, ∀ b : G k (n + 1), b.2 ∈ (fun x => (rationalToAdelicGL₄ k _ γ)⁻¹.2 * x) '' Ω →
      ‖ser (GlobalPureWhittaker L true W ξ) b‖ ≤ C * UnitaryConverseTheorem.hI b ^ A := fun γ => hM _ (hΩ.image (continuous_const.mul continuous_id))
  choose C A hCA using hb
  set c : GL (Fin (n + 1)) k → ℝ := fun γ => 1 + (n + 1 : ℕ) * UnitaryConverseTheorem.nI (rationalToAdelicGL₄ k _ γ)⁻¹ + (n + 1 : ℕ) * UnitaryConverseTheorem.nI ((rationalToAdelicGL₄ k _ γ)⁻¹)⁻¹
  have hc1 : ∀ γ, 1 ≤ c γ := fun γ => by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) (n + 1)) (archimedeanNorm_nonneg (rationalToAdelicGL₄ k _ γ)⁻¹)
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) (n + 1)) (archimedeanNorm_nonneg ((rationalToAdelicGL₄ k _ γ)⁻¹)⁻¹)
    simp only [c]; linarith
  set A' : ℝ := ∑ γ ∈ t, |A γ|
  refine ⟨∑ γ ∈ t, |C γ| * c γ ^ |A γ|, A', fun a ha => ?_⟩
  obtain ⟨γ, hγt, hγ⟩ : ∃ γ ∈ t, ∀ u ∈ D.S, cp u ((rationalToAdelicGL₄ k _ γ)⁻¹.2 * a.2) ∈ (L u).K' := by
    have := ht ha; simp only [Set.mem_iUnion] at this; obtain ⟨γ, hγt, h⟩ := this; exact ⟨γ, hγt, h⟩
  set b := (rationalToAdelicGL₄ k _ γ)⁻¹ * a
  have hΦ : Phi L W ξ a = ser (GlobalPureWhittaker L true W ξ) b := phi_eq H hξ γ a hγ
  have hbI : UnitaryConverseTheorem.hI b ≤ c γ * UnitaryConverseTheorem.hI a := hI_mul _ a
  have hb1 := UnitaryConverseTheorem.hI_ge b
  have ha1 := UnitaryConverseTheorem.hI_ge a
  have hU := hCA γ b ⟨a.2, ha, rfl⟩
  rw [hΦ]
  calc ‖ser (GlobalPureWhittaker L true W ξ) b‖ ≤ C γ * UnitaryConverseTheorem.hI b ^ A γ := hU
    _ ≤ |C γ| * UnitaryConverseTheorem.hI b ^ |A γ| := mul_le_mul (le_abs_self _)
        (Real.rpow_le_rpow_of_exponent_le hb1 (le_abs_self _)) (Real.rpow_nonneg (by linarith) _) (abs_nonneg _)
    _ ≤ |C γ| * (c γ * UnitaryConverseTheorem.hI a) ^ |A γ| := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by linarith) hbI (abs_nonneg _)) (abs_nonneg _)
    _ = |C γ| * c γ ^ |A γ| * UnitaryConverseTheorem.hI a ^ |A γ| := by
        rw [Real.mul_rpow (by linarith [hc1 γ]) (by linarith), mul_assoc]
    _ ≤ |C γ| * c γ ^ |A γ| * UnitaryConverseTheorem.hI a ^ A' := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le ha1 (Finset.single_le_sum (f := fun γ => |A γ|) (fun _ _ => abs_nonneg _) hγt))
        (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by linarith [hc1 γ]) _))
    _ ≤ (∑ γ ∈ t, |C γ| * c γ ^ |A γ|) * UnitaryConverseTheorem.hI a ^ A' := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun γ => |C γ| * c γ ^ |A γ|)
          (fun γ _ => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by linarith [hc1 γ]) _)) hγt)
        (Real.rpow_nonneg (by linarith) _)
end FontaineMazurTheory.Cp.ConverseAutomorphicFunction
end
end
section
open NumberField Filter MeasureTheory Complex Matrix Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FontaineMazurTheory.Cp.ConverseAutomorphicFunction
open UnitaryConverseTheorem UnitaryConverseTheorem.Cp UnitaryConverseTheorem.Cp.MirabolicAutomorphy
open CyclicBaseChange.C (IAb NiceX ArchEntireContinuation)
open UnitaryConverseTheorem.Cp
open AutomorphicRepresentationsGL hiding WBC
open AutomorphicRepresentationsGL.Loc (cp continuous_localComponent₂)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (jG ArchimedeanCompletionProduct φK)
open RankinSelbergTheory (em iT ad χb)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb xk xM xk_val_eq_xM xM_apply_eq_dite mirabolic_decomposition₂ lastBasisVector_vecMul₂ eA_vecMul_emb eA_vecMul_xk)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
variable {k : Fld} [NumberField k] {n : ℕ} {D : ConverseTheoremStandardData k n} {L : D.L} {W : RankinSelbergTheory.ArchimedeanGL₃ k (n + 1) → ℂ}
theorem weakApproximation_mirabolic₂ (L : D.L) (z : ∀ v : D.S, GLv (Fin (n + 1)) v.1) (hz : ∀ v, IsMirabolic (z v)) :
    ∃ (b : Fin n → k) (δ : GL (Fin n) k), ∀ u (hu : u ∈ D.S),
      (cp u (rationalToAdelicGL₄ k _ (xk (Nat.lt_succ_self n) b * emb n.le_succ δ)).2)⁻¹ * z ⟨u, hu⟩ ∈ (L u).K' := by
  choose g x hx using fun v => mirabolic_decomposition₂ (hz v)
  let f : ∀ v : D.S, (Fin n → ∀ v : D.S, Fv k v.1) × (∀ v : D.S, GLv (Fin n) v.1) → GLv (Fin (n + 1)) v.1 := fun v p =>
    (xk (Nat.lt_succ_self n) (fun i => p.1 i v) * emb n.le_succ (p.2 v))⁻¹ * z v
  have fc : ∀ v, Continuous (f v) := fun v => (((continuous_xk (Nat.lt_succ_self n)).comp
    (continuous_pi fun i => (continuous_apply v).comp ((continuous_apply i).comp continuous_fst))).mul
    ((LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_cont n.le_succ).comp ((continuous_apply v).comp continuous_snd))).inv.mul continuous_const
  have ho : IsOpen {p | ∀ v, f v p ∈ (L v.1).K'} := by
    have : {p | ∀ v, f v p ∈ (L v.1).K'} = ⋂ v, (f v) ⁻¹' ((L v.1).K' : Set _) := by
      ext y; simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage, SetLike.mem_coe]
    rw [this]
    exact isOpen_iInter_of_finite fun v => (L v.1).op.preimage (fc v)
  have hd : DenseRange (Prod.map (fun (b : Fin n → k) (i : Fin n) (v : D.S) => toV v.1 (b i))
      (fun (δ : GL (Fin n) k) (v : D.S) => cp v.1 (rationalToAdelicGL₄ k _ δ).2)) :=
    DenseRange.prodMap (DenseRange.piMap fun _ => SimpleTraceFormula.Soft.dense_S D.S) (SimpleTraceFormula.Soft.waX D.S)
  obtain ⟨⟨b, δ⟩, h⟩ := hd.exists_mem_open ho ⟨(fun i v => x v i, g), fun v => by
    simp only [f]
    rw [← hx v, inv_mul_cancel]; exact one_mem _⟩
  refine ⟨b, δ, fun u hu => ?_⟩
  have := h ⟨u, hu⟩
  rw [localComponent_rational, map_mul, RankinSelbergTheory.C2.map_xk]
  have e : GeneralLinearGroup.map (toV u) (emb n.le_succ δ) = emb n.le_succ (cp u (rationalToAdelicGL₄ k _ δ).2) := by
    rw [localComponent_rational]; exact RankinSelbergTheory.RootExchange₂.emb_map _ _ _
  rw [e]
  exact this
theorem U_zero (H : Ctx L W) {ξ} (hξ : ξ ∈ Pif D.d.P) (hz : ∀ g, MemLocalCompactSubgroups L g → ser (GlobalPureWhittaker L true W ξ) g = 0) (g) :
    ser (GlobalPureWhittaker L true W ξ) g = 0 := by
  by_contra hne
  obtain ⟨q, hq⟩ : ∃ q : RationalUnipotentQuotient k n, GlobalPureWhittaker L true W ξ (em n.le_succ (rationalToAdelicGL₄ k _ q.out) * g) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (by unfold ser; simp [hall])
  set y := em n.le_succ (rationalToAdelicGL₄ k _ q.out) * g with hy
  have hw : ∀ u ∈ D.S, (L u).w true (cp u y.2) ≠ 0 := fun u hu =>
    Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hq) u hu
  have ex : ∀ v : D.S, ∃ z : GLv (Fin (n + 1)) v.1, IsMirabolic z ∧ ∃ k' ∈ (L v.1).K', cp v.1 g.2 = z * k' := fun v => by
    obtain ⟨x, -, hx⟩ := (L v.1).sup1
    obtain ⟨a, k', hk', ha, e⟩ := hx _ (hw v.1 v.2)
    have hc : IsMirabolic (cp v.1 (em n.le_succ (rationalToAdelicGL₄ k _ q.out)).2) := by
      rw [RankinSelbergTheory.RootExchange₂.em_rat, localComponent_rational, show GeneralLinearGroup.map (toV v.1) (emb n.le_succ q.out) = _ from RankinSelbergTheory.RootExchange₂.emb_map _ _ _]
      exact eA_vecMul_emb _
    refine ⟨(cp v.1 (em n.le_succ (rationalToAdelicGL₄ k _ q.out)).2)⁻¹ * a * emb n.le_succ x,
      (hc.inv.mul (isMirabolic_of_unitriangular ha)).mul (eA_vecMul_emb _), k', hk', ?_⟩
    have : cp v.1 y.2 = cp v.1 (em n.le_succ (rationalToAdelicGL₄ k _ q.out)).2 * cp v.1 g.2 := by
      rw [hy, Prod.snd_mul, map_mul]
    rw [this] at e
    rw [mul_assoc, mul_assoc, ← mul_assoc a, ← e, inv_mul_cancel_left]
  choose z hz1 k' hk' hzk using ex
  obtain ⟨b, δ, h⟩ := weakApproximation_mirabolic₂ L z hz1
  set p := xk (Nat.lt_succ_self n) b * emb n.le_succ δ
  have hK : MemLocalCompactSubgroups L ((rationalToAdelicGL₄ k _ p)⁻¹ * g) := fun u hu => by
    rw [Prod.snd_mul, map_mul, Prod.snd_inv, map_inv, hzk ⟨u, hu⟩, ← mul_assoc]
    exact mul_mem (h u hu) (hk' ⟨u, hu⟩)
  have e : ser (GlobalPureWhittaker L true W ξ) g = ser (GlobalPureWhittaker L true W ξ) ((rationalToAdelicGL₄ k _ p)⁻¹ * g) := by
    conv_lhs => rw [show g = rationalToAdelicGL₄ k _ (xk (Nat.lt_succ_self n) b) * (rationalToAdelicGL₄ k _ (emb n.le_succ δ) * ((rationalToAdelicGL₄ k _ p)⁻¹ * g)) by
      simp only [p, map_mul]; group]
    rw [whittakerSeries_rational_unipotentRadical_mul (H.gt ξ hξ), ser_emb (H.gt ξ hξ)]
  exact hne (e.trans (hz _ hK))
end FontaineMazurTheory.Cp.ConverseAutomorphicFunction
end
end
section
open NumberField Filter MeasureTheory Complex Matrix Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FontaineMazurTheory.Cp.ConverseAutomorphicFunction
open UnitaryConverseTheorem UnitaryConverseTheorem.Cp UnitaryConverseTheorem.Cp.MirabolicAutomorphy
open CyclicBaseChange.C (IAb NiceX ArchEntireContinuation)
open UnitaryConverseTheorem.Cp
open AutomorphicRepresentationsGL hiding WBC
open AutomorphicRepresentationsGL.Loc (cp continuous_localComponent₂ cp_jF_snd localComponent_finiteEmbedding_of_ne₂)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (jG ArchimedeanCompletionProduct φK)
open RankinSelbergTheory (em iT ad χb)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
section
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
end
variable {k : Fld} [NumberField k] {n : ℕ} {D : ConverseTheoremStandardData k n} {L : D.L} {W : RankinSelbergTheory.ArchimedeanGL₃ k (n + 1) → ℂ}
def wA (L : D.L) (W : RankinSelbergTheory.ArchimedeanGL₃ k (n + 1) → ℂ) (x : ∀ u : AdelicSymplecticBasics.Pl k, GLv (Fin n) u) (a : G k (n + 1)) : ℂ :=
  W a.1 * ∏ u ∈ D.S, (L u).w true (cp u a.2 * emb n.le_succ (x u))
theorem wg {x} {X} (hX : IsEmbeddedAtRamifiedPlaces D.S x X) {ξ} (hξ : ξ ∈ Pif D.d.P) (b a : G k (n + 1)) :
    GlobalPureWhittaker L true W ξ (b * gA D.S X a) = wA L W x (b * a) * ξ b.2 := by
  have e1 : ξ (b.2 * (pG D.S _ a.2 * X)) = ξ b.2 := by
    have := congrFun (rt_congr_off_finset hξ (h := pG D.S _ a.2 * X) (h' := 1) fun v hv => by
      rw [map_mul, cp_pG_of_not_mem hv, hX.2 v hv, one_mul, map_one]) b.2
    simpa [SymplecticTransfer.rightTranslate_apply₂] using this
  have e2 : ∀ u ∈ D.S, (L u).w true (cp u (b * gA D.S X a).2) = (L u).w true (cp u (b * a).2 * emb n.le_succ (x u)) :=
    fun u hu => by
      congr 1
      simp only [gA, Prod.snd_mul, map_mul, cp_pG_of_mem hu, hX.1 u hu, mul_assoc]
  unfold GlobalPureWhittaker wA
  rw [Finset.prod_congr rfl e2]
  simp only [gA, Prod.fst_mul, Prod.snd_mul, e1]
  ring
theorem wg1 {x} {X} (hX : IsEmbeddedAtRamifiedPlaces D.S x X) {ξ} (hξ : ξ ∈ Pif D.d.P) (a : G k (n + 1)) :
    GlobalPureWhittaker L true W ξ (gA D.S X a) = wA L W x a * ξ 1 := by
  simpa using wg (L := L) (W := W) hX hξ 1 a
theorem isWhittaker_automorphicFunction (H : Ctx L W) {x} {X} (hX : IsEmbeddedAtRamifiedPlaces D.S x X) {ξ} (hξ : ξ ∈ Pif D.d.P) (h1 : ξ 1 ≠ 0) :
    SemilocalWhittakerData D.d.P (LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK k) (wA L W x) := by
  refine ⟨LocalHarmonicAnalysis.StrongMultiplicityOne₂.psK, fun v W' hW' u hu a => ?_, ?_, fun h hh a => ?_, fun u hu hU a => ?_⟩
  · rw [additiveCharacter_single_place, span_wh' hW' u hu a]
    have := UnitaryLift.PsiM.std_eq (ptV k v.1)
    congr 3
  · have e : wA L W x = fun a => GlobalPureWhittaker L true W ξ (gA D.S X a) / ξ 1 := funext fun a => by
      rw [wg1 hX hξ, mul_div_cancel_right₀ _ h1]
    rw [e]
    exact ((H.gt ξ hξ).cont.comp (continuous_gA _ _)).div_const _
  · unfold wA
    rw [show (a * ((1, h) : G k (n + 1))).1 = a.1 from mul_one a.1]
    refine congrArg _ (Finset.prod_congr rfl fun u hu => ?_)
    rw [Prod.snd_mul, map_mul, LocalHarmonicAnalysis.NumberFieldFlath.mem_trivialAtSubgroup_iff₂.1 hh u hu, mul_one]
  · have c := (H.gt ξ hξ).wh u hU (gA D.S X a)
    rw [wg hX hξ, wg1 hX hξ] at c
    have e : ξ u.2 = ξ 1 := by
      have := congrFun (rt_congr_off_finset hξ (h := u.2) (h' := 1) fun v hv => by
        rw [map_one]; exact LocalHarmonicAnalysis.NumberFieldFlath.mem_supportedAtSubgroup.1 hu v hv) 1
      simpa [SymplecticTransfer.rightTranslate_apply₂] using this
    rw [e, ← mul_assoc] at c
    exact mul_right_cancel₀ h1 c
end FontaineMazurTheory.Cp.ConverseAutomorphicFunction
end
end
section
open NumberField Filter MeasureTheory Complex Matrix Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FontaineMazurTheory.Cp.ConverseAutomorphicFunction
open UnitaryConverseTheorem UnitaryConverseTheorem.Cp UnitaryConverseTheorem.Cp.MirabolicAutomorphy
open CyclicBaseChange.C (IAb NiceX ArchEntireContinuation)
open UnitaryConverseTheorem.Cp
open AutomorphicRepresentationsGL hiding WBC
open AutomorphicRepresentationsGL.Loc (cp continuous_localComponent₂)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (jG ArchimedeanCompletionProduct φK)
open RankinSelbergTheory (em iT ad χb)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb)
open RankinSelbergTheory.RootExchange₂ (em_rat)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
variable {k : Fld} [NumberField k] {n : ℕ} {D : ConverseTheoremStandardData k n} {L : D.L} {W : RankinSelbergTheory.ArchimedeanGL₃ k (n + 1) → ℂ}
theorem term_eq (w : G k (n + 1) → ℂ) (ξ : GLFiniteAdeles k (n + 1) → ℂ) (a) (γ : GL (Fin (n + 1)) k) :
    term D.S w (kk n) ξ a 1 γ = w (rationalToAdelicGL₄ k _ γ * a) * ξ (rationalToAdelicGL₄ k _ γ).2 := by
  have p := detNormOutside_pos (S := D.S) γ
  unfold UnitaryConverseTheorem.term kk
  rw [one_mul, mul_assoc (w _), ← Complex.ofReal_mul, ← Real.rpow_add p]
  simp
theorem nz0 (H : Ctx L W) (hn : 1 ≤ n) (h1 : W 1 ≠ 0)
    (hc : ∀ ξ ∈ Pif D.d.P, LocallyUniformAbsConv fun (q : RationalUnipotentQuotient k n) g => GlobalPureWhittaker L true W ξ (em n.le_succ (rationalToAdelicGL₄ k _ q.out) * g))
    (h0 : ∀ ξ ∈ Pif D.d.P, ∀ g, MemLocalCompactSubgroups L g → ser (GlobalPureWhittaker L true W ξ) g = 0) : False := by
  choose x hx hx' using fun u => (L u).sup1
  obtain ⟨X, hX1, hX2⟩ := ex_X (fun u => emb n.le_succ (x u)) D.S
  have hX : IsEmbeddedAtRamifiedPlaces D.S x X := ⟨hX1, hX2⟩
  obtain ⟨ξ0, hξ0, h10⟩ := UnitaryConverseTheorem.exists_one H.lf
  obtain ⟨R, hR⟩ := SymplecticTransfer.exists_reps_left (CellEstimates.MirabolicSeriesAndConstantTerms.rowGrp (n + 1) 0 k)
  have hτ : ∀ {ξ} (hξ : ξ ∈ Pif D.d.P) (q : RationalUnipotentQuotient k n) a,
      term D.S (wA L W x) (kk n) ξ a 1 (eqQ R q) = GlobalPureWhittaker L true W ξ (em n.le_succ (rationalToAdelicGL₄ k _ q.out) * gA D.S X a) := fun hξ q a => by
    rw [term_eq, wg hX hξ, em_rat]
    rfl
  have := UnitaryConverseTheorem.whittakerCoefficientFormula_holds k D.S (n + 1) D.d.P (by omega) H.lf (LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK k) (wA L W x) (MirabolicCosetRepresentatives R) (Pif D.d.P : Set _) (kk n)
    (isWhittaker_automorphicFunction H hX hξ0 h10) (isReps_mirabolicCosetRepresentatives hR) (Submodule.span_eq _) (by simp [kk])
    (fun ξ hξ => ⟨locallyUniformAbsConv_of_comp (eqQ R) (continuous_gA _ _) (hτ hξ) (hc ξ hξ), fun a => by
      rw [← (eqQ R).tsum_eq]
      simp only [hτ hξ]
      exact U_zero H hξ (h0 ξ hξ) _⟩)
  unfold wA at this
  refine mul_ne_zero h1 (Finset.prod_ne_zero_iff.2 fun u hu => ?_) this
  simpa using hx u
theorem globalPureWhittaker_add_apply (ξ η : GLFiniteAdeles k (n + 1) → ℂ) (b g) : GlobalPureWhittaker L b W (ξ + η) g = GlobalPureWhittaker L b W ξ g + GlobalPureWhittaker L b W η g := by
  simp only [GlobalPureWhittaker, Pi.add_apply]; ring
theorem globalPureWhittaker_smul_apply (c : ℂ) (ξ : GLFiniteAdeles k (n + 1) → ℂ) (b g) : GlobalPureWhittaker L b W (c • ξ) g = c * GlobalPureWhittaker L b W ξ g := by
  simp only [GlobalPureWhittaker, Pi.smul_apply, smul_eq_mul]; ring
end FontaineMazurTheory.Cp.ConverseAutomorphicFunction
end
end
