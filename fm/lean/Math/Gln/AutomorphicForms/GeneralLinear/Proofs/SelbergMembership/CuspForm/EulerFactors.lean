import Gln.AutomorphicForms.GeneralLinear.Proofs.SelbergMembership.CuspForm.ArchimedeanParameters
import Gln.AutomorphicForms.GeneralLinear.Proofs.FunctionalEquationLevel.FiniteOrder
import Gln.AutomorphicForms.GeneralLinear.Proofs.FunctionalEquationLevel.Growth.Part01
import Gln.AutomorphicForms.GeneralLinear.Proofs.FunctionalEquationLevel.Growth.NonvanishingProducts
import Gln.AutomorphicForms.GeneralLinear.Proofs.StandardEntire.Entire

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SelbergMembership_one
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.SelbergMembership GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

variable {k : Type} [Field k] [NumberField k]

def ep (β : Multiset ℂ) : ℂ[X] := (β.map fun z => 1 - Polynomial.C z * X).prod

theorem eval_ep_eq_eul (β : Multiset ℂ) (x : ℂ) : (ep β).eval x = eulerFactorPolynomial β x := by
  induction β using Multiset.induction_on with
  | empty => simp [ep, eulerFactorPolynomial]
  | cons w γ ih => simp only [ep, eulerFactorPolynomial, Multiset.map_cons, Multiset.prod_cons, eval_mul] at ih ⊢; rw [ih]; simp

theorem qs_eq_exp_neg_log_mul (v : Pl k) (hq : 2 ≤ q v) (s : ℂ) : qs v s = exp (-(Real.log (q v) * s)) := by
  unfold qs
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (by linarith : q v ≠ 0)), ← Complex.ofReal_log (by linarith)]; congr 1; ring

theorem conj_one_div_q_mul_qs (v : Pl k) (hq : 2 ≤ q v) (s : ℂ) : conj (1 / (q v * qs v s)) = qs v (1 - conj s) := by
  have e : (q v : ℂ) = exp (Real.log (q v)) := by rw [← Complex.ofReal_exp, Real.exp_log (by linarith)]
  rw [qs_eq_exp_neg_log_mul v hq, qs_eq_exp_neg_log_mul v hq]
  generalize Real.log (q v) = x at e
  rw [e, ← Complex.exp_add, one_div, ← Complex.exp_neg, ← Complex.exp_conj]
  congr 1; simp; ring

theorem eul_ne (v : Pl k) (hq : 2 ≤ q v) (β : Multiset ℂ) (h : ∀ z ∈ β, ‖z‖ ≤ 1) (s : ℂ) (hs : 0 < s.re) : eulerFactorPolynomial β (qs v s) ≠ 0 := by
  refine Multiset.prod_ne_zero fun hm => ?_
  obtain ⟨z, hz, e⟩ := Multiset.mem_map.1 hm
  have h1 : ‖qs v s‖ < 1 := by
    unfold qs; rw [LevelFunctionalEquation₃.nrm _ hq]
    exact Real.exp_lt_one_iff.2 (by have := Real.log_pos (by linarith : 1 < q v); nlinarith)
  have h2 : ‖z * qs v s‖ = 1 := by rw [← sub_eq_zero.1 e, norm_one]
  rw [norm_mul] at h2
  nlinarith [h z hz, norm_nonneg z, norm_nonneg (qs v s)]

theorem ht_le (v : Pl k) (hq : 2 ≤ q v) (z : ℂ) (h : ht v z ≤ 0) : ‖z‖ ≤ 1 := by
  have h1 := Real.log_pos (by linarith : 1 < q v)
  unfold ht at h
  rw [div_le_iff₀ h1, zero_mul] at h
  exact (Real.log_nonpos_iff (norm_nonneg z)).1 h

theorem core (hq1 : NumberFieldPlaces.St_q1) (h3 : NumberFieldPlaces.St_q3) (ok : RankinSelbergIntegrals.St_ok0) (heb : ArchimedeanWhittakerIntegrals.GammaFactorsEntireGaussianDecay) (hz : WhittakerExponentBound.CharacterValuesInfinite) (hGA : ArchimedeanParameters.GodementJacquetRamifiedTwist) (hdir : Rq.St_dir) (hpf : PairGroupings.CuspidalPairFactorData) (hU : SatakeUniqueness.SatakeParametersUnique₂) (hinf : ArchimedeanParameters.RealInfinitesimalCharacterUnique)
    (hsd : ArchimedeanParameters.St_sd) (harR : ArchimedeanParameters.TotallyRealArchimedeanIdentification) (hcs : ArchimedeanParameters.St_cs) (hmod : ArchimedeanModels.PrincipalSeriesModelExists) (hlcF : GodementJacquet.AdicCompletionProperMeasure) (hfe : FunctionalEquationLevel.StandardFunctionalEquationAnyLevel) (descentField2 : FunctionalEquationLevel.St_gam) (helz : EisensteinSums.RealGammaFactorsNoZerosFar) (foq : ArchimedeanConverse.FiniteOrderInStripsOfMulExpType) (hea : EulerProductPoles.AllFieldsEulerProductRules)
    (gam : SelbergMembership.St_gam) (loc : SelbergMembership.St_loc) [IsTotallyReal k] [AdeleTopologyProperties k] (f : Form k) (S : Finset (Pl k)) (a : Sys k) (hPar : Par f S a) (hr : ∀ v ∈ S, ∀ z, Ray v f z → ht v z ≤ 0)
    (ha : ∀ v ∉ S, ∀ z ∈ a v, ‖z‖ ≤ 1) (hI : ∀ τ, ∃ (g : Form k) (l : Multiset ℂ), Same f g ∧ RamanujanSelberg.HasInfinitesimalCharacter τ g.φ l ∧ ∀ z ∈ l, HasHalfIntegerRealPart z) (H : ℂ → ℂ) (u : ℝ) (m : ℕ) (hHd : Differentiable ℂ H)
    (hPF : PairGroupings.IsZeroFreePairContinuation S a one H u m) (hm : m = 0 ∨ (u = 0 ∧ S = ∅)) : ∃ β F, (∀ v ∉ S, β v = a v) ∧ IsSelbergEulerProduct (Module.finrank ℚ k * f.n) β F := by
  obtain ⟨μ, hμ⟩ := hsd.1
  obtain ⟨A, hA⟩ := harR k
  obtain ⟨B, hB⟩ := hfe k μ A hμ
  have hq := (hq1 k).1
  obtain ⟨M, 𝒰, -, hCS, hne, -⟩ := hcs k f S a hPar
  obtain ⟨L, hL, -⟩ := hmod k ℝ μ (k →+* ℂ) A 1 f M 𝒰 hμ (Or.inl rfl) hCS hne
  have hEig : Eigen f := (S.finite_toSet.eventually_cofinite_notMem).mono fun v hv => ⟨a v, hPar v (by simpa using hv)⟩
  choose μ' hμ' using fun v : Pl k => (hlcF k v).2.1
  choose c P Q β C j hG hR hP hβ hray hC hE using fun v => @loc k _ _ _ v (μ' v) (hμ' v) f hEig
  obtain ⟨hFO, c₁, b, -, hFE⟩ := hB f S a L μ' c P Q H u m hPar hL hμ' (fun v _ => ⟨hG v, hR v, hP v⟩) hHd hPF
  obtain ⟨κ, β₀, hκ, hgm⟩ := descentField2 k μ A f S a L hμ hPar hL
  obtain ⟨ν, c₀, hν, hν0, hc₀, hg⟩ := gam (∑ i, (L i : Multiset CharacterEntry)) κ β₀ hκ (by
      intro x hx
      obtain ⟨τ, -, hx⟩ := Multiset.mem_sum.1 hx
      obtain ⟨g, l, h1, h2, h4⟩ := hI τ
      refine h4 _ ?_
      rw [hzL hq1 hU hinf μ A f g L hμ (fun n τ e => (hA n τ).2 e) hL h1 τ l h2]
      exact Multiset.mem_map_of_mem _ hx)
    (by rw [EL_sum_eq_prod, ER_sum_eq_prod]; exact hgm) (analyticOrderAt_gamma_factor_le hq1 h3 ok heb hz hGA hdir hpf μ A f S a L hμ hPar hL)
  have hcard : ν.card = Module.finrank ℚ k * f.n := by
    rw [hν, Multiset.card_sum]
    simp only [Multiset.coe_card, hL.1, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [NumberField.Embeddings.card k ℂ]
  rw [← EL_sum_eq_prod, ← ER_sum_eq_prod] at hFE
  have hb1 : ∀ v ∈ S, ∀ z ∈ β v, ‖z‖ ≤ 1 := fun v hv z hz => ht_le v (hq v) z (hr v hv z (hray v z hz))
  have E0 : ∀ s : ℂ, 0 < s.re → ∏ v ∈ S, LevelFunctionalEquation₃.pq (q v) (ep (β v)) s ≠ 0 := fun s hs => Finset.prod_ne_zero_iff.2 fun v hv => by
    unfold LevelFunctionalEquation₃.pq; rw [eval_ep_eq_eul]; exact eul_ne v (hq v) _ (hb1 v hv) s hs
  obtain ⟨⟨-, -, hEu⟩, -, hnz⟩ := hPF
  obtain ⟨G, dG, hGE, hEq⟩ := pure H _ _ _ _ (fun s => ∏ v ∈ S, LevelFunctionalEquation₃.pq (q v) (ep (β v)) s) ν c₀ c₁ (∏ v ∈ S, C v) (∑ v ∈ S, j v * Real.log (q v)) b u m hHd (FunctionalEquationGrowth.differentiable_prod_eval_cpow hq S Q) (heb ℝ _).1
    (LevelFunctionalEquation₃.prod_diff S _ fun v => LevelFunctionalEquation₃.differentiable_polynomial_cpow _ (hq v) _) (fun h0 => hnz 1 (by simp) (congrFun h0 1)) (FunctionalEquationGrowth.prod_eval_cpow_ne_zero hq S Q fun v _ => (hR v).1)
    (by rw [EL_sum_eq_prod]; exact (FunctionalEquationGrowth.far_ne helz fun i => (L i : Multiset CharacterEntry)).1) E0 hν0 hc₀ (Finset.prod_ne_zero_iff.2 fun v _ => hC v) hFE (by
      intro s
      have x : exp (-(((∑ v ∈ S, j v * Real.log (q v) : ℝ) : ℂ) * s)) = ∏ v ∈ S, qs v s ^ j v := by
        push_cast
        rw [Finset.sum_mul, ← Finset.sum_neg_distrib, Complex.exp_sum]
        refine Finset.prod_congr rfl fun v _ => ?_
        rw [qs_eq_exp_neg_log_mul v (hq v), ← Complex.exp_int_mul]; congr 1; ring
      rw [x]
      simp only [FunctionalEquationLevel.pe, st, LevelFunctionalEquation₃.pq, eval_ep_eq_eul, map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v _ => ?_
      have := hE v (qs v s) (by rw [qs_eq_exp_neg_log_mul v (hq v)]; exact Complex.exp_ne_zero _)
      rw [conj_one_div_q_mul_qs v (hq v)] at this
      exact this) hg (hm.imp id fun h => ⟨h.1, fun s => by simp [h.2]⟩)
  have p2 : ∀ s : ℂ, (s - 1 - (u : ℂ) * I) ^ m = (s - 1) ^ m := fun s => by rcases hm with rfl | ⟨rfl, -⟩ <;> simp
  refine ⟨fun v => if v ∈ S then β v else a v, fun s => G s / (s - 1) ^ m, fun v hv => if_neg hv, ⟨f.n, fun v => ?_⟩, fun v z => ?_, ?_, fun s hs h1 => ?_, m, G, ?_, fun s h1 => ?_, hcard ▸ hEq⟩
  · simp only; split_ifs with hv
    · exact hβ v
    · exact (hPar v hv).1.le
  · simp only; split_ifs with hv
    · exact hb1 v hv z
    · exact ha v hv z
  · have h1 := (hea k).congr S _ (fun v => eulerFactorPolynomial (if v ∈ S then β v else a v)) _ _ (fun v hv => by rw [if_neg hv]; exact congrArg eulerFactorPolynomial (StandardEntireGluing.tensor_singleton_one₄ _)) (fun _ _ => rfl) hEu
    refine (hea k).congr ∅ _ _ _ _ (fun _ _ => rfl) (fun s hs => ?_) ((hea k).less ∅ S _ _ (by simp) h1)
    have h2 := E0 s (by linarith)
    have h4 : ∏ v ∈ S \ ∅, (eulerFactorPolynomial (if v ∈ S then β v else a v) (qs v s))⁻¹ = (∏ v ∈ S, LevelFunctionalEquation₃.pq (q v) (ep (β v)) s)⁻¹ := by
      rw [Finset.sdiff_empty, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun v hv => ?_
      rw [if_pos hv]; unfold LevelFunctionalEquation₃.pq; rw [eval_ep_eq_eul]; rfl
    rw [h4, p2, ← hGE s]
    field_simp
  · refine div_ne_zero (fun h0 => hnz s hs ?_) (pow_ne_zero _ (sub_ne_zero.2 h1))
    rw [← hGE s, h0, zero_mul]
  · refine LevelFunctionalEquation₃.strip foq S _ (fun v => LevelFunctionalEquation₃.differentiable_polynomial_cpow _ (hq v) (ep (β v))) (fun v => LevelFunctionalEquation₃.exists_norm_pq_le_mul_exp _ (hq v) _) (fun v hv => ⟨1, Finset.prod_ne_zero_iff.1 (E0 1 (by simp)) v hv⟩) G dG ?_
    rw [show (fun s => G s * ∏ v ∈ S, LevelFunctionalEquation₃.pq (q v) (ep (β v)) s) = H from funext hGE]
    exact hFO
  · have := pow_ne_zero m (sub_ne_zero.2 h1)
    simp only; field_simp

end GeneralLinearForms.Proofs₂.SelbergMembership_one
