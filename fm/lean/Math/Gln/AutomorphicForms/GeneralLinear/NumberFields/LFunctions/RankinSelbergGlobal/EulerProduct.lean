import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergGlobal.Unfolding
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RiemannHypothesis.CriticalLine

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal

noncomputable section
namespace GeneralLinearForms.Pairs
namespace Euler
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.Main.Top
open GeneralLinearForms.RankinSelbergIntegrals (HasAllGauges)

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {n m : ℕ}
open Proofs₂.EulerProductAllPlaces Proofs₂.RankinSelbergWhittakerCutoff
open GeneralLinearForms.RankinSelbergIntegrals (padWithZeros)
open GeneralLinearForms.WhittakerRays (IsUnramifiedCharacterOff)

theorem product (S : Finset (Pl K)) {H : G K n → ℂ} {E : Pl K → ℂ} (hH : Measurable H) (hZ : IsInvariantUnipotentTrivialColumns 0 H) (hI : Integrable H (qm K n 0)) (hM : Multipliable fun v : {v // v ∉ S} => (E v)⁻¹)
    (hE : ∀ v ∉ S, ∃ (ϖ : (v.adicCompletion K)ˣ) (c : (Fin n → ℤ) → ℂ), Unif v ϖ ∧ (∀ g (l : Fin n → ℤ), gv v g ∈ KO v n → H (finitePlaceEmbedding v (dg fun j => ϖ ^ l j) * g) = c l * H g) ∧
      ∀ g L, gv v g ∈ KO v n → H g ≠ 0 → HasSum (fun l => c l * (q v : ℂ) ^ twoRhoPairing l) L → L * E v = 1) :
    ∫ g, H g ∂qm K n 0 = (∏' v : {v // v ∉ S}, (E v)⁻¹) * ∫ g in {g | ∀ v ∉ S, NK v g}, H g ∂qm K n 0 := by
  have hcl : ∀ v : {v // v ∉ S}, IsClopen {g : G K n | NK v.1 g} := fun v => by
    obtain ⟨ϖ, c, hϖ, -⟩ := hE v.1 v.2
    exact isClopen_unipotentCompact reduction_theory_first_euler_statement v.1 ϖ hϖ
  have hU : ∀ v y g, Uni y → H (finitePlaceEmbedding v y * g) = H g := fun v y g hy => hZ _ _ (((reductionTheory_matrix_holds _ n).z0 _).2.1.1 (Proofs₂.IntegralEulerProduct.emb_uni _ y hy))
  have hK : ∀ v y (g : G K n), y * gv v g ∈ KO v n → gv v (finitePlaceEmbedding v y * g) ∈ KO v n := fun v y g h => by rwa [map_mul, ((adelicAnalysis_aux_three_holds K n).jF v y).2.1]
  have hs : ∀ (T : Finset {v // v ∉ S}) (v : {v // v ∉ S}), v ∉ T → ∫ g in IwasawaSetAtPlaces S n T, H g ∂qm K n 0 = (E v.1)⁻¹ * ∫ g in IwasawaSetAtPlaces S n (insert v T), H g ∂qm K n 0 := by
    intro T v hv
    obtain ⟨ϖ, c, hϖ, hr, hL⟩ := hE v.1 v.2
    have h1 := step adelicAnalysis_aux_three_holds reductionTheory_matrix_holds reduction_theory_first_euler_statement S H hH hZ hI hcl T v hv ϖ c hϖ (by
      rintro g l ⟨y, hy, hk⟩
      rw [← hU _ y g hy, ← hr _ l (hK _ y g hk), ← hU _ _ _ (unipotent_diag_conj hy fun j => ϖ ^ l j)]
      congr 1
      simp only [map_mul, map_inv]; group)
    by_cases h0 : ∫ g in IwasawaSetAtPlaces S n (insert v T), H g ∂qm K n 0 = 0
    · simp only [h0, mul_zero] at h1 ⊢
      exact h1.unique hasSum_zero
    obtain ⟨g, hg, h⟩ : ∃ g ∈ IwasawaSetAtPlaces S n (insert v T), H g ≠ 0 := by
      by_contra! h
      exact h0 (setIntegral_eq_zero_of_forall_eq_zero h)
    obtain ⟨y, hy, hk⟩ := hg v (Finset.mem_insert_self _ _)
    have h2 := h1.mul_right (∫ g in IwasawaSetAtPlaces S n (insert v T), H g ∂qm K n 0)⁻¹
    simp only [mul_inv_cancel_right₀ h0] at h2
    have h3 := hL _ _ (hK _ y g hk) (by rwa [hU _ y g hy]) h2
    rw [← eq_inv_of_mul_eq_one_left h3, inv_mul_cancel_right₀ h0]
  have hp : ∀ T : Finset {v // v ∉ S}, ∫ g, H g ∂qm K n 0 = (∏ v ∈ T, (E v.1)⁻¹) * ∫ g in IwasawaSetAtPlaces S n T, H g ∂qm K n 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp [IwasawaSetAtPlaces]
    | insert v T hv ih => rw [ih, hs T v hv, Finset.prod_insert hv]; ring
  exact tendsto_nhds_unique (tendsto_const_nhds.congr hp) (Tendsto.mul hM.hasProd (lim S H hH hI hcl))

theorem shintani {c : K} {S : Finset (Pl K)} (hU : IsUnramifiedCharacterOff c S) {v : Pl K} (hv : v ∉ S) {ϖ} (hϖ : Unif v ϖ) {a : Multiset ℂ} (ha : ∀ z ∈ a, ‖z‖ = 1) :
    ∃ s : (Fin n → ℤ) → ℂ, ∀ (φ : AdelicBoundedContinuous K n) g, IsInvariantRationalUnipotentFromRow n φ → Sat v φ a → gv v g ∈ KO v n → (co c 0 φ g ≠ 0 → Pieri a s ∧ s 0 = 1) ∧
      ∀ l, co c 0 φ (finitePlaceEmbedding v (dg fun j => ϖ ^ l j) * g) = s l / (√(q v) : ℂ) ^ twoRhoPairing l * co c 0 φ g := by
  obtain ⟨D, hD⟩ := adelic_analysis_aux_one K
  obtain ⟨s, hs⟩ := s_Rw_St_fac K n c D v ϖ a hD hϖ (Multiset.prod_ne_zero fun h => by simpa using ha 0 h)
  refine ⟨s, fun φ g h1 h2 h3 => ?_⟩
  simpa only [Proofs₂.RankinSelbergPairLocalFactors.diagonalGL_fun_one, one_mul] using hs φ S _ g h1 h2 (by simpa using hv) (Proofs₂.EisensteinShintaniFormula.base_one hU hD) h3

omit [AdeleTopologyProperties K] in
theorem row {α : Type} [Zero α] (hm : 0 < m) {Φ : (Fin m → Ad K) → α} {v : Pl K} (h : ∀ x, Φ x = if ‖pv v ∘ x‖ ≤ 1 then Φ (x - ev v ∘ pv v ∘ x) else 0) {ϖ} (hϖ : Unif v ϖ)
    {g : G K m} (hg : gv v g ∈ KO v m) (l : Fin m → ℤ) : Φ (lastRow₄ (finitePlaceEmbedding v (dg fun j => ϖ ^ l j) * g)) = if 0 ≤ lastEntry l then Φ (lastRow₄ g - ev v ∘ pv v ∘ lastRow₄ g) else 0 := by
  have B := adelic_analysis_basis_statement K
  have C := adelicAnalysis_aux_three_holds K m
  have M := reductionTheory_matrix_holds (Ad K) m
  rw [h]
  refine if_congr ?_ (congrArg Φ (funext fun i => B.ext _ _ ?_ fun w => ?_)) rfl
  · rw [← lastRow_localComponent M, map_mul, (C.jF v _).2.1, pi_norm_le_iff_of_nonneg zero_le_one, norm_lastRow_mul_integralGL_le_one_iff B C (reductionTheory_matrix_holds _ _) _ _ hg, norm_lastRow_dg_le_one_iff_lst_nonneg B hm hϖ]
  · have := congrFun (lastRow_infiniteComponent M (finitePlaceEmbedding v (dg fun j => ϖ ^ l j) * g)) i
    rw [map_mul, (C.jF v _).1, one_mul, lastRow_infiniteComponent M] at this
    simpa [(B.ev _ _).1] using this.symm
  · by_cases e : w = v
    · subst e; simp [(B.ev _ _).2.1]
    · have := congrFun (lastRow_localComponent M w (finitePlaceEmbedding v (dg fun j => ϖ ^ l j) * g)) i
      rw [map_mul, (C.jF v _).2.2 w e, one_mul, lastRow_localComponent M] at this
      simpa [(B.ev _ _).2.2 w e] using this.symm

theorem co_zero (c : K) (p : ℕ) (g : G K n) : co c p (0 : AdelicBoundedContinuous K n) g = 0 := norm_le_zero_iff.1 ((Unfold.norm_co c p 0 g).trans_eq norm_zero)

omit [AdeleTopologyProperties K] in
theorem weight {v : Pl K} {ϖ} (hϖ : Unif v ϖ) (κ : ℝ) (s : ℂ) (l : Fin m → ℤ) : exp ((s - κ) * lnd (finitePlaceEmbedding v (dg fun j => ϖ ^ l j) : G K m)) = (((q v ^ κ : ℝ) : ℂ) * qs v s) ^ ∑ j, l j := by
  have hq : 0 < q v := two_pos.trans_le ((numberFieldPlaces_residueCard_holds K).1 v)
  rw [Proofs₂.IntegralEulerProduct.logNormDet_embedding (adelic_analysis_basis_statement K) (adelicAnalysis_aux_three_holds K m) (adelic_analysis_logarithm_statement K) v hq ϖ hϖ, qs, cpow_def_of_ne_zero (ofReal_ne_zero.2 hq.ne'), Real.rpow_def_of_pos hq,
    ofReal_exp, ← exp_add, ← exp_int_mul, ← ofReal_log hq.le]
  congr 1; push_cast; ring

end Euler
open Euler GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top GeneralLinearForms.RankinSelbergIntegrals in
theorem s_euler (K : Type) [Field K] [NumberField K] [AdeleTopologyProperties K] : St_euler K := by
  intro n m le Φ φ' S a b c s hm h hU hs H
  have T := Unfold.tow (le := le) h c
  have hl := Unfold.measurable_logNormDet (K := K) (m := m)
  have hc : WhittakerRays.IsUnramifiedCharacterOff (c.val : K) S := by
    rcases Int.units_eq_one_or c with rfl | rfl
    · simpa using hU
    · simpa using Proofs₂.ZetaIntegralOneSide.unramified_neg₂ hU
  have n0 : (1 : ℝ) ≤ n := by exact_mod_cast hm.trans_le le
  refine Euler.product S (E := fun u => eulerFactorPolynomial (ten (a u) (b u)) (qs u s)) ((T.meas 0 hm).mul (by fun_prop)) (fun y g hy => ?_) (Unfold.integrable hm h c hs)
    (Link.G.conv (n := n * m) (a := fun u => ten (a u) (b u)) (fun u hu => ⟨?_, fun z hz => ?_⟩) (by linarith)) fun u hu => ?_
  · have M := reductionTheory_matrix_holds (Ad K) m
    have := T.invariantZ 0 hm y g ((M.z0 y).2.2.1.1 ((M.z0 y).2.1.2 hy))
    unfold Unfold.tower at this
    rw [unfolded, this, (reduction_theory_aux_two K m).lnd.2.1, Proofs₂.IntegralEulerProduct.logNormDet_eq_zero_of_unipotentStep (adelic_analysis_logarithm_statement K) M y hy, zero_add, unfolded]
  · rw [Proofs₂.DegreeOnePlaceParameters.card_multisetTensor₂, ((H u hu).1 0).1, (H u hu).2.1.1]
  · obtain ⟨x, hx, y, hy, rfl⟩ := Proofs₂.TraceMeansTensorWords.exists_mul_of_mem_ten hz
    rw [norm_mul, (H u hu).2.2.1 x (by simp [hx]), (H u hu).2.2.1 y (by simp [hy]), one_mul]
  obtain ⟨ha, hb, h1, h2⟩ := H u hu
  obtain ⟨ϖ, hϖ⟩ := (s_Ve_uniformiserAndDetCompatibility K m u).1
  obtain ⟨σ, hσ⟩ := shintani (n := n) hc hu hϖ (a := a u) fun z hz => h1 z (by simp [hz])
  obtain ⟨τ, hτ⟩ := shintani (n := m) (Proofs₂.ZetaIntegralOneSide.unramified_neg₂ hc) hu hϖ (a := b u) fun z hz => h1 z (by simp [hz])
  have ko : ∀ g : G K m, gv u g ∈ KO u m → gv u (up le g) ∈ KO u n := fun g hg => by
    rw [Proofs₂.WhittakerTestVectorFinitePart.gv_up_comm reductionTheory_matrix_holds]; exact up_mem_KO le hg
  refine ⟨ϖ, fun l => (if 0 ≤ lastEntry l ∨ m < n then σ (padWithZeros n l) / (√(q u) : ℂ) ^ twoRhoPairing (padWithZeros n l) * (τ l / (√(q u) : ℂ) ^ twoRhoPairing l) * 1 ^ ∑ j, l j else 0) *
    (((q u ^ (((n : ℝ) - m) / 2) : ℝ) : ℂ) * qs u s) ^ ∑ j, l j, hϖ, fun g l hg => ?_, fun g L hg h0 hL => ?_⟩
  · have e : Φ (lastRow₄ (finitePlaceEmbedding u (dg fun j => ϖ ^ l j) * g)) = if 0 ≤ lastEntry l ∨ m < n then Φ (lastRow₄ g) else 0 := by
      rcases le.lt_or_eq with lt | eq
      · rw [ite_eq_left (.inr lt), (h.lt lt).1, (h.lt lt).1 (lastRow₄ g)]
      · have := row hm (h2 eq) hϖ hg 0
        simp only [Pi.zero_apply, zpow_zero, Proofs₂.RankinSelbergPairLocalFactors.diagonalGL_fun_one, map_one, one_mul] at this
        rw [row hm (h2 eq) hϖ hg, this, ite_eq_left (show 0 ≤ lastEntry (0 : Fin m → ℤ) by simp [lastEntry])]
        simp [eq]
    have w := weight hϖ (((n : ℝ) - m) / 2) s l
    beta_reduce
    rw [unfolded, unfolded, e, (hτ φ' g h.second.1.1 hb hg).2, (reduction_theory_aux_two K m).lnd.2.1, ← w, map_mul, Proofs₂.RankinSelbergPairLocalFactors.up_jFin, Proofs₂.RankinSelbergPairLocalFactors.upperBlock_diagonalGL_zpow]
    split_ifs
    · rw [(hσ _ _ (h.first.2 _).1 (ha _) (ko g hg)).2]
      push_cast
      rw [mul_add, exp_add, _root_.one_zpow]; ring
    · simp only [co_zero, zero_mul]
  · obtain ⟨p1, p2⟩ := (hσ _ _ (h.first.2 _).1 (ha _) (ko g hg)).1 (left_ne_zero_of_mul (left_ne_zero_of_mul h0))
    obtain ⟨p3, p4⟩ := (hτ φ' g h.second.1.1 hb hg).1 (right_ne_zero_of_mul (left_ne_zero_of_mul h0))
    simpa only [one_mul] using s_RankinSelbergIntegrals_St_locP m n _ _ σ τ (q u) 1 (qs u s) L hm le (two_pos.trans_le ((numberFieldPlaces_residueCard_holds K).1 u)) p1 p3 p2 p4
      (by simpa only [mul_right_comm] using hL)

end GeneralLinearForms.Pairs
