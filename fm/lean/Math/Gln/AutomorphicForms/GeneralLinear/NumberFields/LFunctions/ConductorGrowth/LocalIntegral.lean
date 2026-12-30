import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ConductorGrowth.LocalIntegralSupport

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Growth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂ GeneralLinearForms.Main.Top
open GeneralLinearForms.ConverseTheoremPreliminaries (nm)
namespace RootExchange₄
open GeneralLinearForms.WhittakerRays (act)
variable {k : Type} [Field k] [NumberField k] {p : ℕ}
theorem superdiagSum_archEmbedding_eq (u : GL (Fin p) (EE k)) : sup 0 (jE u : G k p) = infiniteInclusion (sup 0 u) := by
  simp only [sup, map_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs with e
  · show (1 : Matrix _ _ (Ad k)) a b + infiniteInclusion (u.val a b - (1 : Matrix _ _ (EE k)) a b) = _
    rw [one_apply_ne (by omega), one_apply_ne (by omega), zero_add, sub_zero]
  · simp
theorem psi_cancel (x : Ad k) : psi x * psi (algebraMap k _ (-1) * x) = 1 := by
  rw [map_neg, map_one, neg_one_mul, psi_neg, mul_conj', (adelic_analysis_additive_character k).2.1]; simp
theorem act_sum {J : Type} [Fintype J] (y : J → G k p) (c : J → ℂ) (φ : G k p → ℂ) (g) : act (∑ j, Finsupp.single (y j) (c j)) φ g = ∑ j, c j * φ (g * y j) := by
  rw [act, ← Finsupp.sum_finsetSum_index (by simp) (by simp [add_mul])]
  exact Finset.sum_congr rfl fun j _ => Finsupp.sum_single_index (by simp)
end RootExchange₄

open RootExchange₄
open GeneralLinearForms.ReductionTheory (NK)
open GeneralLinearForms.Proofs₂.WhittakerTestVectorFinitePart (gv_up_comm ginf_up_comm)
theorem s_loc (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] : St_loc k := by
  intro m n h S D N t' η' γ φ' R hD un hN i' w1 fk
  have C := adelicAnalysis_aux_three_holds k (n + 1)
  have O := reduction_theory_aux_two k (n + 1)
  have P := adelic_analysis_additive_character k
  have h' := h.trans m.le_succ
  have cW := PairIntegralUnequalRank.co_cont s_Rw_St_co1 (-1) 0 φ'
  have l1 : lnd (1 : G k (n + 1)) = 0 := by simpa using O.lnd.2.2 1
  have lu : ∀ y : G k (n + 1), Uni y → lnd y = 0 := fun y a => IntegralEulerProduct.logNormDet_eq_zero_of_unipotentStep (adelic_analysis_logarithm_statement k) (reductionTheory_matrix_holds _ _) y (((reductionTheory_matrix_holds _ _).z0 y).2.1.1 a)
  obtain ⟨ε, M, ε0, -, hε⟩ := C.nhd' _ (inter_mem O.nhd (inter_mem (((cW.sub (continuous_const (y := 1))).norm.tendsto' 1 0 (by simp [w1])).eventually_le_const
    (show (0 : ℝ) < 1 / 4 by norm_num)) (((O.lnd.1.abs.const_mul (|R| + 1)).tendsto' 1 0 (by simp [l1])).eventually_le_const (show (0 : ℝ) < 1 / 5 by norm_num))))
  refine ⟨ε, ε0, fun 𝒜 bm => ?_⟩
  obtain ⟨J, _, _, u, N₁, m1, hu, cut⟩ := cutoff S hD (t' * D⁻¹ ^ n) (n + 1)
  set a : GL (Fin (n + 1)) (EE k) → ℂ := fun x => 𝒜 x * co (-1) 0 φ' (jE x) with ha
  set χ : G k (n + 1) → ℂ := fun g => (Fintype.card J : ℂ)⁻¹ * ∑ j, psi ((lastRow₄ g - lastRow₄ 1) ⬝ᵥ u j) with hχ
  have au : ∀ y x, Uni y → a (y * x) = a x := fun y x e => by
    simp only [ha, bm.eqv y x e, map_mul, co_uni (-1) i'.1.1 (show Uni (jE y) from IntegralEulerProduct.emb_uni _ y e), superdiagSum_archEmbedding_eq]
    linear_combination (𝒜 x * co (-1) 0 φ' (jE x)) * psi_cancel (infiniteInclusion (sup 0 y))
  have ca : Continuous fun g : G k (n + 1) => a (glInfiniteComponent g) := (bm.cont.mul (cW.comp C.cont.2.1)).comp C.cont.1
  have cχ : Continuous χ := continuous_const.mul (continuous_finsetSum _ fun j _ => P.2.2.1.comp (Continuous.dotProduct (Continuous.sub (by
    unfold lastRow₄; simp only [NearIdentityTestVectors.lst_eq_apply_last₂]; exact continuous_pi fun b => (reduction_theory_aux_five k _ 0).2.2.2 _ b) continuous_const) continuous_const))
  have p0 : psi (0 : Ad k) = 1 := by rw [← map_zero (algebraMap k (Ad k)), P.2.2.2.1]
  have χ1 : χ 1 = 1 := by simp [hχ, p0]
  have sa : ∀ x, 𝒜 x ≠ 0 → ∃ y σ, ∃ r : ℝ, Uni y ∧ x = y * σ ∧ 0 ≤ r ∧ 𝒜 σ = r ∧ jE σ ∈ BoundedEntriesSet₂ 2 ∧ ‖co (-1) 0 φ' (jE σ) - 1‖ ≤ 1 / 4 ∧
      (|R| + 1) * |lnd (jE x : G k (n + 1))| ≤ 1 / 5 := fun x e => by
    obtain ⟨y, σ, r, b1, b2, rfl, b3, b4⟩ := bm.supp x e
    have := hε (jE σ) ⟨by rwa [(C.jE σ).1], fun _ e => absurd trivial e, fun v => by simp [(C.jE σ).2]⟩
    exact ⟨y, σ, r, b1, rfl, b3, b4, this.1, this.2.1, by
      rw [map_mul, O.lnd.2.1, lu (jE y) (IntegralEulerProduct.emb_uni _ y b1), zero_add]; exact this.2.2⟩
  have D1 : ∀ v, ‖pv v (D⁻¹).val‖ ≤ 1 := hD.2.1
  have bb : ∀ g ∈ BB n D, ∃ y κ, Uni y ∧ glInfiniteComponent κ = 1 ∧ (∀ v, gv v κ ∈ KO v (n + 1)) ∧ g = y * (jE (glInfiniteComponent g) * (dd n D * κ * (dd n D)⁻¹)) ∧ lnd g = lnd (jE (glInfiniteComponent g) : G k (n + 1)) ∧
      (χ g = 0 ∨ χ g = 1 ∧ co (-1) 0 φ' g = psi (algebraMap k _ (-1) * sup 0 y) * co (-1) 0 φ' (jE (glInfiniteComponent g))) := fun g e => by
    obtain ⟨y, κ, b1, -, b2, b3, b4⟩ := decomposition_of_mem_supportSet hD e
    refine ⟨y, κ, b1, b2, b3, b4, ?_, ?_⟩
    · have := O.lnd.2.1 (dd n D) (dd n D)⁻¹
      rw [mul_inv_cancel, l1] at this
      refine (congrArg lnd b4).trans ?_
      simp only [O.lnd.2.1, lu y b1, EulerFactorisationIwasawaSplitting.logNormDet_eq_zero_of_integral (adelic_analysis_basis_statement k) (adelic_analysis_logarithm_statement k) κ b2 b3]
      linarith
    have r := norm_lastRow_component (D := D) (κ := κ) b1 (glInfiniteComponent g)
    rw [← b4] at r
    refine (cut (lastRow₄ g - lastRow₄ 1) fun v _ i => ?_).imp (fun e => by simp only [hχ, e, mul_zero]) fun e => ⟨by simp [hχ, e.1, -sub_dotProduct], ?_⟩
    · rw [r]
      refine mul_le_one₀ (pow_le_one₀ (norm_nonneg _) (D1 v)) (norm_nonneg _) ?_
      simpa [Matrix.one_apply, eq_comm] using (maximalCompact_le_congruence_one (b3 v)).2 (Fin.last n) i
    refine (congrArg _ b4).trans ((co_uni (-1) i'.1.1 b1 _).trans (congrArg _ (co_fix _ (fix_all φ'.continuous (fun v hv => (i'.2.2 v hv).2.1) (by simp [b2])
      (fun v hv => differentConj_mem_maximalCompact hD un hv (b3 v)) fun v hv g => ?_) _)))
    rw [map_mul (gv v), map_mul (gv v), map_inv (gv v), ← conj_jFin₂]
    refine fk v hv _ (b3 v) (fun i => ?_) g
    have := e.2 v hv i
    have n0 : 0 < ‖pv v (D⁻¹).val‖ := norm_pos_iff.2 ((D⁻¹).isUnit.map (pv v)).ne_zero
    rw [r, Units.val_mul, map_mul, norm_mul, Units.val_pow_eq_pow_val, map_pow, norm_pow, mul_comm] at this
    exact le_of_mul_le_mul_right (this.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one n0.le (D1 v) (Nat.sub_le n i)) (norm_nonneg _))) (pow_pos n0 _)
  obtain ⟨K, hK⟩ := (O.cpt 2).exists_bound_of_continuousOn ca.continuousOn
  have cF := cχ.mul ca
  have me := fun B (hB : MeasurableSet B) (sub : B ⊆ BB n D) => mellin_differentiable_integrableOn (K := K) cF hB (measure_conj_support_lt_top (fun i : Fin (n + 1) => D ^ (n - i.val)) ((n + 1 : ℕ) * 2 * 1)) fun g e ne => by
    obtain ⟨y, κ, b1, b2, b3, b4, b5, b6⟩ := bb g (sub e)
    obtain ⟨z, σ, r, c1, c2, -, -, c3, -, c4⟩ := sa (glInfiniteComponent g) (left_ne_zero_of_mul (right_ne_zero_of_mul ne))
    refine ⟨⟨_, (unipotent_conj_diagonal (fun i : Fin (n + 1) => D ^ (n - i.val)) (TestFunctionGauge.uni_inv reductionTheory_matrix_holds _ (TestFunctionGauge.uni_mul reductionTheory_matrix_holds _ _ b1
      (show Uni (jE z) from IntegralEulerProduct.emb_uni _ z c1)))).1, ?_⟩, ?_, by rw [b5]; nlinarith [abs_nonneg R, abs_nonneg (lnd (jE (glInfiniteComponent g) : G k (n + 1)))]⟩
    · have o : ∀ κ : G k (n + 1), glInfiniteComponent κ = 1 → (∀ v, gv v κ ∈ KO v (n + 1)) → ∀ i j, κ.val i j ∈ box 1 := fun κ d1 d2 i j =>
        ⟨by rw [show pinf (κ.val i j) = (glInfiniteComponent κ).val i j from rfl, d1, Units.val_one, one_apply]; split_ifs <;> simp, fun v => ((C.ko v _).1 (d2 v) i j).1⟩
      convert (O.mul 2 1 _ c3).2 κ fun i j => ⟨o κ b2 b3 i j, o κ⁻¹ (by simp [b2]) (fun v => by simpa using b3 v) i j⟩ using 1
      rw [c2, map_mul, mul_assoc (jE z), ← mul_assoc (jE σ), ← mul_assoc (jE σ), ← commute_archEmbedding (ginf_dd_eq_one hD)] at b4
      rw [b4]; unfold dd; group
    · rw [Pi.mul_apply, (b6.resolve_left (left_ne_zero_of_mul ne)).1, one_mul, c2, au z σ c1]
      simpa only [(C.jE σ).1] using hK _ c3
  have mB := (isClopen_supportSet (n := n) (D := D)).isOpen.measurableSet
  have mL : MeasurableSet {g : G k (n + 1) | 0 ≤ lnd g} := measurableSet_le measurable_const O.lnd.1.measurable
  refine ⟨N * N₁ * N₁, ∑ j, Finsupp.single (el (cl (n + 1) (u j))) ((Fintype.card J : ℂ)⁻¹ * psi (-(lastRow₄ 1 ⬝ᵥ u j))), _, _, ?_, fun y hy => ?_, (me _ mB subset_rfl).1,
    (me _ (mL.inter mB) Set.inter_subset_right).1, fun s hs => ?_, fun η α t φ₁ φ pr V it lv bu eφ => ?_⟩
  · exact ⟨by simp [hN.1, m1.1], IntegrabilityTorusMajorant.isIntegralAdele_mul (IntegrabilityTorusMajorant.isIntegralAdele_mul hN.2.1 m1.2.1) m1.2.1, fun v hv => by simp [hN.2.2 v hv, m1.2.2 v hv]⟩
  · obtain ⟨j, -, e⟩ := Finsupp.mem_support_finsetSum y hy
    rw [((Finsupp.mem_support_single _ _ _).1 e).1, el_cl_block]
    exact ⟨KirillovFinitePlaces.col_one _ _ fun i => (hu j i).1, fun v hv => KirillovFinitePlaces.col_one _ _ fun i => (hu j i).2.1 v hv⟩
  · refine nz (cF.mul (continuous_exp.comp (continuous_const.mul (continuous_ofReal.comp O.lnd.1)))) isClopen_supportSet ((me _ mB subset_rfl).2 s) (fun g e => ?_) (fun γ g hγ => ?_)
      (fun v => ⟨1, EulerFactorisationIwasawaSplitting.uni_one, by simp⟩) (by simp [χ1, ha, bm.one, w1, l1])
    · obtain ⟨y, κ, -, -, -, -, b5, b6⟩ := bb g e
      show 0 ≤ (χ g * a (glInfiniteComponent g) * exp (s * lnd g)).re
      by_cases d : 𝒜 (glInfiniteComponent g) = 0
      · simp [ha, d]
      obtain ⟨z, σ, r, c1, c2, r0, c3, -, c4, c5⟩ := sa _ d
      rcases b6 with b6 | b6
      · simp [b6]
      have := EulerFactorisationNonvanishing.re_lb c4 (w := s * lnd g) (by
        rw [norm_mul, norm_real, b5]; exact (mul_le_mul_of_nonneg_right (by linarith [le_abs_self R]) (norm_nonneg _)).trans c5)
      rw [b6.1, one_mul, c2, au z σ c1, ha]
      simp only [c3, mul_assoc, re_ofReal_mul]
      rw [add_sub_cancel] at this
      exact mul_nonneg r0 (by linarith)
    · have y1 : Uni (rat γ : G k (n + 1)) := (EulerFactorisationNonvanishing.uni_rat (reductionTheory_matrix_holds _ _) (reductionTheory_matrix_holds _ _) hγ).1
      refine if_congr ⟨fun e => by simpa using unipotent_mul_mem_supportSet (TestFunctionGauge.uni_inv reductionTheory_matrix_holds _ y1) e, unipotent_mul_mem_supportSet y1⟩ ?_ rfl
      show χ _ * a (glInfiniteComponent _) * exp (s * lnd _) = χ g * a (glInfiniteComponent g) * exp (s * lnd g)
      rw [map_mul, au (glInfiniteComponent (rat γ)) _ ((((reductionTheory_matrix_holds _ _).map _ pinf).2.2.2 _).2.2.2 0 (((reductionTheory_matrix_holds _ _).z0 _).2.1.1 y1)).1, O.lnd.2.1, lu _ y1, zero_add, hχ]
      simp only [lastRow_unipotent_mul₃ y1]
  have i1 := V.mem.1.1
  have key : ∀ g, co 1 0 φ (up h' g) = χ g * co 1 0 φ₁ (up h' g) := fun g => by
    obtain ⟨W, -, hW⟩ := (s_Rw_St_co1 k (m + 1) 1).clm 0
    have Q := reductionTheory_matrix_holds (Ad k) (m + 1)
    rw [← hW φ, show φ = ∑ j, ((Fintype.card J : ℂ)⁻¹ * psi (-(lastRow₄ 1 ⬝ᵥ u j))) • RightTranslationOperator₂ (el (cl (n + 1) (u j))) φ₁ by
      ext x; rw [eφ, act_sum, BoundedContinuousFunction.sum_apply]; rfl, map_sum, BoundedContinuousFunction.sum_apply, hχ, mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, BoundedContinuousFunction.smul_apply, hW, RankinSelbergUnfoldingValue.coeff_right_translate_apply s_Rw_St_co1, el_cl_block, (Q.cj _ h' g _).1, co_uni 1 i1 (Q.col _ _ 0).1.1,
      (Q.col _ _ 0).2.2, if_pos ⟨n.succ_pos, by omega⟩, (Q.cj _ h' g _).2, map_one, one_mul, sub_dotProduct, sub_eq_add_neg, P.1, smul_eq_mul]
    ring
  have e1 : co 1 0 φ 1 = co 1 0 φ₁ 1 := by simpa only [map_one, χ1, one_mul] using key 1
  have uj := RankinSelbergUnfoldingValue.upper_left_embedding_arch_embedding reductionTheory_matrix_holds C (adelicAnalysis_aux_three_holds k _) h'
  have fin : ∀ (s : ℂ) (X : Set (G k (n + 1))), MeasurableSet X → (∀ g ∈ X, co 1 0 φ₁ (up h' g) ≠ 0 → g ∈ BB n D) →
      ∫ g in X, ig h' 0 φ φ' s g ∂qm k _ 0 = co 1 0 φ 1 * ∫ g in X ∩ BB n D, χ g * a (glInfiniteComponent g) * exp (s * lnd g) ∂qm k _ 0 := fun s X mX e => by
    rw [setIntegral_eq_of_subset_of_forall_diff_eq_zero mX Set.inter_subset_left fun g d => by
      rw [ig, key, not_not.1 fun z => d.2 ⟨d.1, e g d.1 z⟩]; simp, ← integral_const_mul]
    refine setIntegral_congr_fun (mX.inter mB) fun g d => ?_
    obtain ⟨y, κ, b1, b2, b3, b4, -, b6⟩ := bb g d.2
    have : co 1 0 φ₁ (up h' g) = psi (sup 0 y) * (𝒜 (glInfiniteComponent g) * co 1 0 φ₁ 1) := by
      refine (congrArg (fun g => co 1 0 φ₁ (up h' g)) b4).trans ?_
      simp only [map_mul (up h') y, map_mul (up h') (jE _)]
      rw [co_uni 1 i1 ((uni_up h').2 b1), co_fix 1 (fix_up hD un h V b2 b3), ((reductionTheory_matrix_holds _ _).up _ h' y).2.2.2.1, map_one, one_mul, uj, ← bu _ 1 (map_one _), mul_one]
    simp only [ig, key, this, e1, ha]
    rcases b6 with b6 | b6
    · simp [b6]
    · rw [b6.2]
      linear_combination (χ g * 𝒜 (glInfiniteComponent g) * co 1 0 φ₁ 1 * co (-1) 0 φ' (jE (glInfiniteComponent g)) * exp (s * lnd g)) * psi_cancel (sup 0 y)
  refine ⟨fun κ g b c => ?_, e1, fun s => ⟨?_, fin s _ mL fun g d ne => supp hD un h V pr ne (.inr ⟨d, ?_⟩)⟩⟩
  · rw [eφ, act_sum, act_sum]
    exact Finset.sum_congr rfl fun j _ => congrArg _ (hasAnalyticLevel_columnTranslate hN.2.1 m1.2.1 it lv le_rfl h (fun i => (hu j i).2.2) κ g b c)
  · rw [fin s _ (s_RankinSelbergIntegrals_unipotentCompactSetClopen k _ S).isOpen.measurableSet fun g d ne => supp hD un h V pr ne (.inl d), 
      (Set.inter_eq_right (s := {g | ∀ v ∉ S, NK v g})).2 fun g d => nk_of_mem_BB hD un d]
    rfl
  · rw [← mul_inv_cancel_left (jE (glInfiniteComponent g)) g, map_mul, uj, bu _ _ (by rw [ginf_up_comm reductionTheory_matrix_holds]; simp [(C.jE _).1])] at ne
    obtain ⟨-, -, -, -, -, -, -, -, -, c⟩ := sa _ (left_ne_zero_of_mul ne)
    nlinarith [abs_nonneg R, abs_nonneg (lnd (jE (glInfiniteComponent g) : G k (n + 1))), le_abs_self (lnd (jE (glInfiniteComponent g) : G k (n + 1)))]

end GeneralLinearForms.Growth
