import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.TestVectors.SizeBounds

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Growth.WhittakerTestVectors
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Main.Top
open GeneralLinearForms.ReductionTheory (NK)
open GeneralLinearForms.ConverseTheoremPreliminaries (IsTrivialOffPlaces nm)
open GeneralLinearForms.WhittakerRays (IsUnramifiedCharacterOff InCuspidalClass act Ofs)
open GeneralLinearForms.GodementJacquet (hh)
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m n : ℕ}
open GeneralLinearForms.LocalLevelBound (IsWhittakerNormalForm IsFixedByLastRowCongruence Ord Row)
open GeneralLinearForms.LocalZetaFunction (HasScalarZetaCoefficients)
open GeneralLinearForms.WhittakerRays (spn)
open GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂ (adelicBlockEmbed_localEmbed comm1)
open GeneralLinearForms.Proofs₂.GammaRecurrenceRelation (localEmbedding_supported_singleton on_mul)
open GeneralLinearForms.GodementJacquet (localMatrixSize)
open GeneralLinearForms.ConverseTheoremPreliminaries (RationalUnipotentCosets)

theorem embed_diagonal_eq_diagonal_snoc {R : Type} [CommRing R] (t : Fin m → Rˣ) : up m.le_succ (dg t) = dg (Fin.snoc t 1) := by
  ext a b
  rw [((reductionTheory_matrix_holds R _).up m m.le_succ _).2.2.2.2]
  cases a using Fin.lastCases <;> cases b using Fin.lastCases <;> simp [dg, diagonal_apply, Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm]

omit [AdeleTopologyProperties k] in
theorem embed_mem_omega_max {C : ℝ} {o : G k m} (h : o ∈ BoundedEntriesSet₂ C) : up m.le_succ o ∈ BoundedEntriesSet₂ (max C 1) := by
  have : ∀ o : G k m, (∀ a b, o.val a b ∈ box C) → ∀ a b, (up m.le_succ o).val a b ∈ box (max C 1) := fun o h a b => by
    rw [((reductionTheory_matrix_holds _ _).up m m.le_succ _).2.2.2.2]
    split_ifs
    exacts [⟨(h _ _).1.trans (le_max_left ..), (h _ _).2⟩, ⟨by simp, fun v => by simp⟩, ⟨by simp, fun v => by simp⟩]
  exact fun a b => ⟨this o (fun a b => (h a b).1) a b, this o⁻¹ (fun a b => (h a b).2) a b⟩

theorem exists_level_rightTranslate (x : G k n) : ∃ M₀, IsModulus₂ Set.univ M₀ ∧ ∀ M (w : AdelicBoundedContinuous k n), IsIntegralAdele₂ M.val → Lev Set.univ M w → Lev Set.univ (M₀ * M) (RightTranslationOperator₂ x w) := by
  have A := adelicAnalysis_aux_three_holds k n
  have z1 : ∀ v, 1 ≤ localMatrixSize v (gv v x) ^ 2 := fun v => one_le_pow₀ (le_max_left ..)
  choose τ τ0 τ1 using fun v : Pl k => small v (inv_pos.2 (zero_lt_one.trans_le (z1 v)))
  obtain ⟨M₀, h, e⟩ := exists_modulus_with_components (eventually_cofinite.1 (A.ae x)).toFinset τ fun v _ => ⟨norm_pos_iff.1 (τ0 v), (τ1 v).le.trans (inv_le_one_of_one_le₀ (z1 v))⟩
  refine ⟨M₀, TestVectorModel.univ h, fun M w iM l y g hy => ?_⟩
  have e1 : glInfiniteComponent y = 1 := Units.ext (by simpa [sub_eq_zero] using hy.1)
  simpa [RightTranslationOperator₂, mul_assoc] using l (x⁻¹ * y * x) (g * x) ⟨by simp [e1], fun _ h => (h trivial).elim, fun v => by
    rw [map_mul, map_mul, map_inv]
    refine (conjugation_law (gv v x) ?_ (iM v) (hy.2.2 v)).1
    rw [Units.val_mul, map_mul, norm_mul, ← mul_assoc]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    by_cases hv : gv v x ∈ KO v n
    · simpa [GodementJacquet.AdelicHeight.szv_eq_one_of_mem_KO A v _ hv] using h.2.1 v
    · rw [e v (by simpa using hv), ← le_inv_mul_iff₀ (zero_lt_one.trans_le (z1 v)), mul_one]; exact (τ1 v).le⟩

theorem omega1 (li : St_lie k) (nb : SobolevNormRules k) (ct : St_count k) (m b : ℕ) {N} (C : ℕ → ℝ) (hN : IsModulus₂ Set.univ N) (x : G k (m + 1)) (c : ℝ) : ∃ (b' : ℕ) (C' : ℝ),
    ∀ t Ω (w : AdelicBoundedContinuous k (m + 1)) (h : G k m), ∀ o ∈ BoundedEntriesSet₂ 2, IsSmoothCuspidalOfLevel N t w → -c ≤ lnd (up m.le_succ h) → 1 / 4 ≤ ‖w (up m.le_succ h * o * x)‖ → (∀ r, IsSobolevNormLe r (pinf t.val) (C r) w) → 0 ≤ Ω →
      (∀ g, ‖co 1 0 w g‖ ≤ Ω * (Real.exp (-ln t) * hh g) ^ b) → 1 ≤ C' * Real.exp (-ln t) ^ b' * Ω := by
  have A := adelicAnalysis_aux_three_holds k (m + 1)
  have O := reduction_theory_aux_two k (m + 1)
  have R := smooth_vectors_aux_one k (m + 1)
  have L := adelic_analysis_logarithm_statement k
  have Ht := s_GodementJacquet_St_ht k (m + 1)
  have MA := reductionTheory_matrix_holds (Ad k) (m + 1)
  have H0 := fun g => zero_lt_one.trans_le (Ht.one g).1
  have hm := fun g => (Ht.one g).2.2.2
  choose H hH using fun C => (O.cpt C).exists_bound_of_continuousOn Ht.cont.continuousOn
  replace hH : ∀ C, ∀ o ∈ BoundedEntriesSet₂ C, hh o ≤ |H C| := fun C o h => (le_abs_self _).trans ((hH C o h).trans (le_abs_self _))
  obtain ⟨D, hD⟩ := adelic_analysis_aux_one k
  obtain ⟨M₀, h₀, lc⟩ := exists_level_rightTranslate x
  obtain ⟨C₀, iw⟩ := (reduction_theory_iwasawa k m).1
  obtain ⟨-, B₀, -, -, -, -, -, -, -, -, ⟨C₂, hB₀⟩, un, -⟩ := reduction_theory_aux_three k m 0
  obtain ⟨l₀, hl⟩ := (O.cpt (max C₀ 1)).exists_bound_of_continuousOn O.lnd.1.continuousOn
  obtain ⟨s, Cs, sum⟩ := ct.sum (m + 1)
  obtain ⟨b₁, C₁, tor⟩ := ct.tor (m + 1) (c + l₀)
  obtain ⟨r, B, ga⟩ := smooth_function_gauge_estimates k (m + 1) 1 D ((m + 1 : ℕ) * max C₀ 1 * 2) (b₁ * (b + 2 * s)) one_ne_zero hD
  obtain ⟨Cp, pn⟩ := nb.pn m r
  obtain ⟨E, hE⟩ : ∃ E, E = |B| * (|C 0| + |Cp| * (nm (glInfiniteComponent x) ^ (2 * r) * |C r|)) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = |H (max C₂ 1)| * (|C₁| * Real.exp (-ln (M₀ * N * D⁻¹)) ^ b₁) * |H (max C₀ 1)| := ⟨_, rfl⟩
  refine ⟨b₁ * (b + 2 * s) + r + b, 16 * Cs ^ 2 * (F ^ (b + 2 * s) * E * (|H 2| * hh x) ^ b), fun t Ω w h o ho ⟨cu, sw, bx, lv⟩ hc big nw Ω0 all => ?_⟩
  obtain ⟨u, u1, u2⟩ := exists_fin t
  have iu : IsIntegralAdele₂ (N * u).val := fun v => by simpa [u2] using mul_le_one₀ (hN.2.1 v) (norm_nonneg _) (bx.2 v)
  have iM : IsIntegralAdele₂ (M₀ * (N * u)).val := fun v => by rw [Units.val_mul, map_mul, norm_mul]; exact mul_le_one₀ (h₀.2.1 v) (norm_nonneg _) (iu v)
  have lφ := lc _ w iu (lv.lev bx.2 fun v => by simp [u2])
  have pi : ∀ u : (Ad k)ˣ, pinf u.val = 1 → pinf (u⁻¹).val = 1 := fun u h => by simpa [h] using (map_mul pinf u.val (u⁻¹).val).symm
  have mM : IsModulus₂ Set.univ (M₀ * (N * u) * D⁻¹) := ⟨by simp [h₀.1, hN.1, u1, pi D hD.1],
    fun v => by rw [Units.val_mul, map_mul, norm_mul]; exact mul_le_one₀ (iM v) (norm_nonneg _) (hD.2.1 v), fun _ h => (h trivial).elim⟩
  have eM : Real.exp (-ln (M₀ * (N * u) * D⁻¹)) ≤ Real.exp (-ln (M₀ * N * D⁻¹)) * Real.exp (-ln t) := by
    have := L.le (t * u⁻¹) 1 ⟨by simpa [pi u u1] using bx.1, fun v => by simp [u2, (t.isUnit.map (pv v)).ne_zero]⟩
    have e := L.mul (t * u⁻¹) u
    rw [← Real.exp_add, Real.exp_le_exp]; simp only [L.mul _ D⁻¹, L.mul M₀, L.mul N]; simp at this e; linarith
  have c1 : 1 ≤ Real.exp (-ln t) := by simpa using prod_box bx ∅
  obtain ⟨sφ, pφ⟩ := R.sm (RightTranslationOperator₂ (x * (jE (glInfiniteComponent x))⁻¹)) _ (fun y => by
    rw [← R.mul.2, ← R.mul.2]; exact congrArg RightTranslationOperator₂ (A.ext _ _ (by simp [(A.jE _).1]) fun v => by simp [(A.jE _).2])) ((li.sm _ w sw).2.1 (glInfiniteComponent x))
  have p1 := (pφ r).trans (mul_le_mul (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ => by simp [R.nrm]) (pn _ _ ((li.sm _ w sw).2.1 _)
    (nb.mv _ _ _ _ _ (glInfiniteComponent x) sw norm_one.le (.inr rfl) (nb.inv _ _ t _ w sw bx (nw r)))) (Real.iSup_nonneg fun _ => by positivity) zero_le_one)
  rw [← ContinuousLinearMap.mul_apply, ← R.mul.2, inv_mul_cancel_right] at sφ p1
  have p0 : 0 ≤ pN r (RightTranslationOperator₂ x w) := Real.iSup_nonneg fun _ => by positivity
  have n0 : 0 ≤ nm (glInfiniteComponent x) := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have Cr := DerivativeWords.nonneg_of_sobolevBound (nw r)
  have cr := one_le_pow₀ (n := r) c1
  have p2 : B * (‖RightTranslationOperator₂ x w‖ + pN r (RightTranslationOperator₂ x w)) ≤ E * Real.exp (-ln t) ^ r := by
    rw [hE, mul_assoc, add_mul, R.nrm]
    refine mul_le_mul (le_abs_self _) (add_le_add ((DerivativeWords.norm_le_of_sobolevBound (nw 0)).trans ((le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) cr)))
      (p1.trans ?_)) (by positivity) (abs_nonneg _)
    rw [abs_of_nonneg Cr, one_mul, mul_assoc, mul_assoc, mul_comm (C r)]; gcongr; exact le_abs_self _
  have iφ : IsInvariantRationalUnipotentFromRow (m + 1) (RightTranslationOperator₂ x w) := fun γ g h => (congrArg w (mul_assoc ..)).trans (cu.1 γ _ h)
  have rt' := (s_Rw_St_co1 k (m + 1) 1).rt 0 w x
  generalize Real.exp (-ln t) = c' at *
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = F ^ (b + 2 * s) * E * (|H 2| * hh x) ^ b * c' ^ (b₁ * (b + 2 * s) + r + b) * Ω := ⟨_, rfl⟩
  have key : ∀ γ : RationalUnipotentCosets k m, ∃ δ, Uni δ ∧ ‖co 1 0 w (up m.le_succ (rat γ.out) * (up m.le_succ h * o * x))‖ ≤
      √Q * (hh (rat (up m.le_succ (δ * γ.out)) * up m.le_succ h) ^ s)⁻¹ := fun γ => by
    obtain ⟨y, o₁, τ, hy, h₁, e⟩ := iw (rat γ.out * h)
    obtain ⟨⟨δ, hδ⟩, h₂, -⟩ := un y ⟨hy, by simp⟩
    refine ⟨δ, hδ.1, ?_⟩
    have ur : ∀ γ : GL (Fin m) k, rat (up m.le_succ γ) = up m.le_succ (rat γ) := ((reductionTheory_matrix_holds k _).map _ _).2.1 m _
    have uy := Proofs₂.LocalLevelBoundColumnInvariance.uni_up s_converseTheoremPreliminaries_St_base hy
    have e1 : up m.le_succ (rat γ.out) * up m.le_succ h = up m.le_succ y * dg (Fin.snoc τ 1) * up m.le_succ o₁ := by rw [← map_mul, e, map_mul, map_mul, embed_diagonal_eq_diagonal_snoc]
    have e2 : rat (up m.le_succ (δ * γ.out)) * up m.le_succ h = up m.le_succ (rat δ * y) * dg (Fin.snoc τ 1) * up m.le_succ o₁ := by
      simp only [ur, map_mul, mul_assoc, e1]
    have a1 := all (rat (up m.le_succ (δ * γ.out)) * up m.le_succ h * o * x)
    have a2 := ga _ iφ 0 _ (Fin.snoc τ 1) _ uy ((O.mul _ 2 _ (embed_mem_omega_max h₁)).2 o ho)
    have a3 := congrArg lnd e1
    rw [← ur, O.lnd.2.1, O.lnd.2.1, O.lnd.2.1, O.lnd.2.2, lnd.eq_1 (up _ y), (MA.z0 _).2.2.2.2.2.2 uy, show ln (1 : (Ad k)ˣ) = 0 by simpa using L.mul 1 1] at a3
    rw [show co 1 0 (RightTranslationOperator₂ x w) _ = _ from rt' _, ← mul_assoc, ← e1] at a2
    conv_lhs at a1 => rw [map_mul, map_mul, mul_assoc, mul_assoc, mul_assoc, (s_Rw_St_co2 k _ 1 w cu.1 0).1 _ _
      (((reductionTheory_matrix_holds k _).z0 _).1.1 (Proofs₂.LocalLevelBoundColumnInvariance.uni_up s_converseTheoremPreliminaries_St_base hδ.1)), ur]
    simp only [← mul_assoc] at a1 ⊢
    generalize co 1 0 w _ = W at a1 a2
    have Y0 := H0 (rat (up m.le_succ (δ * γ.out)) * up m.le_succ h)
    by_cases W0 : W = 0
    · rw [W0, norm_zero]; positivity
    rw [Finset.prod_pow] at a2
    have P1 := fun s => Finset.prod_le_prod_of_subset_of_one_le₀ (f := fun i => 1 + ‖pinf (rt (Fin.snoc τ 1) i).val‖) (s := s)
      (t := {i : Fin (m + 1) | 0 ≤ i.val ∧ i.val + 1 < m + 1})
    generalize (∏ i : Fin (m + 1) with 0 ≤ i.val ∧ i.val + 1 < m + 1, (1 + ‖pinf (rt (Fin.snoc τ 1) i).val‖)) = P at a2 P1
    have p1 : 1 ≤ P := by simpa using P1 ∅
    have a4 := tor (Fin.snoc τ 1) _ P (by linarith [(abs_le.1 (hl _ (embed_mem_omega_max h₁))).2]) mM p1 fun i => by
      by_cases hi : i.val + 1 < m + 1
      · refine ⟨?_, fun v => by simpa using a2.2 v _ iM (fun y g hy => lφ y g ⟨hy.1, fun w hw => (hw trivial).elim, hy.2.2⟩) W0 i (Nat.zero_le _) hi⟩
        rw [Units.val_mul, map_mul, mM.1, one_mul]
        exact le_trans (by simp) (P1 {i} (by simpa using hi) (fun _ _ => by positivity) (by simp))
      · rw [show i = Fin.last m from Fin.ext (by simp; omega), show rt _ _ = 1 by simp [rt], mul_one]; exact ⟨by rw [mM.1, norm_one]; exact p1, mM.2.1⟩
    have a5 : hh (rat (up m.le_succ (δ * γ.out)) * up m.le_succ h) ≤ F * (c' * P) ^ b₁ :=
      calc _ ≤ |H (max C₂ 1)| * (|C₁| * (Real.exp (-ln (M₀ * N * D⁻¹)) * c' * P) ^ b₁) * |H (max C₀ 1)| := by
            rw [e2]
            exact (hm _ _).trans (mul_le_mul ((hm _ _).trans (mul_le_mul (hH _ _ (embed_mem_omega_max (hB₀ h₂))) (a4.trans (by gcongr; exact le_abs_self _)) (H0 _).le (abs_nonneg _)))
              (hH _ _ (embed_mem_omega_max h₁)) (H0 _).le (by positivity))
        _ = _ := by rw [hF]; ring
    have a6 := (hm _ x).trans (mul_le_mul_of_nonneg_right ((hm _ o).trans (mul_le_mul_of_nonneg_left (hH _ o ho) Y0.le)) (H0 x).le)
    replace a1 := a1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (by positivity) (H0 _).le) (mul_le_mul_of_nonneg_left a6 (by positivity)) b) Ω0)
    replace a2 := (a2.1 sφ).trans p2
    generalize hh (rat (up m.le_succ (δ * γ.out)) * up m.le_succ h) = Y at Y0 a1 a5 ⊢
    have := H0 x
    have F0 : 0 ≤ F := by rw [hF]; positivity
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    refine Real.le_sqrt_of_sq_le ?_
    calc _ = ‖W‖ * (‖W‖ * Y ^ (2 * s)) := by ring
      _ ≤ Ω * (c' * (Y * |H 2| * hh x)) ^ b * (‖W‖ * Y ^ (2 * s)) := by gcongr
      _ = Ω * (c' * |H 2| * hh x) ^ b * (‖W‖ * Y ^ (b + 2 * s)) := by ring
      _ ≤ Ω * (c' * |H 2| * hh x) ^ b * (‖W‖ * (F * (c' * P) ^ b₁) ^ (b + 2 * s)) := by gcongr
      _ = Ω * (c' * |H 2| * hh x) ^ b * (F * c' ^ b₁) ^ (b + 2 * s) * (‖W‖ * P ^ (b₁ * (b + 2 * s))) := by ring
      _ ≤ Ω * (c' * |H 2| * hh x) ^ b * (F * c' ^ b₁) ^ (b + 2 * s) * (E * c' ^ r) := by gcongr
      _ = Q := by rw [hQ]; ring
  choose δ hδ key using key
  have fs : ∀ T : Finset (RationalUnipotentCosets k m), ∑ γ ∈ T, ‖co 1 0 w (up m.le_succ (rat γ.out) * (up m.le_succ h * o * x))‖ ≤ √Q * Cs := fun T => by
    refine (Finset.sum_le_sum fun γ _ => key γ).trans ?_
    rw [← Finset.mul_sum, ← Finset.sum_image (f := fun γ => (hh (rat γ * up m.le_succ h) ^ s)⁻¹) (g := fun γ : RationalUnipotentCosets k m => up m.le_succ (δ γ * γ.out)) fun γ _ γ' _ e => ?_]
    · exact mul_le_mul_of_nonneg_left (sum ..) (Real.sqrt_nonneg _)
    have e' : δ γ * γ.out = δ γ' * γ'.out := Units.ext (Matrix.ext fun a b => by
      simpa [-map_mul, -Units.val_mul, ((reductionTheory_matrix_holds k _).up m m.le_succ _).2.2.2.2] using congrArg (·.val a.castSucc b.castSucc) e)
    rw [← γ.out_eq, ← γ'.out_eq]
    refine Quotient.sound (QuotientGroup.rightRel_apply.2 ?_)
    rw [show γ'.out * γ.out⁻¹ = (δ γ')⁻¹ * δ γ by rw [mul_inv_eq_iff_eq_mul, mul_assoc, e', inv_mul_cancel_left]]
    exact mul_mem (inv_mem (Subgroup.subset_closure (hδ γ'))) (Subgroup.subset_closure (hδ γ))
  have sm := summable_of_sum_le (fun _ => norm_nonneg _) fs
  rw [s_EisensteinSums_St_expS k m 1 .univ w one_ne_zero (fun _ _ _ _ => trivial) w.continuous (fun γ g _ => cu.1 γ g ((reductionTheory_matrix_holds k _).z0 γ).2.2.2.2.1)
    (fun p hp hpm g _ => s_Rw_St_co3 k (m + 1) 1 w cu p g hp (Nat.lt_succ_of_le hpm)) _ trivial sm] at big
  have := pow_le_pow_left₀ (by norm_num) (big.trans ((norm_tsum_le_tsum_norm sm).trans (sm.tsum_le_of_sum_le fs))) 2
  rw [mul_pow, Real.sq_sqrt (by have := H0 x; rw [hQ, hE, hF]; positivity), hQ] at this
  linarith

variable (k)
theorem s_omega (li : St_lie k) (nb : SobolevNormRules k) (ct : St_count k) : St_omega k := by
  intro m N b C hN
  have L := adelic_analysis_logarithm_statement k
  obtain ⟨K, c, hK, sie⟩ := s_Rk_siegelSetReduction k (m + 1)
  obtain ⟨T, -, hT⟩ := hK.elim_nhds_subcover (fun x => (· * x⁻¹) ⁻¹' BoundedEntriesSet₂ 2) fun x _ =>
    (continuous_mul_const _).continuousAt.preimage_mem_nhds (by simpa using (reduction_theory_aux_two k _).nhd)
  choose b' C' H using fun x => omega1 li nb ct m b C hN x (m * c)
  refine ⟨∑ x ∈ T, b' x, ∑ x ∈ T, |C' x|, fun η t Ω w hη ce cs half nw all => ?_⟩
  have c1 : 1 ≤ Real.exp (-ln t) := by simpa using prod_box cs.2.2.1 ∅
  have Ω0 : 0 ≤ Ω := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (all 1)) (by have := ((s_GodementJacquet_St_ht k _).one (1 : G k (m + 1))).1; positivity)
  obtain ⟨g, hg⟩ : ∃ g, 1 / 4 ≤ ‖w g‖ := by_contra fun h => by
    linarith [(w.norm_le (C := 1 / 4) (by norm_num)).2 fun g => (not_le.1 (not_exists.1 h g)).le]
  obtain ⟨γ, y, hy, hκ⟩ := sie g
  obtain ⟨x, hx, ho⟩ := Set.mem_iUnion₂.1 (hT hκ)
  refine (H x t Ω w (dg fun i => zr k (y i.castSucc - y (Fin.last m))) _ ho cs ?_ ?_ nw Ω0 all).trans ?_
  · let l : (Ad k)ˣ →* Multiplicative ℝ := .mk' (fun x => .ofAdd (ln x)) L.mul
    rw [lnd, ((reductionTheory_matrix_holds _ _).up m _ _).1, (reductionTheory_matrix_holds _ m).dg.2.1, show ln _ = ∑ i, ln _ from map_prod l ..]
    exact le_trans (by simp) (Finset.sum_le_sum (f := fun _ => -c) fun i _ => by rw [(L.zr _).1]; linarith [hy i.castSucc _ (Fin.le_last _)])
  · have e : (dg fun i => zr k (y i) : G k (m + 1)) = blockScalarDiagonal (m + 1) (zr k (y (Fin.last m))) * up m.le_succ (dg fun i => zr k (y i.castSucc - y (Fin.last m))) := by
      rw [embed_diagonal_eq_diagonal_snoc, (reductionTheory_matrix_holds _ _).dg.2.2.1, ← (reductionTheory_matrix_holds _ _).dg.1]
      refine congrArg dg (funext fun i => ?_)
      cases i using Fin.lastCases <;> simp [← L.zr'.2, Nat.lt_succ_iff]
    refine hg.trans_eq (Eq.symm ?_)
    rw [← one_mul ‖_‖, ← hη.2 (zr k (y (Fin.last m))), ← norm_mul, ← ce, mul_assoc, inv_mul_cancel_right, ← mul_assoc, ← e, mul_inv_cancel_left,
      cs.1.1 γ g ((reductionTheory_matrix_holds k _).z0 γ).2.2.2.2.1]
  · gcongr
    exacts [(le_abs_self _).trans (Finset.single_le_sum (f := fun x => |C' x|) (fun _ _ => abs_nonneg _) hx), Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx]

end GeneralLinearForms.Growth.WhittakerTestVectors
