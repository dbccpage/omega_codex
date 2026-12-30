import Gln.AutomorphicForms.GeneralLinear.Proofs.HarishChandraFunction.Majorization
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.IdeleNorms.SpecialLinearClosed

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal NNReal Topology Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.HarishChandraFunction_xi
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.GodementJacquet.MatrixIwasawaIntegration GeneralLinearForms.ReductionTheory Metric

theorem ruzsa {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul G] (m : Measure G) [m.IsMulLeftInvariant] (J W : Set G) (hW : MeasurableSet W)
    (hM : m (J * W) ≠ ⊤) (h0 : m W ≠ 0) : ∃ F : Finset G, F.card * m W ≤ m (J * W) ∧ ∀ y ∈ J, ∃ x ∈ F, ∃ w ∈ W, ∃ w' ∈ W, y = x * w * w'⁻¹ := by
  let P : ℕ → Prop := fun k => ∃ F : Finset G, F.card = k ∧ ↑F ⊆ J ∧ (F : Set G).PairwiseDisjoint fun x => (x⁻¹ * ·) ⁻¹' W
  have hb : ∀ F : Finset G, ↑F ⊆ J → ((F : Set G).PairwiseDisjoint fun x => (x⁻¹ * ·) ⁻¹' W) → F.card * m W ≤ m (J * W) := by
    intro F h1 h2
    have := measure_biUnion_finset (μ := m) h2 fun x _ => measurable_const_mul x⁻¹ hW
    simp only [measure_preimage_mul, Finset.sum_const, nsmul_eq_mul] at this
    rw [← this]
    refine measure_mono (Set.iUnion₂_subset fun x hx y hy => ⟨x, h1 hx, _, hy, by simp⟩)
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt h0 hM
  obtain ⟨F, hF, h1, h2⟩ : P (Nat.findGreatest P N) := Nat.findGreatest_spec (m := 0) (Nat.zero_le N) ⟨∅, rfl, by simp, by simp⟩
  refine ⟨F, hb F h1 h2, fun y hy => ?_⟩
  by_contra hc
  push Not at hc
  obtain ⟨w0, hw0⟩ := nonempty_of_measure_ne_zero h0
  have hyF : y ∉ F := fun h => hc y h w0 hw0 w0 hw0 (by simp)
  have g1 : ↑(insert y F) ⊆ J := by rw [Finset.coe_insert]; exact Set.insert_subset hy h1
  have g2 : ((insert y F : Finset G) : Set G).PairwiseDisjoint fun x => (x⁻¹ * ·) ⁻¹' W := by
    rw [Finset.coe_insert]
    refine h2.insert fun x hx _ => Set.disjoint_left.2 fun z hz hz' => hc x hx _ hz' _ hz (by simp)
  have g3 : P (Nat.findGreatest P N + 1) := ⟨_, by rw [Finset.card_insert_of_notMem hyF, hF], g1, g2⟩
  rcases le_or_gt (Nat.findGreatest P N + 1) N with h | h
  · exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) h g3
  · have := hb _ g1 g2
    rw [Finset.card_insert_of_notMem hyF, hF] at this
    exact absurd (hN.trans_le ((mul_le_mul_left (by exact_mod_cast h.le) _).trans this)) (lt_irrefl _)

variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] {n d : ℕ}
variable {μ : Measure K} {Kp : ∀ n, Subgroup (GL (Fin n) K)}

abbrev SL (n : ℕ) (K : Type) [Field K] := (GeneralLinearGroup.det : GL (Fin n) K →* Kˣ).ker

omit [MeasurableSpace K] [BorelSpace K] in
theorem sl_tr (m : Measure (SL n K)) [m.IsHaarMeasure] (U : Set (GL (Fin n) K)) (hU : IsCompact U) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ x : GL (Fin n) K, m {h | x⁻¹ * h.1 ∈ U} ≤ c := by
  have hemb : Topology.IsClosedEmbedding (Subtype.val : SL n K → GL (Fin n) K) := SpecialLinearClosed.sl_closed.isClosedEmbedding_subtypeVal
  have : BorelSpace (SL n K) := ⟨rfl⟩
  refine ⟨_, ((hemb.isCompact_preimage (hU.inv.mul hU)).measure_lt_top (μ := m)).ne, fun x => ?_⟩
  rcases Set.eq_empty_or_nonempty {h : SL n K | x⁻¹ * h.1 ∈ U} with h | ⟨h0, h⟩
  · simp [h]
  refine le_trans (measure_mono fun g hg => ?_) (measure_preimage_mul m h0⁻¹ _).le
  exact ⟨(x⁻¹ * h0.1)⁻¹, by simpa using h, _, hg, by simp⟩

theorem vol (L : LF μ d Kp) (m : Measure (SL n K)) [m.IsHaarMeasure] (U : Set (GL (Fin n) K)) (hU : IsCompact U) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ a, m {h | ∃ κ ∈ Kp n, ∃ u ∈ U, h.1 = κ * dg a * u} * ENNReal.ofReal (E a ^ d) ≤ C := by
  have := L.haar
  have := nuH L n
  obtain ⟨ε, ε0, hε⟩ := nhds_basis_closedBall.mem_iff.1 (emb.isOpen_range.mem_nhds ⟨(1 : GL (Fin n) K), rfl⟩)
  set V : Set (GL (Fin n) K) := e ⁻¹' closedBall (e 1) ε with hV
  have cV : IsCompact V := emb.isInducing.isCompact_preimage' (isCompact_closedBall _ _) hε
  have mV : ∀ g : GL (Fin n) K, (∀ i j, ‖g.val i j - (1 : Matrix _ _ K) i j‖ ≤ ε) → g ∈ V := fun g h =>
    mem_closedBall_iff_norm.2 ((pi_norm_le_iff_of_nonneg ε0.le).2 fun i => (pi_norm_le_iff_of_nonneg ε0.le).2 fun j => h i j)
  obtain ⟨c, c0, hc⟩ := le_nu (d := d) (μ := μ) V cV
  obtain ⟨c', c1, hc'⟩ := sl_tr m _ ((cV.mul cV.inv).mul hU)
  have hM := (((L.cpt n).1.mul cV).measure_lt_top (μ := nu d μ)).ne
  have b0 : μ (closedBall 0 ε) ≠ 0 := (measure_closedBall_pos _ _ ε0).ne'
  have b1 : μ (closedBall 0 ε) ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  set q := c * (μ (closedBall 0 ε) ^ n) ^ n with hq
  have q0 : q ≠ 0 := mul_ne_zero c0 (pow_ne_zero _ (pow_ne_zero _ b0))
  refine ⟨c' * nu d μ ((Kp n : Set _) * V) / q, ENNReal.div_ne_top (ENNReal.mul_ne_top c1 hM) q0, fun a => ?_⟩
  set B : Set (Mx n K) := Set.univ.pi fun i => Set.univ.pi fun j => closedBall (e (1 : GL (Fin n) K) i j) (min 1 (‖(a i).val‖ / ‖(a j).val‖) * ε) with hB
  have mB : ∀ g : GL (Fin n) K, e g ∈ B → ∀ i j, ‖g.val i j - (1 : Matrix _ _ K) i j‖ ≤ min 1 (‖(a i).val‖ / ‖(a j).val‖) * ε :=
    fun g h i j => mem_closedBall_iff_norm.1 (h i trivial j trivial)
  have B1 : B ⊆ closedBall (e 1) ε := fun x h =>
    mem_closedBall_iff_norm.2 ((pi_norm_le_iff_of_nonneg ε0.le).2 fun i => (pi_norm_le_iff_of_nonneg ε0.le).2 fun j =>
      (mem_closedBall_iff_norm.1 (h i trivial j trivial)).trans (mul_le_of_le_one_left ε0.le (min_le_left _ _)))
  have B2 : muM μ n n B = ENNReal.ofReal (E a ^ d) * (μ (closedBall 0 ε) ^ n) ^ n := by
    have : ∀ i j, μ (closedBall (e (1 : GL (Fin n) K) i j) (min 1 (‖(a i).val‖ / ‖(a j).val‖) * ε)) =
        ENNReal.ofReal (min 1 (‖(a i).val‖ / ‖(a j).val‖) ^ d) * μ (closedBall 0 ε) := by
      intro i j
      rcases min_choice 1 (‖(a i).val‖ / ‖(a j).val‖) with h | h <;> rw [h]
      · simpa using ball_meas L _ 1 one_ne_zero ε
      · rw [← norm_div]; exact ball_meas L _ _ (div_ne_zero (a i).ne_zero (a j).ne_zero) ε
    rw [muM, hB, Measure.pi_pi]
    simp only [Measure.pi_pi, this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [E, ← Finset.prod_pow, ENNReal.ofReal_prod_of_nonneg fun i _ => pow_nonneg (Finset.prod_pos fun j _ => mpos a i j).le _]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_pow, ENNReal.ofReal_prod_of_nonneg fun j _ => pow_nonneg (mpos a i j).le _]
  have mW : MeasurableSet (e ⁻¹' B : Set (GL (Fin n) K)) :=
    me.measurable (MeasurableSet.univ_pi fun i => MeasurableSet.univ_pi fun j => measurableSet_closedBall)
  have WV : e ⁻¹' B ⊆ V := Set.preimage_mono B1
  have W1 := hc _ WV mW
  rw [Set.image_preimage_eq_of_subset (B1.trans hε), B2, mul_left_comm, ← hq] at W1
  have E0 : ENNReal.ofReal (E a ^ d) ≠ 0 := (ENNReal.ofReal_pos.2 (pow_pos (E_pos a) _)).ne'
  have KW : nu d μ ((Kp n : Set _) * e ⁻¹' B) ≤ nu d μ ((Kp n : Set _) * V) := measure_mono (Set.mul_subset_mul_left WV)
  obtain ⟨F, hF, hF'⟩ := ruzsa (nu d μ) (Kp n) _ mW (ne_top_of_le_ne_top hM KW) fun h => (mul_ne_zero E0 q0) (le_zero_iff.1 (h ▸ W1))
  have cj : ∀ w : GL (Fin n) K, e w ∈ B → (dg a)⁻¹ * w * dg a ∈ V := fun w hw => mV _ fun i j => by
    have e1 : ((dg a)⁻¹ * w * dg a).val i j - (1 : Matrix _ _ K) i j = (w.val i j - (1 : Matrix _ _ K) i j) * ((a j).val / (a i).val) := by
      rw [Units.val_mul, Units.val_mul, ModulusCharacterTriangular.diagonalUnit_val₉, ModulusCharacterTriangular.diagonalUnit_inv_val₃, mul_diagonal, diagonal_mul, Units.val_inv_eq_inv_val, one_apply]
      have := (a i).ne_zero
      split_ifs with h
      · subst h; field_simp
      · field_simp; ring
    have p1 := BruhatCellMinorBound.npos a i
    have p2 := BruhatCellMinorBound.npos a j
    rw [e1, norm_mul, norm_div, ← le_div_iff₀ (by positivity)]
    refine (mB w hw i j).trans ((mul_le_mul_of_nonneg_right (min_le_right _ _) ε0.le).trans (le_of_eq ?_))
    field_simp
  have S1 : m {h | ∃ κ ∈ Kp n, ∃ u ∈ U, h.1 = κ * dg a * u} ≤ F.card * c' := by
    calc _ ≤ m (⋃ x ∈ F, {h : SL n K | (x * dg a)⁻¹ * h.1 ∈ V * V⁻¹ * U}) := by
          refine measure_mono ?_
          rintro h ⟨κ, hκ, u, hu, e1⟩
          obtain ⟨x, hx, w, hw, w', hw', rfl⟩ := hF' κ hκ
          refine Set.mem_biUnion hx ⟨_, ⟨_, cj w hw, _, Set.inv_mem_inv.2 (cj w' hw'), rfl⟩, u, hu, ?_⟩
          simp only [e1]; group
      _ ≤ ∑ x ∈ F, c' := (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun x _ => hc' _)
      _ = _ := by simp
  rw [ENNReal.le_div_iff_mul_le (Or.inl q0) (Or.inr (ENNReal.mul_ne_top c1 hM))]
  calc _ ≤ F.card * c' * ENNReal.ofReal (E a ^ d) * q := by gcongr
    _ = c' * (F.card * (ENNReal.ofReal (E a ^ d) * q)) := by ring
    _ ≤ c' * (F.card * nu d μ (e ⁻¹' B)) := by gcongr
    _ ≤ _ := mul_le_mul_right (hF.trans KW) _

end GeneralLinearForms.Proofs₂.HarishChandraFunction_xi
