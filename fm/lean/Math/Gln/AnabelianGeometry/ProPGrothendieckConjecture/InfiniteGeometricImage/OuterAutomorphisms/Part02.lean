import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LengthBoundStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Layers.Orbits
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.TraceRigidity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Jets.PolynomialDegree
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.LeafAction.Cocycles

noncomputable section
namespace ProPGrothendieck.SO.H
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix ProPGrothendieck.IR ProPGrothendieck.SurfaceGroupOuterActions.C
open ProPGrothendieck.SurfaceGroupOuterActions (Fr Fam bc cb ntL continuous_combination_of_transformsBy bc_mulVec_apply mem_of_isClosed_of_generators_mem₄)
open scoped Classical
section
variable {p : ℕ} [Fact p.Prime] {X : Fr p}
theorem norm_trace_sub_pow_le_card_centralizer_mul {w} {Θ : Fam p X.E} (nt : SurfaceGroupOuterActions.IsNaturalTensorDerivation X.χ w Θ) (bn : BoundedByLength Θ) : ∃ (C : ℝ) (A : ℕ), ∀ (ι : Type) [Fintype ι] [DecidableEq ι] ρ φ (N : Subgroup X.Q) [N.Normal] L, SurfaceGroupOuterActions.TransformsBy ρ φ → SurfaceGroupOuterActions.IsHomBasisExtendedByZero N φ → IsDifferenceNilpotentLayer N L → ∃ ε : ℂ_[p], ∀ q, ∀ j ≥ 1,
    ‖(bc (ρ (X.j q)) * Θ ι ρ ^ j).trace - ε ^ j‖ ≤ ‖(Nat.card (Subgroup.centralizer {(q : X.Q ⧸ N)}) : ℂ_[p])‖ * (C * (L + 1) ^ A) ^ j := by
  have hs := hs_holds
  have pb := basisDualToPoints_holds
  have ha := layerCohomology_holds
  obtain ⟨C, A, hC⟩ := bn
  refine ⟨|C|, A, fun ι _ _ ρ φ N _ L t h ly => ?_⟩
  obtain ⟨st, -, -, cd, -⟩ := ha.2 p X ι ρ φ N t h
  have := Subgroup.quotient_finite_of_isOpen N h.1
  have := Fintype.ofFinite (X.Q ⧸ N)
  obtain ⟨d, ρ', φ', x, t', sp, hx, b⟩ := pb p X (leftAdditiveFunctions N ℚ_[p]) finiteDimensional_leftAdditiveFunctions fun f m => ⟨m.1, fun e => ⟨m.1.comp (X.con.2.2.comp (.prodMk_right e)), fun n u y => by
    simp only [Function.comp, map_mul, m.2 _ (st.2 e n u)]⟩⟩
  have U := unipotent_of_dual_basis_norm_le_one ly t' (fun k => (mem_leftAdditiveFunctions sp k).2) hx b
  have bd := hC _ ρ' (L + 1) t'.1 U
  obtain ⟨R, r⟩ := exists_translation_matrix sp hx
  obtain ⟨u, v, gen, tel⟩ := fox_exists_relation_difference_sum_eq_zero X.a X.b X.sf.2.1
  have m : ∀ c, cb φ' c ∈ leftAdditiveFunctions N ℂ_[p] := fun c => ⟨continuous_combination_of_transformsBy t' c, fun n o y => by simp only [cb, (mem_leftAdditiveFunctions sp _).2 n o, add_smul, Finset.sum_add_distrib]⟩
  let i := cosetDifferenceMap N ℂ_[p] ∘ₗ ntL φ'
  have i1 : ∀ c (y : X.Q) k, i c (y, k) = cb φ' c (y * X.z k) - cb φ' c y := fun c => cosetDifferenceMap_apply (m c)
  have i2 : ∀ c, ‖c‖ ≤ ‖i c‖ := fun c => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => le_of_eq_of_le (by simp [cb, hx]) (norm_le_norm_cosetDifferenceMap (m c) (x k))
  have i3 : ∀ c y, ‖cb φ' c y‖ ≤ ‖c‖ := fun c y => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun k _ => by
    rw [norm_smul]; exact (mul_le_of_le_one_left (norm_nonneg _) (b k y)).trans (norm_le_pi_norm c k)
  have i4 : ∀ c, ‖i c‖ ≤ ‖c‖ := fun c => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun ⟨y, k⟩ => y.inductionOn fun y => by
    rw [i1, sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (i3 _ _) ((norm_neg _).trans_le (i3 _ _)))
  have inj : Function.Injective i := (injective_iff_map_eq_zero _).2 fun c e => norm_le_zero_iff.1 ((i2 c).trans_eq (norm_eq_zero.2 e))
  have g : Subgroup.closure (Set.range fun k => (u k : X.Q ⧸ N) * (v k : X.Q ⧸ N)⁻¹) = ⊤ := (Subgroup.eq_top_iff' _).2 fun y => y.inductionOn
    (mem_of_isClosed_of_generators_mem₄ (Subgroup.comap (QuotientGroup.mk' N) (.closure (Set.range fun k => (u k : X.Q ⧸ N) * (v k : X.Q ⧸ N)⁻¹))) (Subgroup.isClosed_of_isOpen _ (by rw [Subgroup.coe_comap]; exact ProSigmaSurfaceGroups.isLocallyConstant_quotient_mk_of_isOpen₈ N h.1 _))
      (gen _ fun k => Subgroup.mem_comap.2 (Subgroup.subset_closure ⟨k, rfl⟩)) :)
  have r1 : ∀ (q : X.Q) c y, cb φ' (bc (R q) *ᵥ c) y = cb φ' c (q⁻¹ * y) - cb φ' c q⁻¹ := fun q c y => by
    simp only [cb, bc_mulVec_apply, Finset.smul_sum, smul_smul, ← Finset.sum_sub_distrib, ← sub_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => by rw [← Finset.sum_smul]; exact congrArg (· • c k) (congrFun (r q y) k)
  have B0 : 0 ≤ |C| * (L + 1 : ℝ) ^ A := by positivity
  obtain ⟨ε, e⟩ := hs p (X.Q ⧸ N) X.I (Fin d) (fun k => u k) (fun k => v k) (fun q => bc (R q)) (Θ _ ρ') i _ g inj (mem_range_iff_second_differential_eq_zero _ _ g i inj (fun c y => y.inductionOn fun y => by
      simpa only [← QuotientGroup.mk_mul, i1, mul_assoc, Fr.z] using tel _ fun w => cb φ' c (y * w)) (by
      have := card_add_card_quotient_le sp hx h
      rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card] at cd
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin, ← two_mul]; omega))
    (fun q c y k => q.inductionOn fun q => y.inductionOn fun y => by
      rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, i1, i1, r1, r1, mul_assoc]; ring)
    (fun q => q.inductionOn fun q => (commute_and_trace_mul_pow_eq sp hx t h t' st nt r q).1) B0 fun c => (i4 _).trans ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun k =>
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun l _ => (norm_mul_le _ _).trans (mul_le_mul ((bd k l).trans (by
        push_cast; exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))) ((norm_le_pi_norm c l).trans (i2 c)) (norm_nonneg _) B0))
  exact ⟨ε, fun q j o => (commute_and_trace_mul_pow_eq sp hx t h t' st nt r q).2 j o ▸ e q j⟩
theorem exists_char_level_prime_pow_dvd_mul_index {G : Subgroup X.E} (go : OrbitsOfAllRanks G) (O : OpenNormalSubgroup X.Q) (j) : ∃ c : ℕ, ∀ m ≥ 1, ∃ N ≤ O.toSubgroup, MarkedSurfaceGroups.IsOpenCharacteristicSubgroup N ∧ IsDifferenceNilpotentLayer N (c * p ^ m) ∧
    ∀ q ∉ O, ∀ S : Subgroup G, (∀ u, u ∈ S ↔ ∃ y, (y * q * y⁻¹)⁻¹ * X.κ u q ∈ N) → p ^ (j * m) ∣ p ^ c * S.index := by
  choose V k cr mv u f h d using fun x : ((O : Set X.Q)ᶜ : Set X.Q) => go x.1 (fun e => x.2 (e ▸ O.one_mem')) j
  obtain ⟨t, ht⟩ := O.isOpen.isClosed_compl.isCompact.elim_finite_subcover
    (fun x : ((O : Set X.Q)ᶜ : Set X.Q) => (· ^ p ^ k x) ⁻¹' (V x ∩ {q | ‖(of fun a i => SurfaceGroupOuterActions.ActionLogarithm (u x a).1 (f x i) (x.1 ^ p ^ k x)).det‖ / 2 < ‖(of fun a i => SurfaceGroupOuterActions.ActionLogarithm (u x a).1 (f x i) q).det‖}))
    (fun x => ((cr x).1.inter (isOpen_lt continuous_const (continuous_log_matrix (St_of_Cr (cr x)) _ _ (h x)).matrix_det.norm)).preimage (continuous_pow _))
    fun x m => Set.mem_iUnion.2 ⟨⟨x, m⟩, mv _, half_lt_self (norm_pos_iff.2 (d ⟨x, m⟩))⟩
  obtain ⟨W, w1, w2⟩ := VirtuallySolubleAction.exists_characteristic_le_of_isProPSurfaceGroup X.pro X.sf (O.toSubgroup ⊓ ⨅ x : t, V x) (by rw [Subgroup.coe_inf, Subgroup.coe_iInf]; exact O.isOpen.inter (isOpen_iInter_of_finite fun x => (cr x).1))
  obtain ⟨c₀, hc⟩ := abelianTowerOverLayer_holds p X W w2
  obtain ⟨c, c1, c2⟩ := ((eventually_ge_atTop c₀).and ((eventually_all_finset t).2 fun x _ => pow_dvd_index_of_log_det_bound (St_of_Cr (cr x)) (u x) (f x) (h x) (half_pos (norm_pos_iff.2 (d x))))).exists
  refine ⟨c, fun m _ => ?_⟩
  obtain ⟨N, n1, n2, n3, -⟩ := hc m
  have NW : N ≤ W := fun y a => ((n1 y).1 a).1
  refine ⟨N, NW.trans (w1.trans inf_le_left), n2, Ly_mono_right n3 (Nat.mul_le_mul_right _ c1), fun q hq => ?_⟩
  obtain ⟨x, m1, m2, m3⟩ := Set.mem_iUnion₂.1 (ht hq)
  have WV : W ≤ V x := w1.trans (inf_le_right.trans (iInf_le (fun x : t => V x) ⟨x, m1⟩))
  refine c2 x m1 m N (NW.trans WV) (St_of_Cr n2) (fun n a g b => ?_) q _ m2 (le_of_lt m3)
  rw [← Set.indicator_of_mem (s := W) (NW a) g]
  exact ((n1 n).1 a).2 _ ⟨IsClopen.continuous_indicator ⟨W.isClosed_of_isOpen w2.1, w2.1⟩ b.1, fun y e => Set.indicator_of_notMem e g, fun y e z e' => by
    simp [e, e', mul_mem e e', b.2.2 y (WV e) z (WV e')]⟩
end
theorem h2_holds : H2 := by
  have ha := layerCohomology_holds
  have av := averaging_holds₂
  have du := senTraceDuality_of_layerCohomology ha
  intro p _ X G w Θ jG nt bn go r ι _ _ ρ φ O h1 h2 cr q hq j hj
  have inv : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {ρ φ O}, SurfaceGroupOuterActions.TransformsBy ρ φ → SurfaceGroupOuterActions.IsHomBasisExtendedByZero O φ → MarkedSurfaceGroups.IsOpenCharacteristicSubgroup O → ∀ (i : ℕ) (t : X.Q → ℂ_[p]), (t = fun q => (bc (ρ (X.j q)) * Θ ι ρ ^ i).trace) →
      (∀ x, ∀ n ∈ O, t (x * n) = t x) ∧ ∀ (u : G) x, t ((X.κ.comp G.subtype) u x) = t x := by
    rintro ι _ _ ρ φ O h1 h2 c i _ rfl
    exact ⟨fun x n hn => by simp only [map_mul, (ha.2 p X ι ρ φ O h1 h2).2.2.1 n hn, mul_one], fun u x => congrFun (r ι ρ φ O h1 h2 c u u.2 x) i⟩
  obtain ⟨st, -, a3, a4, -⟩ := ha.2 p X ι ρ φ O h1 h2
  obtain ⟨C, A, hz⟩ := norm_trace_sub_pow_le_card_centralizer_mul nt bn
  obtain ⟨c', hb⟩ := exists_char_level_prime_pow_dvd_mul_index go ⟨⟨O, st.1⟩, ((ha.1 p X O).2 st).1⟩ (A * j + 1)
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have := Subgroup.quotient_finite_of_isOpen O st.1
  obtain ⟨t, ht⟩ : ∃ t : ℕ → X.Q → ℂ_[p], ∀ i, t i = fun q => (bc (ρ (X.j q)) * Θ ι ρ ^ i).trace := ⟨_, fun _ => rfl⟩
  have iv := fun i => inv h1 h2 cr i _ (ht i)
  have y1 : ∀ x, ∀ o ∈ O, x * o ∉ O ↔ x ∉ O := fun x o ho => not_congr (O.mul_mem_cancel_right ho)
  have k : ∀ m : ℕ, ∃ ε : ℂ_[p], 1 ≤ m → ∀ q, ∀ i, 1 ≤ i → i ≤ j →
      ‖({y : X.Q ⧸ O | y.out ∈ {x | x ∉ O ∧ t i x = t i q}}.ncard : ℂ_[p])‖ * ‖t i q - ε ^ i‖ ≤ p ^ c' * (|C| * (c' + 1) ^ A) ^ i * (p : ℝ)⁻¹ ^ m := fun m => by
    by_cases hm : 1 ≤ m
    swap
    · exact ⟨0, fun h => (hm h).elim⟩
    obtain ⟨N, n2, n1, n3, n4⟩ := hb m hm
    have sN : IsOpenActionStableSubgroup N := St_of_Cr n1
    obtain ⟨nN, d, ρ', φ', g1, g2⟩ := (ha.1 p X _).2 sN
    have := Subgroup.quotient_finite_of_isOpen N sN.1
    obtain ⟨ε, hε⟩ := hz _ ρ' φ' N _ g1 g2 n3
    refine ⟨ε, fun _ q i i1 i2 => le_trans ?_ (pow_div_pow_mul_pow_le p1.le (abs_nonneg C) A c' m i2)⟩
    have := Subgroup.finiteIndex_of_finite_quotient (H := N)
    obtain ⟨v1, v2⟩ := inv g1 g2 n1 i _ rfl
    refine norm_ncard_mul_norm_sub_le_key (X.κ.comp G.subtype) (fun y => ⟨⟨_, jG ⟨y, rfl⟩⟩, (X.inn 1 y).2.1⟩) N O n2 (fun u => sN.2 u) _ _ _ _
      (fun x o ho => and_congr (y1 x o ho) (by rw [(iv i).1 x o ho])) (fun u x => and_congr (not_congr ⟨fun h => ?_, st.2 u x⟩) (by rw [(iv i).2])) v1 v2
      (fun x hx => ?_) (by positivity) (by positivity) (fun x => (hε x i i1).trans ?_) fun x hx S hS => norm_natCast_le_of_pow_dvd (n4 x hx.1 S hS)
    · simpa using st.2 u⁻¹ _ h
    · rw [← hx.2, ht]; exact av p X _ ρ' φ' _ g1 g2 ι ρ φ O w Θ h1 h2 n2 nt x i
    · refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans_eq ?_) (norm_nonneg _)
      rw [abs_pow, abs_mul, abs_of_nonneg (a := _ ^ A) (by positivity)]; push_cast; rfl
  choose ε hε using k
  have lim : ∀ q ∉ O, ∀ i, 1 ≤ i → i ≤ j → Tendsto (fun m => ε m ^ i) atTop (nhds (t i q)) := fun q hq i i1 i2 => by
    have n0 : 0 < ‖({y : X.Q ⧸ O | y.out ∈ {x | x ∉ O ∧ t i x = t i q}}.ncard : ℂ_[p])‖ := by
      refine norm_pos_iff.2 (Nat.cast_ne_zero.2 (Set.ncard_ne_zero_of_mem (a := (q : X.Q ⧸ O)) ?_))
      obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul O q
      rw [Set.mem_ofPred_eq, hn]; exact ⟨(y1 q n n.2).2 hq, (iv i).1 q n n.2⟩
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ((eventually_ge_atTop 1).mono fun m hm =>
      (norm_sub_rev _ _).trans_le ((le_div_iff₀' n0).2 (hε m hm q i i1 i2))) ?_)
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ p1)).const_mul _).div_const _
  have l1 := lim q hq 1 le_rfl hj
  have e1 : t j q = t 1 q ^ j := tendsto_nhds_unique (lim q hq j hj le_rfl) (by simpa using l1.pow j)
  have e2 : ∀ x : X.Q, t 1 x = t 1 q + if x ∈ O then (Θ ι ρ).trace - t 1 q else 0 := fun x => by
    split_ifs with hx
    · simp [ht, a3 x hx]
    · rw [add_zero]; exact tendsto_nhds_unique (lim x hx 1 le_rfl hj) l1
  obtain ⟨-, d, ρ', φ', g1, g2⟩ := (ha.1 p X ⊤).2 ⟨isOpen_univ, fun _ _ _ => trivial⟩
  have b4 := (ha.2 p X _ ρ' φ' ⊤ g1 g2).2.2.2.1
  have d1 := du p X ι ρ φ O h1 h2 w Θ nt
  have d2 := du p X _ ρ' φ' ⊤ g1 g2 w Θ nt
  have e3 := av p X ι ρ φ O h1 h2 _ ρ' φ' ⊤ w Θ g1 g2 le_top nt 1 1
  have := Subgroup.finiteIndex_of_finite_quotient (H := O)
  let := Fintype.ofFinite ((⊤ : Subgroup X.Q) ⧸ O.subgroupOf ⊤)
  have e4 : ∀ x : (⊤ : Subgroup X.Q) ⧸ O.subgroupOf ⊤, (bc (ρ (X.j (1 * x.out))) * Θ ι ρ ^ 1).trace = t 1 q + if ((1 : (⊤ : Subgroup X.Q)) : _ ⧸ O.subgroupOf ⊤) = x then (Θ ι ρ).trace - t 1 q else 0 := fun x => by
    refine (congrFun (ht 1) _).symm.trans ((e2 _).trans ?_)
    congr 2
    conv_rhs => rw [← QuotientGroup.out_eq' x, QuotientGroup.eq, inv_one]
    rfl
  have e5 : Fintype.card ((⊤ : Subgroup X.Q) ⧸ O.subgroupOf ⊤) = O.index := by rw [← Nat.card_eq_fintype_card, ← Subgroup.relIndex_top_right]; rfl
  simp only [e4, finsum_eq_sum_of_fintype, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.card_univ, e5, Subgroup.relIndex_top_right, nsmul_eq_mul] at e3
  rw [map_one, map_one, bc, Matrix.map_one _ (map_zero _) (map_one _), one_mul, pow_one] at e3
  rw [Subgroup.index_top] at b4
  have a5 := congrArg (Nat.cast : ℕ → ℂ_[p]) a4
  have b5 := congrArg (Nat.cast : ℕ → ℂ_[p]) b4
  push_cast at a5 b5
  have i1 : (O.index : ℂ_[p]) - 1 ≠ 0 := sub_ne_zero.2 (Nat.cast_ne_one.2 fun h => hq (Subgroup.index_eq_one.1 h ▸ trivial))
  have e6 : t 1 q = -w := mul_left_cancel₀ i1 (by linear_combination -e3 - d1 / 2 + O.index * d2 / 2 + w * a5 / 2 - w * O.index * b5 / 2)
  rw [← e6, ← e1, ht]
end ProPGrothendieck.SO.H
