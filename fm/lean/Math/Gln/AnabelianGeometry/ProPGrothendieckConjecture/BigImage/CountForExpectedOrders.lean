import Gln.AnabelianGeometry.ProPGrothendieckConjecture.BigImage.DiscFrameStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart02.Part01

noncomputable section
namespace ProPGrothendieck.BigImage₂
open Module Filter AbsoluteGrothendieck.MultivariableSenOperator.Stmt ProPGrothendieck.CharacterVariety ProPGrothendieck.VirtuallySolubleAction Multiplicative Finset ProPGrothendieck.MonodromyTensorLemmas.D
open AbsoluteGrothendieck.IwasawaAlgebraModules (th)
open scoped MvPowerSeries.WithPiTopology Classical Matrix
theorem count_for_any_expected_orders : CountForAnyExpectedOrders := fun p hp h G _ _ _ W g σ D a d Y _ A δ c w j m pv H => by
  have lt := fun B ev i w => lt_holds p h G W g σ D a d Y A δ c B ev i w m
  obtain ⟨z1, z2⟩ := boundedOrderPrimitiveZeros_holds p h Y δ D d
  obtain ⟨b, z1⟩ := z1 fun o => not_isUnit_zero (pv 0 (by simp [o]))
  choose! o o1 o2 o3 using fun ev t => exists_exact_order_of_not_hasOrderAlong (z1 ev t)
  have le ev (t : Tq ev) : j ev ≤ o ev := by_contra fun n => o3 ev t fun l y u r => (H ev t).2 l y u (by omega)
  have wt ev (t : Tq ev) : ev ∘ c ∈ W.C (w + (o ev - j ev : ℕ)) := by convert lt ⊥ ev _ _ saturated_bot₂ (by simp) t (H ev t).1 (o2 ev t) (o3 ev t) using 2; have := le ev t; omega
  have eq ev (t : Tq ev) : o ev = j ev := by_contra fun ne => by
    obtain ⟨lg, s, la, l0, L, q⟩ := W.ok.2.2
    obtain ⟨r, u⟩ := (padicDiscLemma_holds p h _ lg (m.un s) L).sm
    obtain ⟨F, f1, -, f2⟩ := flatsOfSet_holds p h {ev | ev ∘ δ = 0}
    choose C hC using (proTwoSectionsEllipticCurve_holds₅ p h).2
    have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 hp.1.one_lt
    obtain ⟨n, x, l⟩ := ((((tendsto_pow_atTop_atTop_of_one_lt p1).const_mul_atTop (norm_pos_iff.2 l0)).eventually_gt_atTop ((|r| + ‖la‖) * (b * ∑ w ∈ F, C w : ℕ))).and (eventually_ge_atTop t.choose)).exists
    obtain ⟨S, s1, s2, -⟩ := exists_level_points_card_norm_sum_le p h n
    have pr (T : Finset (Pt p h)) : T ⊆ S → (fun e => ∏ v ∈ T, v (c e)) ∈ W.C (#T * w + (∑ v ∈ T, (o v - j v) : ℕ)) := T.induction_on (fun _ => by simpa [Pi.one_def] using W.ok.1) fun v T n' i r => by
      convert GermWeightData.mul (wt v ⟨n, (s1 v).1 (r (mem_insert_self ..))⟩) (i ((subset_insert ..).trans r)) using 2 <;> simp [n']; ring
    replace q := q _ ⟨⟨fun e => ∏ v ∈ S, v (c e), by simp [m.1]⟩, fun e e' => by
      simp only [(m.2 e).2, map_mul, prod_mul_distrib]
      exact congrArg _ (prod_nbij' (·.comp (σ e)) (·.comp (σ e⁻¹)) (fun v r => (s1 _).2 (a.lv ((s1 _).1 r) _)) (fun v r => (s1 _).2 (a.lv ((s1 _).1 r) _)) (fun v _ => by ext; simp) (fun v _ => by ext; simp) fun _ _ => rfl)⟩ (pr S subset_rfl)
    generalize hN : ∑ v ∈ S, (o v - j v) = N at q
    have N0 : N ≠ 0 := fun z => ne (by have := sum_eq_zero_iff.1 (hN.trans z) ev ((s1 _).2 (level_mono_of_le t.choose_spec l)); have := le ev t; omega)
    have N1 : N * (p ^ n * p ^ n) ≤ (b * ∑ w ∈ F, C w) * p ^ (h * n) := by
      have : N ≤ ∑ w ∈ F, #(S.filter (IsTorsionPointOnFlat w.2 w.1)) * b := by
        rw [← hN, ← sum_mul, ← sum_filter_ne_zero]
        exact (sum_le_card_nsmul _ _ b fun v r => (Nat.sub_le ..).trans (o1 v ⟨n, (s1 _).1 (mem_filter.1 r).1⟩).le).trans (Nat.mul_le_mul_right _ ((card_le_card fun v r => have t : Tq v := ⟨n, (s1 _).1 (mem_filter.1 r).1⟩
          mem_biUnion.2 ((f1 v (funext fun y => o2 v t [] y (by simp) (by have := (mem_filter.1 r).2; simp; omega)) t).imp fun _ => .imp_right fun y => mem_filter.2 ⟨(mem_filter.1 r).1, y⟩)).trans card_biUnion_le))
      refine (Nat.mul_le_mul_right _ this).trans ?_
      rw [mul_assoc, sum_mul, sum_mul, mul_sum]
      refine sum_le_sum fun w r => ((mul_right_comm ..).trans (mul_comm ..)).trans_le (Nat.mul_le_mul_left _ (.trans (Nat.mul_le_mul (by simp [← s1, ← Set.ncard_coe_finset]) ?_) (hC w n)))
      rw [← pow_add, ← two_mul]; exact Nat.pow_le_pow_right hp.1.pos (Nat.mul_le_mul_right n ((z2 w (f2 w r).1).2 pv))
    replace u := u n 0 S s1
    simp only [groupElement_zero, map_one, mul_one, one_mul, ← (lg_prod_of_norm_eq_one L S _ fun v r => norm_eval_eq_one_of_isUnit ((s1 v).1 r).1 (m.un s)).1] at u
    have N2 : ‖(N : ℂ_[p])‖ * ‖la‖ * p ^ (h * n) ≤ (|r| + ‖la‖) * p ^ n := by
      have y : ‖(#S * w * la : ℂ_[p])‖ * p ^ (h * n) ≤ ‖la‖ := by
        rw [s2, mul_assoc, norm_mul, mul_right_comm, Nat.cast_pow, norm_pow, AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicComplex_norm_prime₄, ← mul_pow, inv_mul_cancel₀ (by positivity), one_pow, one_mul, norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one ..)
      rw [← norm_mul, show N * la = lg (∏ v ∈ S, v (c s)) - #S * w * la by rw [show lg (∏ v ∈ S, v (c s)) = _ from q]; push_cast; ring, add_mul]
      exact (mul_le_mul_of_nonneg_right (norm_sub_le ..) (by positivity)).trans ((add_mul ..).trans_le (add_le_add (u.trans (by gcongr; exact le_abs_self _)) (y.trans (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ p1.le)))))
    refine x.not_ge (le_of_mul_le_mul_right ?_ (show (0 : ℝ) < p ^ n * p ^ (h * n) by positivity))
    linear_combination mul_le_mul N2 (show (N : ℝ) * (p ^ n * p ^ n) ≤ (b * ∑ w ∈ F, C w : ℕ) * p ^ (h * n) by exact_mod_cast N1) (by positivity) (by positivity) + (‖la‖ * p ^ n * (p ^ n * p ^ (h * n))) * one_le_norm_natCast_mul₂ (p := p) N0
  exact fun ev t => eq ev t ▸ o3 ev t
end ProPGrothendieck.BigImage₂
