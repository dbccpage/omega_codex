import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Tower.Curve
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.MultiplicativeGroup.Logarithm
noncomputable section
namespace ArtinSoluble.C.Rec.Tower₄.ArtinHasse₂
open Filter Topology
open P.Phase hiding ppow mon norm_emb none ppow_pos coe_ppow
open P (padicLogarithm)
variable {p : ℕ} [hp : Fact p.Prime] {u v : ℂ_[p]} {x y : TiltCp p} {r ε : ℝ}

theorem unit_norm {F : Type} [NormedField F] [IsUltrametricDist F] {u : F} (h : ‖u - 1‖ < 1) : ‖u‖ = 1 := by
  simpa using neq (a := u) (b := 1) (by simpa)

theorem div_spec (hu : ‖u - 1‖ < 1) (hv : ‖v - 1‖ < 1) :
    ‖u / v - 1‖ = ‖u - v‖ ∧ ‖u / v - 1‖ < 1 ∧ padicLogarithm u - padicLogarithm v = padicLogarithm (u / v) := by
  have v0 : v ≠ 0 := by rintro rfl; simp at hv
  have a : ‖u / v - 1‖ = ‖u - v‖ := by rw [div_sub_one v0, norm_div, unit_norm hv, div_one]
  have b : ‖u / v - 1‖ < 1 := by simpa [a] using Ser.sub_lt' hu hv
  exact ⟨a, b, by rw [sub_eq_iff_eq_add, ← MultiplicativeGroup.padicLog_mul_of_norm_sub_one_lt b hv, div_mul_cancel₀ _ v0]⟩

theorem lipschitz_norm_plog_sub_le (hv : ‖v - 1‖ < 1) (h : ‖u - v‖ ≤ ‖(p : ℂ_[p])‖) : ‖padicLogarithm u - padicLogarithm v‖ ≤ ‖u - v‖ := by
  obtain ⟨a, b, c⟩ := div_spec (u := u) ((mixed p).near_lt hv (by simpa using h)) hv
  rw [c, MultiplicativeGroup.padicLog_eq_tail_mul b]
  refine nmul (IsUltrametricDist.norm_tsum_le_of_forall_le fun n => ?_) a.le
  have h2 : ‖u - v‖ ≤ 2⁻¹ := h.trans (by rw [LF.norm_p p]; exact inv_anti₀ two_pos (by exact_mod_cast hp.1.two_le))
  have h3 : ‖(MultiplicativeGroup.lc (n + 0) : ℂ_[p])‖ ≤ 2 ^ n := (MultiplicativeGroup.norm_lc 0 n).trans (by exact_mod_cast Nat.lt_two_pow_self)
  rw [norm_mul, norm_pow, a]
  exact (show _ ≤ (2 : ℝ) ^ n * 2⁻¹ ^ n by gcongr).trans (by simp)

theorem eq_of_plog_eq_of_apply_eq {ι X : Type} [Fintype ι] {D : Disc p ι X} {f g : X → ℂ_[p]} (hf : f ∈ D.hol) (hg : g ∈ D.hol)
    (f1 : ∀ x, ‖f x - 1‖ < 1) (g1 : ∀ x, ‖g x - 1‖ < 1) (h : ∀ x, padicLogarithm (f x) = padicLogarithm (g x)) (x₀ : X) (e : f x₀ = g x₀) : f = g := by
  have S x := div_spec (f1 x) (g1 x)
  obtain ⟨w, hw⟩ := ((Disc.isUnit_iff (⟨g, Disc.mem_int.2 ⟨hg, fun x => (unit_norm (g1 x)).le⟩⟩ : D.int) x₀).2
    (unit_norm (g1 x₀))).exists_right_inv
  have hw x : (g x)⁻¹ = w.1 x := inv_eq_of_mul_eq_one_right (congrFun (congrArg Subtype.val hw) x)
  have m : (fun x => f x / g x - 1) ∈ D.hol := by
    simp only [div_eq_mul_inv, hw]; exact sub_mem (mul_mem hf (Disc.mem_hol w.2)) (one_mem _)
  by_contra ne
  refine Ser.hol_mul_ne_zero (MultiplicativeGroup.series_mem (MultiplicativeGroup.norm_lc 0) (fun _ => Subring.mem_top _) m fun x => (S x).2.1) m (fun k => ?_)
    (fun k => ne (funext fun x => eq_of_div_eq_one (sub_eq_zero.1 (congrFun k x)))) (funext fun x => ?_)
  · have z : f x₀ / g x₀ - 1 = 0 := norm_eq_zero.1 (by rw [(S x₀).1, e, sub_self, norm_zero])
    have : MultiplicativeGroup.tail 0 (f x₀ / g x₀ - 1) = 0 := congrFun k x₀
    rw [MultiplicativeGroup.tail_succ (S x₀).2.1, z] at this
    simp [MultiplicativeGroup.lc] at this
  · exact (MultiplicativeGroup.padicLog_eq_tail_mul (S x).2.1).symm.trans ((S x).2.2.symm.trans (sub_eq_zero.2 (h x)))

theorem hasSum_log (h : ‖u‖ < 1) : HasSum (fun n : ℕ => u ^ n / n) (-padicLogarithm (1 - u)) := by
  have : HasSum _ (MultiplicativeGroup.tail 0 (-u)) := ((MultiplicativeGroup.summable_bound (norm_nonneg _) h ((0 : ℕ) + 1)).of_norm_bounded fun n => by
    rw [norm_mul, norm_pow, norm_neg]; gcongr; exact MultiplicativeGroup.norm_lc 0 n).hasSum
  rw [← hasSum_nat_add_iff' 1, MultiplicativeGroup.padicLog_eq_tail_mul (by simpa)]
  simp only [sub_sub_cancel_left, mul_neg, neg_neg, Finset.sum_range_one, Nat.cast_zero, div_zero, sub_zero]
  refine (this.mul_right u).congr_fun fun n => ?_
  simp only [MultiplicativeGroup.lc, add_zero]; push_cast
  rw [div_mul_eq_mul_div, ← mul_pow, neg_one_mul, neg_neg]; ring

variable (p) in
def ex (n : ℕ) : ℂ_[p] := if p ∣ n then 0 else -(ArithmeticFunction.moebius n / n)

theorem hasSum_ex (h : ‖u‖ < 1) : ∃ S, HasSum (fun i : ℕ => u ^ p ^ i / p ^ i) S ∧ HasSum (fun n => ex p n * padicLogarithm (1 - u ^ n)) S := by
  let f (k : ℕ × ℕ) : ℂ_[p] := if k.2 ∣ k.1 ∧ ¬ p ∣ k.2 then ArithmeticFunction.moebius k.2 * (u ^ k.1 / k.1) else 0
  have hf : Summable f := by
    refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (Metric.tendsto_nhds.2 fun ε hε => ?_)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hasSum_log h).summable.tendsto_atTop_zero ε hε
    filter_upwards [(Set.finite_Iic (N, N)).eventually_cofinite_notMem] with k hk
    simp only [f, dist_zero_right] at hN ⊢
    rcases Nat.eq_zero_or_pos k.1 with z | z
    · simpa [z]
    split_ifs with d
    · exact (nmul (IsUltrametricDist.norm_intCast_le_one _ _) le_rfl).trans_lt
        (hN _ (le_of_not_ge fun e => hk ⟨e, (Nat.le_of_dvd z d.1).trans e⟩))
    · simpa
  refine ⟨∑' k, f k, ?_, ((Equiv.prodComm ℕ ℕ).hasSum_iff.2 hf.hasSum).prod_fiberwise fun n => ?_⟩
  · have : HasSum (Set.indicator (Set.range (p ^ ·)) fun k : ℕ => u ^ k / k) (∑' k, f k) := hf.hasSum.prod_fiberwise fun k => by
      rcases eq_or_ne k 0 with rfl | z
      · simp [f, Set.indicator]
      obtain ⟨e, m, hm, E⟩ := Nat.exists_eq_pow_mul_and_not_dvd z p hp.1.ne_one
      have A n : n ∣ k ∧ ¬ p ∣ n ↔ n ∈ m.divisors := by
        rw [Nat.mem_divisors, E]
        exact ⟨fun h => ⟨(hp.1.coprime_pow_of_not_dvd h.2).dvd_of_dvd_mul_left h.1, right_ne_zero_of_mul (E ▸ z)⟩,
          fun h => ⟨h.1.mul_left _, fun d => hm (d.trans h.1)⟩⟩
      have B : k ∈ Set.range (p ^ ·) ↔ m = 1 := ⟨fun ⟨i, hi⟩ =>
        (hp.1.coprime_pow_of_not_dvd (m := i) hm).eq_one_of_dvd (Dvd.intro_left _ (hi.trans E).symm), fun h => ⟨e, by simp [E, h]⟩⟩
      have : HasSum (fun n => f (k, n)) _ := hasSum_sum_of_ne_finset_zero (s := m.divisors) fun n hn => if_neg (mt (A n).1 hn)
      rw [Finset.sum_ite_of_true fun n => (A n).2] at this
      dsimp only at this
      rw [← Finset.sum_mul, ← Int.cast_sum, ← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta] at this
      simp only [Set.indicator, B]
      simpa [ArithmeticFunction.one_apply] using this
    exact (((Nat.pow_right_injective hp.1.two_le).hasSum_iff fun k hk => Set.indicator_of_notMem hk _).2 this).congr_fun fun i => by simp
  · by_cases d : p ∣ n
    · simp [f, ex, d]
    have n0 : n ≠ 0 := by rintro rfl; simp at d
    rw [ex, if_neg d, neg_mul_comm]
    refine ((mul_right_injective₀ n0).hasSum_iff fun k hk => if_neg fun ⟨⟨m, e⟩, _⟩ => hk ⟨m, e.symm⟩).1
      (((hasSum_log (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) h n0)).mul_left _).congr_fun fun m => ?_)
    simp [d]; ring

variable (p) in
theorem exists_digits (n : ℕ) : ∃ e : ℕ → ℕ, HasSum (fun i => ((p ^ i * e i : ℕ) : ℂ_[p])) (ex p n) ∧ (n = 1 → (e 0 : TiltCp p) = -1) := by
  by_cases n1 : n = 1
  · refine ⟨fun _ => p - 1, ?_, fun _ => by simp [Nat.cast_sub hp.1.pos]⟩
    have : (1 - p : ℂ_[p]) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hp.1.ne_one.symm)
    rw [show ex p n = (1 - p : ℂ_[p])⁻¹ * (p - 1) by simp [ex, n1, hp.1.ne_one]; field_simp; ring]
    simpa [Nat.cast_sub hp.1.pos] using (hasSum_geometric_of_norm_lt_one (mixed p).lt).mul_right (p - 1 : ℂ_[p])
  by_cases d : p ∣ n
  · exact ⟨0, by simp [ex, d], (absurd · n1)⟩
  obtain ⟨c, hc⟩ : ∃ c : ℤ_[p], ex p n = algebraMap ℚ_[p] ℂ_[p] c := ⟨⟨-(ArithmeticFunction.moebius n / n), by
    rw [norm_neg, norm_div, Padic.norm_natCast_eq_one_iff.2 (hp.1.coprime_iff_not_dvd.2 d), div_one]
    exact Padic.norm_int_le_one _⟩, by simp [ex, d]⟩
  choose e he using fun i => c.dvd_appr_sub_appr i (i + 1) i.le_succ
  refine ⟨e, (Summable.hasSum_iff_tendsto_nat ((summable_geometric_of_lt_one (norm_nonneg _) (mixed p).lt).of_norm_bounded fun i => by
    push_cast; exact nmul' (norm_pow _ _).le (IsUltrametricDist.norm_natCast_le_one _ _))).2 ?_, (absurd · n1)⟩
  refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun i => ?_) (MultiplicativeGroup.tendsto_p (p := p)))
  simp only [← he, ← Nat.cast_sum, Finset.sum_range_tsub c.appr_mono, show c.appr 0 = 0 from rfl, Nat.sub_zero]
  rw [hc, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), ← map_sub, norm_algebraMap', norm_sub_rev, LF.norm_p p]
  exact ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).2 (c.appr_spec i)).trans (by simp)

def teichmullerLog (x : TiltCp p) : ℂ_[p] := padicLogarithm (sharp x)

def Lam (y : TiltCp p) : ℂ_[p] := ∑' l : ℤ, (p : ℂ_[p]) ^ (-l) * sharp (frobeniusZPow p l y)

theorem sharp_unit (h : ‖x - 1‖ < 1) : ‖sharp x - 1‖ < 1 :=
  (mixed p).near_lt (y := sharp (x - 1)) (by simpa) (by rw [norm_sub_rev]; exact ((CongruentModP.self (unit_norm h).le).sub .one).2)

theorem teichmullerLog_mul₂ (h : ‖x - 1‖ < 1) (k : ‖y - 1‖ < 1) : teichmullerLog (x * y) = teichmullerLog x + teichmullerLog y := by
  rw [teichmullerLog, map_mul]; exact MultiplicativeGroup.padicLog_mul_of_norm_sub_one_lt (sharp_unit h) (sharp_unit k)

@[simp] theorem teichmullerLog_one₂ : teichmullerLog (1 : TiltCp p) = 0 := by simpa using teichmullerLog_mul₂ (p := p) (x := 1) (y := 1)

theorem pow_unit (h : ‖x - 1‖ < 1) (n : ℕ) : ‖x ^ n - 1‖ ≤ ‖x - 1‖ := by simpa using norm_pow_sub_pow_le₂ (unit_norm h).le norm_one.le n

theorem teichmullerLog_pow₃ (h : ‖x - 1‖ < 1) (n : ℕ) : teichmullerLog (x ^ n) = n * teichmullerLog x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, teichmullerLog_mul₂ ((pow_unit h n).trans_lt h) h, ih]; push_cast; ring

theorem continuousAt_teichmullerLog (h : ‖x - 1‖ < 1) : ContinuousAt teichmullerLog x := Metric.continuousAt_iff.2 fun ε hε => by
  obtain ⟨δ, h0, k⟩ := sharp_small p 0 (lt_min hε (mixed p).pos)
  refine ⟨δ, h0, fun y hy => ?_⟩
  rw [dist_eq_norm] at hy ⊢
  obtain ⟨a, b⟩ := lt_min_iff.1 (k y x (unit_norm h).le hy.le)
  exact (lipschitz_norm_plog_sub_le (sharp_unit h) b.le).trans_lt a

theorem hasSum_Lam (h : ‖y‖ < 1) : HasSum (fun l : ℤ => (p : ℂ_[p]) ^ (-l) * sharp (frobeniusZPow p l y)) (Lam y) :=
  (NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (squeeze_zero_norm
    (fun l => by rw [norm_mul, norm_zpow, norm_sharp, norm_frobeniusIterate, one_mul])
    (null (Q := p) (mixed p).pos (mixed p).lt (norm_nonneg y) h one_pos (by exact_mod_cast hp.1.one_lt)))).hasSum

theorem lam_frobenius (m : ℤ) (y : TiltCp p) : Lam (frobeniusZPow p m y) = p ^ m * Lam y := by
  rw [Lam, ← (Equiv.subRight m).tsum_eq, Lam, ← tsum_mul_left]
  exact tsum_congr fun l => by rw [← mul_assoc, ← zpow_add₀ (mixed p).ne]; simp [sub_eq_add_neg]

theorem tprod_spec {σ : Type} {t : σ → TiltCp p} (r0 : 0 ≤ r) (r1 : r < 1) (h : ∀ j, ‖t j - 1‖ ≤ r) (hs : Summable fun j => ‖t j - 1‖) :
    ‖∏' j, t j - 1‖ ≤ r ∧ HasSum (fun j => teichmullerLog (t j)) (teichmullerLog (∏' j, t j)) ∧
      ∀ (s : Finset σ) (ε : ℝ), 0 ≤ ε → (∀ j ∉ s, ‖t j - 1‖ ≤ ε) → ‖∏' j, t j - ∏ j ∈ s, t j‖ ≤ ε := by
  classical
  have P : Multipliable t := by simpa using multipliable_one_add_of_summable hs
  have P : Tendsto (fun s => ∏ j ∈ s, t j) atTop _ := P.hasProd
  have one j := unit_norm ((h j).trans_lt r1)
  have fin (s : Finset σ) (ε : ℝ) (e0 : 0 ≤ ε) (e : ∀ j ∈ s, ‖t j - 1‖ ≤ ε) : ‖∏ j ∈ s, t j - 1‖ ≤ ε := by
    have := nprod s e0 fun j hj => ⟨(one j).le, e j hj⟩
    first | exact this | exact this.2
  have T (s : Finset σ) (ε : ℝ) (e0 : 0 ≤ ε) (e : ∀ j ∉ s, ‖t j - 1‖ ≤ ε) : ‖∏' j, t j - ∏ j ∈ s, t j‖ ≤ ε :=
    le_of_tendsto (P.sub_const _).norm ((eventually_ge_atTop s).mono fun s' hs => by
      rw [← Finset.prod_sdiff hs, ← sub_one_mul]
      exact nmul' (fin _ _ e0 fun j hj => e j (Finset.mem_sdiff.1 hj).2) (by simp [one]))
  have A := T ∅ r r0 fun j _ => h j
  refine ⟨A, ((continuousAt_teichmullerLog (A.trans_lt r1)).tendsto.comp P).congr fun s => ?_, T⟩
  dsimp only [Function.comp]
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, teichmullerLog_mul₂ ((h j).trans_lt r1) ((fin s r r0 fun j _ => h j).trans_lt r1), ih]

def factor (y : TiltCp p) (j : ℕ × ℕ) : TiltCp p := (1 - y ^ (j.1 + 1)) ^ (p ^ j.2 * (exists_digits p (j.1 + 1)).choose j.2)

def ah (y : TiltCp p) : TiltCp p := ∏' j, factor y j

theorem one_sub_unit (h : ‖y‖ < 1) (n : ℕ) : ‖1 - y ^ (n + 1) - 1‖ < 1 := by
  simpa using pow_lt_one₀ (norm_nonneg _) h n.succ_ne_zero

theorem factor_le (h : ‖y‖ < 1) (j : ℕ × ℕ) {N : ℕ} (hN : N ≤ j.1 + j.2 + 1) : ‖factor y j - 1‖ ≤ ‖y‖ ^ N := by
  have := Nat.lt_pow_self hp.1.one_lt (n := j.2)
  have e (x : TiltCp p) : x ^ p ^ j.2 - 1 = (x - 1) ^ p ^ j.2 := by rw [sub_pow_char_pow, one_pow]
  rw [factor, pow_mul', e, norm_pow]
  refine (pow_le_pow_left₀ (norm_nonneg _) (pow_unit (one_sub_unit h _) _) _).trans ?_
  rw [sub_sub_cancel_left, norm_neg, norm_pow, ← pow_mul]
  exact pow_le_pow_of_le_one (norm_nonneg _) h.le (by nlinarith)

theorem artinHasse_hasSum_and_norm_sub_le (h : ‖y‖ < 1) : ‖ah y - 1‖ ≤ ‖y‖ ∧ HasSum (fun n : ℕ => ex p (n + 1) * teichmullerLog (1 - y ^ (n + 1))) (teichmullerLog (ah y)) ∧
    ∀ N : ℕ, ‖ah y - ∏ j ∈ .range N ×ˢ .range N, factor y j‖ ≤ ‖y‖ ^ (N + 1) := by
  have G := summable_geometric_of_lt_one (norm_nonneg _) h
  obtain ⟨a, b, c⟩ := tprod_spec (t := factor y) (norm_nonneg _) h (fun j => by simpa using factor_le h j (N := 1))
    ((G.mul_of_nonneg G (fun _ => by simp) fun _ => by simp).of_nonneg_of_le (fun _ => norm_nonneg _) fun j => by
      rw [← pow_add]; exact factor_le h j (by omega))
  refine ⟨a, b.prod_fiberwise fun n => ?_, fun N => c _ _ (by positivity) fun j hj => factor_le h j (by simp at hj; omega)⟩
  simp only [factor, teichmullerLog_pow₃ (one_sub_unit h _)]
  exact (exists_digits p _).choose_spec.1.mul_right _

variable (p) in
theorem artinHasse_approx_polynomial (N : ℕ) : ∃ P : Polynomial ℤ, ∀ y : TiltCp p, ‖y‖ < 1 → ‖ah y - P.aeval y‖ ≤ ‖y‖ ^ N :=
  ⟨∏ j ∈ Finset.range N ×ˢ Finset.range N, (1 - .X ^ (j.1 + 1)) ^ (p ^ j.2 * (exists_digits p (j.1 + 1)).choose j.2), fun y h => by
    simp only [map_prod, map_pow, map_sub, map_one, Polynomial.aeval_X]
    exact ((artinHasse_hasSum_and_norm_sub_le h).2.2 N).trans (pow_le_pow_of_le_one (norm_nonneg _) h.le N.le_succ)⟩

theorem norm_artinHasse_sub_one_add_le (h : ‖y‖ < 1) : ‖ah y - (1 + y)‖ ≤ ‖y‖ ^ 2 := by
  refine norm_sub_le_trans_ultrametric₂ ((artinHasse_hasSum_and_norm_sub_le h).2.2 1) ?_
  have key (n : ℕ) : ‖(1 - y) ^ n - (1 - n * y)‖ ≤ ‖y‖ ^ 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show _ - _ = (1 - y) * ((1 - y) ^ n - (1 - n * y)) + n * y ^ 2 by push_cast; ring]
      exact norm_add_le_of_le_ultrametric₄ (nmul (norm_sub_le_of_le_ultrametric₂ norm_one.le h.le) ih) (nmul (IsUltrametricDist.norm_natCast_le_one _ _) (norm_pow _ _).le)
  have := key ((exists_digits p 1).choose 0)
  rw [(exists_digits p 1).choose_spec.2 rfl] at this
  simpa [factor] using this

theorem teichmullerLog_artinHasse (h : ‖y‖ < 1) : teichmullerLog (ah y) = Lam y := by
  have M := mixed p
  have B {y : TiltCp p} (h : ‖y‖ < 1) : ‖teichmullerLog (ah y) - Lam y‖ ≤ ‖(p : ℂ_[p])‖ := by
    obtain ⟨S, a, b⟩ := hasSum_ex (u := sharp y) (by simpa)
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, show ex p 0 = 0 by simp [ex], zero_mul, sub_zero] at b
    refine norm_sub_le_trans_ultrametric₂ (Ser.hasSum_norm_le ((artinHasse_hasSum_and_norm_sub_le h).2.1.sub b) M.pos.le fun n => ?_) ?_
    · have c := (CongruentModP.one.sub ((CongruentModP.self h.le).pow (n + 1))).2
      rw [← mul_sub]
      refine nmul (Ser.hasSum_norm_le (exists_digits p _).choose_spec.1 zero_le_one fun _ =>
        IsUltrametricDist.norm_natCast_le_one _ _) ((lipschitz_norm_plog_sub_le ?_ c).trans c)
      rw [sub_sub_cancel_left, norm_neg, norm_pow]; simpa using one_sub_unit h n
    rw [norm_sub_rev]
    refine Ser.hasSum_norm_le ((hasSum_Lam h).nat_add_neg_add_one.sub a) M.pos.le fun n => ?_
    rw [← map_pow, ← frobeniusIterate_natCast, zpow_neg, zpow_natCast, div_eq_inv_mul, add_sub_cancel_left, neg_neg, zpow_add_one₀ M.ne, zpow_natCast]
    exact nmul' (nmul (npow M.lt.le _) le_rfl) (sharp_lt h _).le
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto' (MultiplicativeGroup.tendsto_p (p := p)) fun n => ?_))
  obtain ⟨x, hx, rfl⟩ : ∃ x : TiltCp p, ‖x‖ < 1 ∧ y = frobeniusZPow p n x := ⟨_, norm_frobenius_lt_one h (-n), by simp⟩
  have : teichmullerLog (ah (frobeniusZPow p n x)) = p ^ n * teichmullerLog (ah x) := (artinHasse_hasSum_and_norm_sub_le h).2.1.unique (((artinHasse_hasSum_and_norm_sub_le hx).2.1.mul_left _).congr_fun fun m => by
    rw [show 1 - frobeniusZPow p n x ^ (m + 1) = frobeniusZPow p n (1 - x ^ (m + 1)) by simp, frobeniusIterate_natCast, teichmullerLog_pow₃ (one_sub_unit hx _)]; push_cast; ring)
  rw [this, lam_frobenius, zpow_natCast, ← mul_sub]
  exact nmul' (norm_pow _ _).le ((B hx).trans M.lt.le)

end ArtinSoluble.C.Rec.Tower₄.ArtinHasse₂
