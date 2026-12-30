import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Discs.Logarithm
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.TaylorShifts.TaylorSums

open Matrix Filter Topology Finset.HasAntidiagonal
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing
namespace C
variable {q n g r : ℕ} [Fact q.Prime] {κ : Type} {Y : Amb q n g κ}

theorem hs_norm {α : Type} {f : α → Y.A} {x ρ} (h : HasSum f x) (h0 : 0 ≤ ρ) (k : ∀ a, ‖f a‖ ≤ ρ) : ‖x‖ ≤ ρ :=
  le_of_tendsto' (Filter.Tendsto.norm h) fun _ => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 fun a _ => k a
theorem summable_mul_of_norm_le_one₂ {α : Type} {u b : α → Y.A} (h : Summable u) (hb : ∀ a, ‖b a‖ ≤ 1) : Summable fun a => b a * u a :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (squeeze_zero_norm (fun a => nml (hb a)) (tendsto_zero_iff_norm_tendsto_zero.1 h.tendsto_cofinite_zero))
theorem der_sum (D : Derivation ℤ Y.A Y.A) (hD : Continuous D) {t : Fin r → Y.A} {k} {ε : Y.A} (ht : ∀ l, D (t l) = if l = k then ε else 0)
    {b : (Fin r → ℕ) → Y.A} {x y z} (hx : HasSum (fun a => b a * Y.dp t a) x) (hy : HasSum (fun a => D (b a) * Y.dp t a) y)
    (hz : HasSum (fun a => b (a + Pi.single k 1) * Y.dp t a) z) : D x = y + z * ε := by
  have h2 : HasSum (fun a : Fin r → ℕ => b a * (if a k = 0 then 0 else Y.dp t (a - Pi.single k 1))) z := by
    refine ((add_left_injective (Pi.single k 1)).hasSum_iff fun a ha => ?_).1 ?_
    · rw [if_pos, mul_zero]
      by_contra z
      obtain ⟨a, rfl⟩ := N.split z
      exact ha ⟨a, rfl⟩
    · refine (congrArg (HasSum · _) (funext fun a => ?_)).mp hz
      rw [Function.comp, if_neg (by simp), add_tsub_cancel_right]
  refine (hx.map D hD).unique ?_
  convert hy.add (h2.mul_right ε) using 2 with a
  simp only [Function.comp, Derivation.leibniz, N.dp_der, smul_eq_mul, ht, mul_ite _ _ ε, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

variable [Fintype κ] (h : Y.Ok)
include h
theorem dp_le {t : Fin r → Y.A} (ht : ∀ s, ‖t s‖ ≤ (q : ℝ)⁻¹) (a : Fin r → ℕ) :
    ‖Y.dp t a‖ ≤ 1 ∧ ∀ s m, 2 * m ≤ a s + 1 → ‖Y.dp t a‖ ≤ (q : ℝ)⁻¹ ^ m := by
  have h1 : ∀ s m, 2 * m ≤ a s + 1 → ‖(((a s).factorial : ℕ) : ℚ_[q])⁻¹ • t s ^ a s‖ ≤ (q : ℝ)⁻¹ ^ m := by
    intro s m hs
    by_cases e : a s = 0
    · obtain rfl : m = 0 := by omega
      simp [e, h.odd.2.1]
    have h1 := sub_one_mul_padicValNat_factorial_lt_of_ne_zero q e
    have h2 := (Fact.out : q.Prime).two_le
    have h4 := h.odd.1
    have h3 : 2 * padicValNat q (a s).factorial < a s := (Nat.mul_le_mul_right _ (by omega)).trans_lt h1
    rw [norm_smul, norm_inv, Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast (a s).factorial_ne_zero), Padic.valuation_natCast,
      _root_.zpow_neg, zpow_natCast, ← inv_pow, inv_mul_le_iff₀ (pow_pos q0 _), ← pow_add]
    exact (norm_pow_le' _ (Nat.pos_of_ne_zero e)).trans ((pow_le_pow_left₀ (norm_nonneg _) (ht s) _).trans (pow_le_pow_of_le_one q0.le q1.le (by omega)))
  have h0 : ∀ T : Finset (Fin r), ‖∏ s ∈ T, (((a s).factorial : ℕ) : ℚ_[q])⁻¹ • t s ^ a s‖ ≤ 1 := fun T =>
    (ub h.odd.2.1).prod_mem fun s _ => (h1 s 0 (Nat.zero_le _)).trans_eq (pow_zero _)
  rw [Amb.dp, Nat.cast_prod, ← Finset.prod_inv_distrib, ← Finset.prod_smul]
  refine ⟨h0 _, fun s m hs => ?_⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ s)]
  exact (nml (h0 _)).trans (h1 s m hs)
theorem summable_dividedPowers {t : Fin r → Y.A} (ht : ∀ s, ‖t s‖ ≤ (q : ℝ)⁻¹) : Summable (Y.dp t) := by
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (NormedAddGroup.tendsto_nhds_zero.2 fun ε e0 => ?_)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one e0 (q1 (q := q))
  refine (Set.Finite.pi' fun _ => Set.finite_lt_nat (2 * m)).subset fun a ha s => ?_
  by_contra z
  exact ha (((dp_le h ht a).2 s m (by simp at z; omega)).trans_lt hm)

variable {s : Set κ} {i : κ} (hi : i ∈ s)
include hi
theorem scaled_primitive_norm_le (ε : ℤ) : (∀ k, ‖ε * (q * Y.X.ph i k)‖ ≤ (q : ℝ)⁻¹) ∧ (∀ a, Y.dp (fun k => ε * (q * Y.X.ph i k)) a ∈ Y.X.G s) ∧
    ∀ k l, δ Y k (ε * (q * Y.X.ph i l)) = if l = k then (ε : Y.A) else 0 := by
  have S := (h.sat.2 s ⟨i, hi⟩).2.1
  have a : ∀ k, ‖ε * (q * Y.X.ph i k)‖ ≤ (q : ℝ)⁻¹ := fun k => (nml (S.2.1 _ (intCast_mem _ _))).trans (by
    have := nq 1 (Y.X.ph i k)
    simp only [pow_one] at this
    exact this.trans_le (mul_le_of_le_one_right q0.le (S.2.1 _ (pG h hi k))))
  refine ⟨a, fun c => ?_, fun k l => ?_⟩
  · obtain ⟨N, N0, hN⟩ := dp_rat (fun k => mul_mem (intCast_mem _ ε) (mul_mem (natCast_mem _ q) (pG h hi k))) c (one_mem _)
    exact sat_nat S N0 (dp_le h a c).1 (by simpa using hN)
  · rw [← zsmul_eq_mul, ← nsmul_eq_mul, map_zsmul, map_nsmul, nsmul_eq_mul, ← neg_neg (_ * _), ← d_eq, (h.rules.1.dph i k l).1]
    by_cases e : k = l <;> simp [e, eq_comm]
theorem ser_G (ε : ℤ) {b : (Fin g → ℕ) → Y.A} (hb : ∀ a, b a ∈ Y.X.G s) :
    ∃ x ∈ Y.X.G s, HasSum (fun a => b a * Y.dp (fun k => ε * (q * Y.X.ph i k)) a) x := by
  obtain ⟨x, hx⟩ := summable_mul_of_norm_le_one₂ (summable_dividedPowers h (scaled_primitive_norm_le h hi ε).1) fun a => (h.sat.2 s ⟨i, hi⟩).2.1.2.1 _ (hb a)
  exact ⟨x, (G_cl h s).mem_of_tendsto hx (.of_forall fun T => sum_mem fun a _ => mul_mem (hb a) ((scaled_primitive_norm_le h hi ε).2.1 a)), hx⟩
theorem ser_δ {b : (Fin g → ℕ) → Y.A} (hb : ∀ a, b a ∈ Y.X.B s) {x z k} (hx : HasSum (fun a => b a * Y.dp (fun k => q * Y.X.ph i k) a) x)
    (hz : HasSum (fun a => b (a + Pi.single k 1) * Y.dp (fun k => q * Y.X.ph i k) a) z) : δ Y k x = z := by
  simpa using der_sum (δ Y k) (cδ h k) (ε := 1) (by simpa using (scaled_primitive_norm_le h hi 1).2.2 k) hx (y := 0) (by simpa [fun a => δB h (hb a)] using hasSum_zero) hz
theorem ser_P {b : (Fin g → ℕ) → Y.A} (hb : ∀ a, b a ∈ Y.X.B s) : ∃ x ∈ P Y s, HasSum (fun a => b a * Y.dp (fun k => q * Y.X.ph i k) a) x := by
  have G := fun (b : (Fin g → ℕ) → Y.A) (hb : ∀ a, b a ∈ Y.X.B s) => ser_G h hi 1 fun a => chartRing_le_extendedChartRing₂ h s (hb a)
  simp only [Int.cast_one, one_mul] at G
  obtain ⟨x, -, hx⟩ := G b hb
  refine ⟨x, coind h {x | ∃ b : (Fin g → ℕ) → Y.A, (∀ a, b a ∈ Y.X.B s) ∧ HasSum (fun a => b a * Y.dp (fun k => q * Y.X.ph i k) a) x} ?_ ⟨b, hb, hx⟩, hx⟩
  rintro x ⟨b, hb, hx⟩
  obtain ⟨y, hy, e⟩ := G b hb
  refine ⟨e.unique hx ▸ hy, fun V a _ k => ?_⟩
  obtain ⟨z, -, hz⟩ := G (fun a => b (a + Pi.single k 1)) fun _ => hb _
  exact a ⟨_, fun _ => hb _, (ser_δ h hi hb hx hz).symm ▸ hz⟩
theorem expand : ∃ π : Y.A → Y.A, ∀ x ∈ P Y s, π x ∈ Y.X.B s ∧
    HasSum (fun a => π (mon (fun k => δ Y k) a x) * Y.dp (fun k => q * Y.X.ph i k) a) x := by
  have mP : ∀ x ∈ P Y s, ∀ a, mon (fun k => δ Y k) a x ∈ P Y s := fun x hx a => N.mon_mem (· ∈ P Y s) (fun k _ y => δP h y k) a hx
  choose! π hG hπ using fun x (hx : x ∈ P Y s) => ser_G h hi (-1) fun a => stableSubring_le_extendedChartRing h s (mP x hx a)
  refine ⟨π, fun x hx => ⟨(h.sat.2 s ⟨i, hi⟩).2.2 _ (hG x hx) fun k => ?_, ?_⟩⟩
  · have := der_sum (δ Y k) (cδ h k) ((scaled_primitive_norm_le h hi (-1)).2.2 k) (hπ x hx)
      (by simpa only [N.mon_map (δ Y k) (δδ h k)] using hπ _ (δP h hx k)) (by simpa only [N.mon_succ (δδ h)] using hπ _ (δP h hx k))
    rw [d_eq, this]; simp
  · have h1 := (summable_mul_of_norm_le_one₂ (N.summable_on_prod_of_summable (summable_dividedPowers h (scaled_primitive_norm_le h hi 1).1) (summable_dividedPowers h (scaled_primitive_norm_le h hi (-1)).1))
      fun p => (h.sat.2 s ⟨i, hi⟩).2.1.2.1 _ (stableSubring_le_extendedChartRing h s (mP x hx (p.2 + p.1)))).hasSum
    have h2 := N.hs_anti h1 (h := fun c => mon (fun k => δ Y k) c x * Y.dp 0 c) fun c => by
      rw [show (0 : Fin g → Y.A) = (fun k => (1 : ℤ) * (q * Y.X.ph i k)) + fun k => (-1 : ℤ) * (q * Y.X.ph i k) by funext k; simp, N.dp_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [← mem_antidiagonal.1 hp, Finsupp.coe_add, add_comm]
    have h3 : HasSum (fun c => mon (fun k => δ Y k) c x * Y.dp 0 c) x := by
      convert hasSum_single (f := fun c => mon (fun k => δ Y k) c x * Y.dp 0 c) 0 fun a ha => ?_
      · rw [N.mon_zero, N.dp_zero, mul_one]
      · obtain ⟨k, hk⟩ := Function.ne_iff.1 ha
        rw [N.dp_kill hk rfl, mul_zero]
    rw [h2.unique h3] at h1
    refine h1.prod_fiberwise fun a => ?_
    convert (hπ _ (mP x hx a)).mul_right (Y.dp (fun k => q * Y.X.ph i k) a) using 2 with c
    simp only [N.mon_add (δδ h), Int.cast_one, one_mul]
    ring
theorem tail {b : (Fin g → ℕ) → Y.A} (hb : ∀ a, b a ∈ Y.X.B s) {x} (hx : HasSum (fun a => b a * Y.dp (fun k => q * Y.X.ph i k) a) x) :
    ‖x - b 0‖ ≤ (q : ℝ)⁻¹ := by
  have := hasSum_ite_sub_hasSum hx 0
  rw [N.dp_zero, mul_one] at this
  refine hs_norm this q0.le fun a => ?_
  split_ifs with ha
  · simp
  · obtain ⟨k, hk⟩ := Function.ne_iff.1 ha
    exact (nml ((h.sat.2 s ⟨i, hi⟩).1.2.1 _ (hb a))).trans
      (((dp_le h (by simpa using (scaled_primitive_norm_le h hi 1).1) a).2 k 1 (by simp at hk; omega)).trans_eq (pow_one _))
theorem P0_iff {ρ : ℝ} (hρ : (q : ℝ)⁻¹ ≤ ρ) {x} : x ∈ Y.P0 s ρ ↔ x ∈ P Y s ∧ ‖x‖ ≤ ρ := by
  constructor
  · intro hx
    obtain ⟨b, b0, hb⟩ := hx i hi
    obtain ⟨y, hy, e⟩ := ser_P h hi fun a => (b a).2
    exact ⟨e.unique hb ▸ hy, by simpa using ambient_norm_add_le_of_both_le ((tail h hi (fun a => (b a).2) hb).trans hρ) b0⟩
  · rintro ⟨hx, n⟩ j hj
    obtain ⟨π, hπ⟩ := expand h hj
    have hb := fun a => (hπ _ (N.mon_mem (· ∈ P Y s) (fun k _ y => δP h y k) a hx)).1
    refine ⟨fun a => ⟨_, hb a⟩, ?_, (hπ x hx).2⟩
    simpa using ambient_norm_add_le_of_both_le (((norm_sub_rev _ _).trans_le (tail h hj hb (hπ x hx).2)).trans hρ) n
theorem P0_one {x} : x ∈ Y.P0 s 1 ↔ x ∈ P Y s :=
  (P0_iff h hi q1.le).trans (and_iff_left_of_imp fun hx => (h.sat.2 s ⟨i, hi⟩).2.1.2.1 _ (stableSubring_le_extendedChartRing h s hx))
theorem prim (f : Fin g → Y.A) (hf : ∀ k, f k ∈ P Y s) (cl : ∀ k l, δ Y k (f l) = δ Y l (f k)) : ∃ x ∈ P Y s, ∀ k, δ Y k x = f k := by
  classical
  obtain ⟨π, hπ⟩ := expand h hi
  let b : (Fin g → ℕ) → Y.A := fun a => if e : ∃ p : (Fin g → ℕ) × Fin g, a = p.1 + Pi.single p.2 1 then π (mon (fun k => δ Y k) e.choose.1 (f e.choose.2)) else 0
  have hb : ∀ a, b a ∈ Y.X.B s := fun a => by
    simp only [b]
    split_ifs
    exacts [(hπ _ (N.mon_mem (· ∈ P Y s) (fun k _ y => δP h y k) _ (hf _))).1, zero_mem _]
  obtain ⟨x, hx, e⟩ := ser_P h hi hb
  refine ⟨x, hx, fun k => ser_δ h hi hb e ?_⟩
  convert (hπ _ (hf k)).2 using 3 with a
  have ex : ∃ p : (Fin g → ℕ) × Fin g, a + Pi.single k 1 = p.1 + Pi.single p.2 1 := ⟨(a, k), rfl⟩
  simp only [b, dif_pos ex]
  have := ex.choose_spec
  generalize ex.choose = p at this
  obtain ⟨c, l⟩ := p
  by_cases e : k = l
  · subst e; rw [add_right_cancel this]
  · obtain ⟨c, rfl⟩ := N.split (a := c) (s := k) (by have := congrFun this k; simp [e] at this; omega)
    rw [add_right_comm] at this
    rw [add_right_cancel this, N.mon_succ (δδ h), N.mon_succ (δδ h), cl]
end C
open C

theorem pdRow_of : PdRow := by
  intro q n n' g _ κ _ Y _ h _ s ⟨i, hi⟩
  refine ⟨⟨P Y s, Set.ext fun x => (P0_one h hi).symm, P_cl s, C.chartRing_le_stableSubring h s, fun t x hx => dP h hx t⟩, fun s' k ρ hρ x hx => ?_, fun f hf cl => ?_⟩
  · exact (P0_iff h (k hi) hρ).2 (((P0_iff h hi hρ).1 hx).imp_left (PP h k ·))
  choose N hN using hf
  obtain ⟨x, hx, e⟩ := prim h hi (fun k => q ^ (∑ l, N l) * f k) (fun k => by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k), pow_add, mul_assoc]
    exact mul_mem (pow_mem (natCast_mem _ _) _) ((P0_one h hi).1 (hN k))) fun k l => by rw [d_q, d_q, δ_eq, δ_eq, cl]
  have u : ∀ m : ℕ, q ^ m * (iq Y ^ m * -x) = -x := fun m => by rw [← mul_assoc, ← mul_pow, mul_comm _ (iq Y), primeInv_mul_prime, one_pow, one_mul]
  refine ⟨iq Y ^ (∑ l, N l + 1) * -x, ⟨∑ l, N l + 1, (P0_one h hi).2 ((u _).symm ▸ neg_mem hx)⟩, fun k => prime_pow_mul_left_cancel₂ (m := ∑ l, N l + 1) ?_⟩
  rw [← d_q, u, map_neg, d_eq, e]; ring

theorem gluRow_of (hE : ExpRow) (hA : AddRow) : GluRow := by
  intro q n n' g _ κ _ Y _ h _ F T t hF hN
  obtain ⟨E, a, b, c⟩ := glu_P hE hA h F T t hF hN
  exact ⟨E, a, b, fun i => ⟨fun k => ⟨1, (P0_one h (Set.mem_singleton i)).2 (by simpa using (c i).1 k)⟩,
    fun j => (P0_iff h (Set.mem_insert i _) le_rfl).2 ((c i).2 j)⟩⟩

theorem logRow_of : LogRow := by
  intro q n n' g _ κ _ Y _ h _ w hw c
  obtain ⟨v, hv⟩ := log_P h w (fun i j => (P0_iff h (Set.mem_insert i _) le_rfl).1 (hw i j)) c
  exact ⟨v, fun i j => ⟨⟨0, (P0_one h (Set.mem_insert i _)).2 (by simpa using (hv i j).1)⟩, (hv i j).2⟩⟩

end MumfordTateTateForms.LG.LevelRing
