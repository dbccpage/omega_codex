import Gln.GaussianModel.FiniteCovers.CostFunction.BaseFibreExchange.KeyEstimates
import Gln.GaussianModel.FiniteCovers.CostFunction.BaseFibreExchange.PartitionsAndJets

noncomputable section
namespace FiniteCoverTheory.Cost.Exchange
open GaussianFoundations GaussianFoundations.Rules Filter Topology MeasureTheory Set Real Probes Probes.Layers

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (P : Plane L Z) {ι : Type} [Fintype ι] {A : ι → L.Sub Unit} {b : Bool}
  {w w₁ k : ℕ} {h a η x u v c : ℝ}

def mirror (ζ : ℝ) (z : Z) : Z := z⁻¹ * Z.real ζ

theorem mirror_eq (ζ) (z : Z) : mirror ζ z = (z * (Z.real ζ)⁻¹)⁻¹ := by simp [mirror, Z.real_comm]
theorem continuous_mirror (ζ) : Continuous (mirror (Z := Z) ζ) := by unfold mirror; fun_prop
theorem preserving_mirror (ζ) : MeasurePreserving (mirror (Z := Z) ζ) := (measurePreserving_mul_right _ _).comp (Measure.measurePreserving_inv _)

def turned (b : Bool) (h ζ : ℝ) (A : L.Sub Unit) : L.Sub Unit := moved P (!b) (ζ + log h) (moved P b (log h) A)

theorem transpose_moved {σ : ι → Z → ℝ} (o : ∀ i, IsOpenProfile (σ i)) (le : ∀ i, σ i ≤ strip 1 a η) (pη : 0 ≤ η) (la : -1 / 2 ≤ a) (ua : a + η ≤ 0)
    (val : ∀ i, Value P true (1 / 2) (A i)) (n₁ : 0 < w₁) (p : 0 < h) (e : h * x = w) (lx : 1 ≤ x) (pk : 0 < k) (pc : 0 ≤ c)
    (fee : HasPenalisedSubbundle (12 * k) x v (obey P b w₁ (fun i => Z.adj (σ i)) A)) (lt : w₁ * v < x * u) (ζ) :
    HasPenalisedSubbundle (h * exp ζ * c) (h * exp ζ * w₁) (h * exp ζ * (u + c * ((u + 1) / k)))
      (obey P (!b) w (fun i => h • Z.shift (Z.real ζ) (σ i)) fun i => turned P b h ζ (A i)) := by
  have fee := fee.tr (by positivity) (rat_obey (fun i => (val i).rat) _) (Z.real (log h))
  rw [Z.exp_real, exp_log p, e, tr_obey (fun i => (o i).profile.adj) (fun i => (val i).rat), mul_comm h] at fee
  have o' i := ((o i).shift (Z.real (-log h))).smul p.le
  have val i := (val i).turned p b
  have t := transpose (P := P) (w := w) (b := b) (u := u) (v := h * v) (χ := fun i => h • Z.shift (Z.real (-log h)) (σ i)) n₁
    (Nat.cast_pos.1 (e ▸ by positivity : (0 : ℝ) < w)) (fin_strip P p.le (-log h + a) η) p
    (fun z hz => have m := mem_of_strip hz.ne'; ⟨by simp [strip_apply, m.1, m.2], by linarith [m.1], by linarith [m.2]⟩)
    (fun i z => by rw [strip_eq]; exact mul_le_mul_of_nonneg_left (le i _) p.le) val (by rw [mass_strip pη]; nlinarith) pk (by
      convert fee using 3 with i
      ext z; simp [Flow.adj, Flow.shift, Z.real_neg, exp_log p, Z.real_comm]; ring) (by rw [← e]; nlinarith) pc o'
  have t := t.tr pc (rat_obey (fun i => (val i).rat) _) (Z.real (ζ + log h))
  rw [Z.exp_real, exp_add, exp_log p, tr_obey (fun i => (o' i).profile) (fun i => (val i).rat), mul_comm _ h] at t
  simpa only [Flow.shift_smul, Flow.shift_shift, ← Z.real_add, neg_add_cancel_comm_assoc] using! t

theorem exists_short : ∃ C ≥ 0, ∀ ⦃ι : Type⦄ [Fintype ι] ⦃U : ι → Set Z⦄ ⦃A : ι → L.Sub Unit⦄ ⦃b⦄ ⦃w₁ w : ℕ⦄ ⦃ℓ a η h R : ℝ⦄, IsPartition 1 .univ U →
    (∀ i, Value P true (1 / 2) (A i)) → 0 < w₁ → ℓ ≤ 1 / 2 → 0 < η → -ℓ ≤ a → a + η ≤ 0 → 0 < h → 1 ≤ R → w₁ * R * h ≤ η ^ 2 * w →
    NearBoundedHeightSubbundle R (η ^ 5 / w₁) (cellwiseSubspace P b w₁ U A (strip 1 0 ℓ)) → ∀ ζ S,
      S = cellwiseSubspace P (!b) w (mirror ζ ⁻¹' U ·) (fun i => turned P b h ζ (A i)) (strip h (ζ + a) η) →
        ∃ Y, Bdl Y ∧ P.K w (strip h (ζ + a) η) ≤ Y ∧ w * exc Y S ≤ C * (h * η ^ 2) ∧ ht Y ≤ exp (ζ + a) * (w * cork S + C * (h * η ^ 2)) := by
  obtain ⟨B, pB, energy⟩ := exists_energy P
  refine ⟨5 * B + 120, by positivity, fun ι _ U A b w₁ w ℓ a η h R c val n₁ l pη la ua p lR big near ζ S eS => ?_⟩
  have w1 := (Nat.one_le_cast (α := ℝ)).2 n₁
  have uη : η ≤ 1 / 2 := by linarith
  obtain ⟨x, e⟩ : ∃ x, h * x = w := ⟨w / h, by field_simp⟩
  have big : w₁ * R ≤ η ^ 2 * x := le_of_mul_le_mul_right (by rw [← e] at big; linarith) p
  have wx : w₁ ≤ η ^ 2 * x := (le_mul_of_one_le_right (by positivity) lR).trans big
  have px : 0 < x := pos_of_mul_pos_right (a := η ^ 2) (by linarith) (by positivity)
  have lx : 1 ≤ x := w1.trans (wx.trans (mul_le_of_le_one_left px.le (pow_le_one₀ pη.le (by linarith))))
  have c' := part_preimage c continuous_inv (Measure.measurePreserving_inv _)
  have f := fin_strip P zero_le_one a η
  have o i := open_cell f.1 (c'.isOpen i)
  obtain ⟨D, eD, D0, D1⟩ : ∃ D, deficit (Inv.inv ⁻¹' U ·) A (strip 1 a η) = D ∧ D ∈ Icc 0 η :=
    ⟨_, rfl, by simpa only [mass_strip pη.le, one_mul] using deficit_mem (A := A) c' f.1⟩
  have adj i : (U i).indicator (Z.adj (strip 1 a η)) = Z.adj ((Inv.inv ⁻¹' U i).indicator (strip 1 a η)) := by
    ext z; by_cases m : z ∈ U i <;> simp [Flow.adj, m]
  have ea : exp a * D ≤ η := (mul_le_of_le_one_left D0 (exp_le_one_iff.2 (by linarith))).trans D1
  obtain ⟨k, lk, uk⟩ : ∃ k : ℕ, x ≤ k * η ^ 3 ∧ k * η ^ 3 ≤ 2 * x := ⟨⌈x / η ^ 3⌉₊, (div_le_iff₀ (by positivity)).1 (Nat.le_ceil _), by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ x / η ^ 3)).le
    rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)] at this; linarith [pow_le_one₀ (n := 3) pη.le (by linarith)]⟩
  have pk : (0 : ℝ) < k := pos_of_mul_pos_left (px.trans_le lk) (by positivity)
  have fee : HasPenalisedSubbundle (12 * k) x (x * (exp a * D + (B + 28) * η ^ 2) / w₁) (cellwiseSubspace P b w₁ U A (Z.adj (strip 1 a η))) := by
    have le : Z.adj (strip 1 a η) ≤ strip 1 0 ℓ := fun z => by
      simp only [Flow.adj, strip_apply, Z.pos_inv]
      split_ifs with i j
      exacts [by rw [mul_one]; exact inv_le_one_of_one_le₀ (one_le_exp j.1.le), (j ⟨by linarith, by linarith⟩).elim, by simp, by simp]
    have m : mass (strip 1 0 ℓ : Z → ℝ) ≤ 1 / 2 := by rw [mass_strip (by linarith)]; linarith
    have m' := (mass_mono f.adj.profile (open_strip zero_le_one 0 ℓ).profile le).trans m
    have hK : ht (P.K w₁ (Z.adj (strip 1 a η))) ≤ 1 / 2 + B := by
      have := ht_sup_K (w := w₁) f.adj (by linarith) Bdl.bot
      rw [bot_sup_eq, jetCorank_unit_eq_one_sub_rk, comass_adj, mass_strip pη.le, Plane.E, Rules.Square.E_adj f.1, ht_bot, rk_bot] at this
      linarith [div_le_self f.nonneg w1, energy 1 zero_le_one a η ⟨pη.le, uη⟩, mul_le_of_le_one_right pB (exp_le_one_iff.2 (by linarith : a ≤ 0))]
    obtain ⟨X, bd, hX, d⟩ := near.sup (.of_isBundle_of_height_le (P.isBundle_K w₁ f.adj) hK le_rfl)
    rw [cellwiseSubspace_sup c (open_strip zero_le_one 0 ℓ) (by linarith) f.1.adj le, add_zero, le_div_iff₀' (by positivity)] at d
    have co : w₁ * cork (cellwiseSubspace P b w₁ U A (Z.adj (strip 1 a η))) ≤ exp (a + η) * D := by
      rw [mul_corank_tiled_eq_deficit c f.1.adj (by linarith) (fun i => (val i).any b) (by linarith), ← eD, deficit, deficit, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [adj, mass_adj, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (comass_le (o i).profile fun z e => (mem_of_strip (indicator_apply_ne_zero.1 e).2).2.le)
        (sub_nonneg.2 (rk_le_one _))
    generalize cellwiseSubspace P b w₁ U A (Z.adj (strip 1 a η)) = T at d co ⊢
    have e₁ : w₁ * exc X T ≤ η ^ 5 := le_trans (by rw [dist_comm]; gcongr; exact excess_le_dist₂ ..) d
    have e₂ : w₁ * cork X ≤ exp a * D + 5 / 2 * η ^ 2 := by
      rw [jetCorank_unit_eq_one_sub_rk] at co ⊢; rw [exp_add] at co
      linarith [mul_le_mul_of_nonneg_left (abs_le.1 (abs_rk_sub_le T X)).2 w₁.cast_nonneg, mul_le_mul_of_nonneg_left ea pη.le,
        mul_le_mul_of_nonneg_left (exp_le_two_mul pη.le uη) (by positivity : 0 ≤ exp a * D),
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pη.le uη 3) (sq_nonneg η), sq_nonneg η]
    refine ⟨X, bd, (le_div_iff₀' (by positivity)).2 ?_⟩
    linarith [mul_le_mul_of_nonneg_left e₁ pk.le, mul_le_mul_of_nonneg_left e₂ px.le, mul_le_mul_of_nonneg_left hX w₁.cast_nonneg,
      mul_le_mul_of_nonneg_left wx pB, mul_le_mul_of_nonneg_left uk (sq_nonneg η)]
  simp only [cellwiseSubspace, adj] at fee
  have cell i : (mirror ζ ⁻¹' U i).indicator (strip h (ζ + a) η) = h • Z.shift (Z.real ζ) ((Inv.inv ⁻¹' U i).indicator (strip 1 a η)) := by
    ext z; rw [strip_eq]
    by_cases m : mirror ζ z ∈ U i <;> have m' := m <;> simp only [mirror_eq, mul_inv_rev, inv_inv] at m' <;> simp [Flow.shift, m, m']
  obtain ⟨X, bd, hX⟩ := transpose_moved P (u := exp a * D + (B + 29) * η ^ 2) (c := x / η) o (fun i => indicator_le_self' fun z _ => f.1.nonneg z) pη.le
    (by linarith) ua val n₁ p e lx (Nat.cast_pos.1 pk) (by positivity) fee (by rw [mul_div_cancel₀ _ (by positivity)]; gcongr; norm_num) ζ
  simp only [← cell] at hX
  rw [← cellwiseSubspace, ← eS] at hX
  have m : mass (strip h (ζ + a) η : Z → ℝ) + h * (1 / 2) ≤ w := by rw [mass_strip pη.le, ← e, ← mul_add]; gcongr; linarith
  have co : w * cork S = h * D := by
    rw [eS, mul_corank_tiled_eq_deficit (A := fun i => turned P b h ζ (A i)) (part_preimage c (continuous_mirror ζ) (preserving_mirror ζ)) (open_strip p.le ..) (by linarith)
      (fun i => ((val i).turned p b).moved _) m, ← eD]
    simp only [deficit, cell, mass_smul, mass_shift, turned, rk_moved, Finset.mul_sum, mul_assoc]
  have η2 : η ^ 2 ≤ η := pow_le_of_le_one pη.le (by linarith) two_ne_zero
  have price : x / η * ((exp a * D + (B + 29) * η ^ 2 + 1) / k) ≤ (B + 31) * η ^ 2 := calc
    _ ≤ k * η ^ 3 / η * ((B + 31) / k) := by gcongr ?_ / _ * (?_ / _); linarith [mul_le_mul_of_nonneg_left (η2.trans uη) pB]
    _ = _ := by field_simp
  have ν : 0 < h * exp ζ := by positivity
  have price := mul_le_mul_of_nonneg_left price ν.le
  have cX := jetCorank_nonneg X; have eX := exc_nonneg X S
  have fin := fin_strip P p.le (ζ + a) η
  refine ⟨X ⊔ P.K w _, Bdl.sup bd (P.isBundle_K w fin), le_sup_right, ?_, (ht_sup_K fin (by linarith) bd).trans ?_⟩
  · rw [exc, sup_assoc, sup_eq_right.2 (eS ▸ le_cellwiseSubspace (part_preimage c (continuous_mirror ζ) (preserving_mirror ζ)) fin.1 (by linarith) : P.K w _ ≤ S), ← exc, ← e]
    have : x / η * exc X S ≤ (5 * B + 120) * η := le_of_mul_le_mul_left (by
      linarith [ht_nonneg bd, (by positivity : 0 ≤ h * exp ζ * w₁ * cork X), mul_le_mul_of_nonneg_left ea ν.le,
        mul_le_mul_of_nonneg_left η2 (by positivity : 0 ≤ h * exp ζ * (2 * B + 60)), (by positivity : 0 ≤ h * exp ζ * (3 * B + 59) * η)]) ν
    rw [div_mul_eq_mul_div, div_le_iff₀ pη] at this
    linarith [mul_le_mul_of_nonneg_left this p.le]
  · have c₁ : comass (strip h (ζ + a) η : Z → ℝ) ≤ exp ζ * (h * w₁) := (comass_strip_le p.le pη.le).trans (by gcongr <;> linarith)
    have c₂ : P.E (strip h (ζ + a) η) / w ≤ h * (B * exp (ζ + a)) * η ^ 2 := by
      rw [← e, div_le_iff₀ (by positivity)]
      linarith [energy h p.le (ζ + a) η ⟨pη.le, uη⟩, mul_le_mul_of_nonneg_left (w1.trans wx) (by positivity : 0 ≤ h ^ 2 * (B * exp (ζ + a)))]
    rw [exp_add] at c₂ ⊢; rw [co]
    linarith [mul_le_mul_of_nonneg_right c₁ cX, (by positivity : 0 ≤ h * exp ζ * (x / η) * exc X S),
      mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp a] : 1 ≤ 2 * exp a) (by positivity : 0 ≤ h * exp ζ * (2 * B + 60) * η ^ 2)]

end FiniteCoverTheory.Cost.Exchange
