import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.Majorant.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.HalfBall.ThetaUnitSeries
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.Signs

noncomputable section

namespace FormsAsCovers.Summit.Far.Boxes.Series

open Grand Grand.𝔸 Grand.Chain Real Set Filter FormsAsCovers.Tube FormsAsCovers.Graph FormsAsCovers.Graph.GraphBandOrders NumberField FormsAsCovers.Infinity.Pole
open scoped SchwartzMap

variable {n : ℕ} [NeZero n] {c : Chain n}

theorem dilate_le {F : 𝓢(Euc (Fin n), ℝ)} {a : ℝ} (pos : 0 < a) (e : ⇑F = fun x => seed (a • x)) (h : Turns c) (z : c.z = 0) (z' : c.mirror.z ≠ 0) :
    |c.G (Test.cell F 0 1)| ≤ |2 ^ n - 1| * log 2 / a ^ n * c.mirror.z := by
  have p := (isPair_seed (d := n)).dilate pos
  have q := ((isPair_gauss (d := n)).sub (isPair_gauss.dilate two_pos)).dilate pos
  obtain ⟨G, k⟩ := q.schwartz
  rw [← k] at q
  rw [← e] at p
  have L := log_pos one_lt_two
  rw [show |2 ^ n - 1| * log 2 / a ^ n = |2 ^ n * ∫ x, Test.cell G 0 1 x| * log 2 by
    rw [mul_div_right_comm, ← abs_of_pos (pow_pos pos n), ← abs_div, q.integral_cell]; congr 2; simp; field_simp]
  have none (σ) : densityTime c σ = 0 := by_contra fun k => z' ((c.mirror_z_eq_zero (inTube_of_mem (densityTime_ne_zero.1 k).some_mem)).2 z)
  have zero {φ : Test (Fin n) ℝ} (a : ∀ x, real x = 0 → φ x = 0) (b : ∀ ξ ∈ perp c.core, Test.mirror φ ξ = 0) : c.G φ = 0 := by
    have m (t) : c.mass 1 t φ = 0 := (em (t ∈ c.times 1)).elim (fun T => MeasureTheory.integral_eq_zero_of_ae ((c.ae_mem_group 1 z t).mono fun x m =>
      a x (h.real_eq_zero z none (c.atomic_radius T) (c.group_of_mem T ▸ m)))) (c.mass_of_notMem 1 · φ)
    simp [c.G_eq (φ := φ) 1 0 (by simpa using b 0 (zero_mem _)), before, m, a, second_half_eq_zero b]
  by_cases l : HasRealLine c.core
  · rw [zero (fun x o => by simp [Test.cell_apply, o, e]) fun ξ m => by simp [p.mirror_apply, h.perp_real l m], abs_zero]
    exact mul_nonneg (by positivity) c.mirror.z_nonneg
  have two : (2⁻¹ : ℚ) ≠ 0 := by simp
  have := zero (φ := Test.cell F 0 1 - (2 ^ n : ℝ) • (shrink 2⁻¹ (Test.cell G 0 1) - Test.cell G 0 1))
    (fun x o => by simp [shrink_apply two, Test.cell_apply, o, e, k]) fun ξ m => by
      simp only [map_sub, Test.mirror.map_smul, mirror_shrink two, inv_inv, Test.sub_apply, Test.smul_apply, shrink_apply two_ne_zero, p.mirror_apply, q.mirror_apply, real_two]
      by_cases o : finite ξ ∈ 𝔸.lattice (Fin n) 1 <;> simp only [h.double l m, o] <;> simp [seed, smul_comm a⁻¹ (2 : ℝ)]
      field_simp; ring
  have neg : c.mirror.anomaly 2 ≤ 0 := le_of_not_ge fun l => z' (by simp [Chain.z, l])
  simp only [map_sub, map_smul, c.G_shrink two, cell_zero, k, smul_zero, gauss_zero, anomaly_inv, sub_eq_zero] at this
  rw [Chain.z, max_eq_left (neg_nonneg.2 neg), mul_assoc, mul_div_cancel₀ _ L.ne', ← abs_of_nonpos neg, ← abs_mul, this]
  exact le_of_eq (congrArg _ (by rw [smul_eq_mul]; ring))

variable (n) in
theorem exists_fibres (j : ℕ) : ∃ (e : ℕ) (A : ℝ), ∀ M : ℕ, M ≠ 0 → (shrink M (origin n)).sobolev j ≤ A * M ^ e := by
  obtain ⟨k, A, A0, sobolev⟩ := Test.sobolev_le (Fin n) j
  refine ⟨k + k, A * (origin n).seminorm k, fun M z => ?_⟩
  have q : (M : ℚ) ≠ 0 := mod_cast z
  have one : (1 : ℝ) ≤ M := mod_cast z.bot_lt
  let a : 𝔸ˣ := (Units.mk0 _ q).map (algebraMap ℚ 𝔸).toMonoidHom
  have size := Test.seminorm_dilate_le a⁻¹ (origin n) k
  rw [inv_inv, show a.1.1 = M from Rat.cast_natCast M, show a⁻¹.1.1 = (M : ℝ)⁻¹ from (Rat.cast_inv _).trans (congrArg _ (Rat.cast_natCast M)), abs_inv, Nat.abs_cast, max_eq_right one,
    max_eq_left (inv_le_one_of_one_le₀ one), one_mul, show Test.dilate a⁻¹ (origin n) = shrink M (origin n) from
      DFunLike.ext _ _ fun x => .trans (congrArg (origin n) (algebraMap_smul 𝔸 (M : ℚ) x) :) (shrink_apply q ..).symm] at size
  grw [sobolev, Test.gauge_le (level_shrink (by simp) z) z size]; exact le_of_eq (by ring)

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [RankOne n] [IsGauss (Fld n)]

variable (c) in
def IsPlanar : Prop := c.IsFixed ∧ (0 < c.z → 0 < c.mirror.z → IsQuaternion c)

theorem exists_poles (two : n = 2) : ∃ M : ℝ, ∀ t ⦃c : Chain n⦄, IsPlanar c → 0 ≤ c.val (thetaUnit n t) + M * exp (16 * |t|) * (c.z + c.mirror.z) := by
  obtain ⟨M, M0, order⟩ := exists_isOrder_theta two
  have p : IsPair (seedMap n) (seedMap n) := by simpa using isPair_seed
  obtain ⟨A, A0, leg⟩ : ∃ A ≥ 0, ∀ t ⦃c : Chain n⦄, Turns c → c.z = 0 → c.mirror.z ≠ 0 → |c.G (Test.cell (GraphBandOrders.moved (seedMap n) t (.refl ..)) 0 1)| ≤ A * exp (-t) * c.mirror.z :=
    ⟨|2 ^ n - 1| * log 2, by positivity, fun t _ h z z' => (dilate_le (exp_pos (t / n)) (by ext; simp; rfl) h z z').trans_eq
      (by rw [← exp_nat_mul, mul_div_cancel₀ _ (NeZero.ne _), exp_neg, div_eq_mul_inv])⟩
  refine ⟨M + A, fun t c ⟨f, both⟩ => ?_⟩
  have x := c.z_nonneg; have y := c.mirror.z_nonneg; have t0 := abs_nonneg t
  by_cases no : IsFinite c
  · exact add_nonneg (((order t _ f).finite no).nonneg fun σ => mul_nonneg (graph_nonneg ..) (profile_pos two.le _).le) (by positivity)
  by_cases! z : c.z = 0 ∨ c.mirror.z = 0; swap
  · linarith [(abs_le.1 ((order t _ f).pole (both (x.lt_of_ne' z.1) (y.lt_of_ne' z.2)))).1, mul_nonneg (depth_nonneg c) (profile_pos two.le (spot c - t)).le,
      show 0 ≤ A * exp (16 * |t|) * (c.z + c.mirror.z) by positivity]
  refine neg_le_iff_add_nonneg.1 (abs_le.1 ?_).1
  rw [show c.val (thetaUnit n t) = (square c).G (Test.cell (GraphBandOrders.moved (seedMap n) t (.refl ..)) 0 1) by
    simp [thetaUnit, IsPair.exponent, square, smul_G, (p.moved t _).integral_cell]]
  obtain z | z := z
  · refine (leg t (turns f) (by simpa) (by simpa [IsFinite, z] using no)).trans ?_
    gcongr; exacts [z_nonneg _, le_add_of_nonneg_left M0, by linarith [neg_le_abs t], by simp [z]]
  have := leg (-t) (turns_mirror f) (by simpa) (by simpa [IsFinite, z] using no)
  rw [mirror_G, (p.moved (-t) _).mirror, neg_neg, show Test.cell (exp t • GraphBandOrders.moved (seedMap n) t (.refl ..)) 0 1 = exp t • Test.cell (GraphBandOrders.moved (seedMap n) t (.refl ..)) 0 1 by
    ext; simp [Test.cell_apply], map_smul, smul_eq_mul, abs_mul, abs_exp, mul_comm A, mul_assoc] at this
  exact (le_of_mul_le_mul_left this (exp_pos t)).trans (mul_le_mul ((le_add_of_nonneg_left M0).trans (le_mul_of_one_le_right (by positivity) (one_le_exp (by positivity))))
    (by simp [z]) (z_nonneg _) (by positivity))

theorem exists_order (two : n = 2) (K e : ℕ) : ∃ C ≥ 0, ∀ᶠ o in atTop, ∀ ⦃c : Chain n⦄ ⦃B⦄, c.IsFixed → IsFinite c →
    (∀ I : Finset ℤ, ∑ t ∈ I, exp (-(K + 1) * |(t : ℝ)|) * c.val (thetaUnit n t) ≤ B) → (∀ M : ℕ, M ≠ 0 → c.zp M ≤ M ^ e * B ∧ c.mirror.zp M ≤ M ^ e * B) → BoundsTestsByGauge o (C * B) c := by
  obtain ⟨a, a0, low⟩ := (isCompact_Icc (a := 0) (b := 1)).exists_forall_le' (decays_profile (d := n) 0).choose_spec.continuous.continuousOn fun σ _ => profile_pos two.le σ
  obtain ⟨k, A, A0, level⟩ := exists_level n K
  obtain ⟨C, C0, main⟩ := exists_boundsTestsByGauge (squareFrame n)⁻¹ (k + e)
  obtain ⟨b, b0, eq⟩ : ∃ b ≥ 0, exp (K + 1) / a = b := ⟨_, by positivity, rfl⟩
  refine ⟨C * (A * (288 * b + 1)), by positivity, main.mono fun o main c B fixed z thetas fibres => ?_⟩
  have B0 : 0 ≤ B := thetas ∅
  obtain ⟨m, s, sum, splits⟩ := exists_splits two fixed z K
  have pos (t : ℤ) σ : 0 ≤ exp (-(K + 1) * |(t : ℝ)|) * (graph c σ * profile n (σ - t)) := mul_nonneg (exp_pos _).le (mul_nonneg (graph_nonneg ..) (profile_pos two.le _).le)
  have top : m ≤ b * B := hasSum_le_of_sum_le sum fun I => by
    grw [← thetas (I.image Int.floor), ← Finset.sum_le_sum fun (t : ℤ) _ => sum_le_hasSum I (fun σ _ => pos t σ) ((hasSum_thetaUnit fixed z t).mul_left _), Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun σ m => ?_
    have := graph_nonneg c σ
    grw [← Finset.single_le_sum (fun t _ => pos t σ) (Finset.mem_image_of_mem _ m), ← low (σ - ⌊σ⌋) ⟨Int.fract_nonneg σ, (Int.fract_lt_one σ).le⟩, ← eq,
      show -(K + 1) * |σ| ≤ K + 1 + -(K + 1) * |(⌊σ⌋ : ℝ)| by
        linarith [mul_le_mul_of_nonneg_left (show |(⌊σ⌋ : ℝ)| ≤ |σ| + 1 by have a := Int.floor_le σ; have b := Int.lt_floor_add_one σ; clear * - a b; grind) (K.cast_add_one_pos (α := ℝ)).le],
      exp_add (K + 1)]
    exact le_of_eq (by field_simp)
  have half {d : Chain n} {s} (h : Splits K d s (288 * m)) (l : ∀ M : ℕ, M ≠ 0 → d.zp M ≤ M ^ e * B) (f : Test (Fin n) ℝ) (z : f 0 = 0) :
      d.upto s f ≤ f.gauge (k + e) * (A * (288 * b + 1) * B) := by
    have one : (1 : ℝ) ≤ f.level := Nat.one_le_cast.2 f.level_pos
    have more : 0 ≤ 288 * b * B := by positivity
    refine (level (B := f.level ^ e * ((288 * b + 1) * B)) (h.mono ((le_mul_of_one_le_left (by positivity) (one_le_pow₀ one)).trans' (by linarith))) (by positivity) f z
      ((le_mul_of_one_le_left (by positivity) one).trans' ((le_max_left _ 0).trans ((l _ f.level_ne_zero).trans (by gcongr; linarith))))).trans ?_
    grw [← f.le_gauge le_rfl (k.le_add_right e), Test.gauge]; exact le_of_eq (by ring)
  exact mul_assoc C _ B ▸ main (by positivity) ⟨s, fun f z => ⟨half splits (fun M h => (square_chainWeight c M).1.trans_le (fibres M h).1) f z,
    half splits.mirror (fun M h => (square_chainWeight c M).2.trans_le (fibres M h).2) f z⟩⟩

theorem exists_series (two : n = 2) (j : ℕ) : ∃ (ψ : ℕ → Test (Fin n) ℝ) (D : ℕ → ℝ), Summable (ψ · |>.gauge j) ∧ Summable D ∧
    (∀ i ⦃c : Chain n⦄, IsPlanar c → 0 ≤ c.G (ψ i) + D i * (c.z + c.mirror.z)) ∧
    ∃ C ≥ 0, ∀ᶠ o in atTop, ∀ ⦃c : Chain n⦄ ⦃B⦄, IsPlanar c → IsFinite c → HasSum (c.G <| ψ ·) B → BoundsTestsByGauge o (C * B) c := by
  obtain ⟨A, A0, (gauge : ∀ t, (thetaUnit n t).val.gauge j ≤ A * exp (2 * j * |t|))⟩ :=
    (IsPair.gauge_le (F := seedMap n) (G := seedMap n) (by simpa using isPair_seed) (by simp) (by simp) j).imp fun _ => And.imp_right (· · (.refl ..))
  obtain ⟨⟨M, poles⟩, e, F, fibres⟩ := And.intro (exists_poles two) (exists_fibres n j)
  obtain ⟨K, eK⟩ : ∃ K : ℕ, (K : ℝ) = 2 * j + 16 := ⟨2 * j + 16, by simp⟩
  have first {b : ℝ} (l : b < K + 1) (x) : Summable fun t : ℤ => exp (-(K + 1) * |(t : ℝ)|) * (x * exp (b * |(t : ℝ)|)) := by
    have s := summable_exp_nat_mul_iff.2 (sub_neg.2 l)
    exact ((Summable.of_nat_of_neg (f := fun t : ℤ => exp (|(t : ℝ)| * (b - (K + 1)))) (by simpa using s) (by simpa using s)).mul_left x).congr fun t => by
      rw [mul_left_comm, ← exp_add]; ring_nf
  have second (x : ℝ) : Summable fun M : ℕ+ => x * ((M : ℝ) ^ 2)⁻¹ := ((summable_nat_pow_inv.2 one_lt_two).comp_injective PNat.coe_injective).mul_left x
  let f (b : Bool) (M : ℕ+) := ((M : ℝ) ^ (e + 3))⁻¹ • cond b (shrink M (origin n)) (shrink M (origin n)).mirror
  have one (M : ℕ+) : (1 : ℝ) ≤ M := Nat.one_le_cast.2 M.2
  have value b M (c : Chain n) : c.G (f b M) = ((M : ℝ) ^ (e + 3))⁻¹ * ((cond b c c.mirror).zp M - (cond b c c.mirror).z * log M) := by
    rw [map_smul, ← anomaly_nat _ M.ne_zero]; cases b; exacts [congrArg _ (mirror_G ..).symm, rfl]
  have small b : Summable (f b · |>.gauge j) := (second |F|).of_nonneg_of_le (fun _ => Test.gauge_nonneg ..) fun M => by
    have h := max_le_iff.1 (fibres M M.ne_zero); have := one M
    grw [Test.gauge_smul, show Test.gauge (cond b _ _) j ≤ F * M ^ e from b.rec h.2 h.1, le_abs_self F, norm_of_nonneg (by positivity),
      ← pow_le_pow_right₀ this (e + 2).le_succ]
    exact le_of_eq (by field_simp; ring)
  have low b (M : ℕ+) (c : Chain n) : 0 ≤ c.G (f b M) + 1 * ((M : ℝ) ^ 2)⁻¹ * (c.z + c.mirror.z) := by
    have := one M; have x := c.z_nonneg; have y := c.mirror.z_nonneg
    grw [value, ← fibreWeight_nonneg, show (cond b c c.mirror).z ≤ c.z + c.mirror.z by cases b <;> simpa, log_le_self (by positivity), zero_sub, mul_neg, ← pow_le_pow_right₀ this (Nat.le_add_left 3 e)]
    exact le_of_eq (by field_simp; ring)
  let ψ : ℤ ⊕ ℕ+ ⊕ ℕ+ → Test (Fin n) ℝ := Sum.elim (fun t => exp (-(K + 1) * |(t : ℝ)|) • (thetaUnit n t).val) (Sum.elim (f true) (f false))
  let D : ℤ ⊕ ℕ+ ⊕ ℕ+ → ℝ := Sum.elim (fun t => exp (-(K + 1) * |(t : ℝ)|) * (M * exp (16 * |(t : ℝ)|))) (Sum.elim (fun M => 1 * ((M : ℝ) ^ 2)⁻¹) fun M => 1 * ((M : ℝ) ^ 2)⁻¹)
  have regular i ⦃c : Chain n⦄ (fixed : IsPlanar c) : 0 ≤ c.G (ψ i) + D i * (c.z + c.mirror.z) := by
    obtain t | M | M := i
    exacts [(mul_nonneg (exp_pos (-(K + 1) * |(t : ℝ)|)).le (poles t fixed)).trans_eq (by simp only [ψ, D, Sum.elim_inl, map_smul, val_apply, smul_eq_mul]; ring), low .., low ..]
  obtain ⟨σ⟩ : Nonempty (ℕ ≃ ℤ ⊕ ℕ+ ⊕ ℕ+) := inferInstance
  refine ⟨ψ ∘ σ, D ∘ σ, σ.summable_iff.2 (.sum (ψ · |>.gauge j) ((first (b := 2 * j) (by linarith) A).of_nonneg_of_le (fun _ => Test.gauge_nonneg ..) fun t =>
    (Test.gauge_smul ..).trans_le (by grw [gauge, norm_of_nonneg (exp_pos _).le])) (.sum _ (small _) (small _))),
    σ.summable_iff.2 (.sum _ (first (by linarith [j.cast_nonneg (α := ℝ)]) M) (.sum _ (second 1) (second 1))), (regular <| σ ·),
    (exists_order two K (e + 3)).imp fun C => .imp_right fun h => h.mono fun o main c B fixed z sum => ?_⟩
  replace sum : HasSum (c.G <| ψ ·) B := σ.hasSum_iff.1 sum
  have pos i : 0 ≤ c.G (ψ i) := by simpa [z.1, z.2] using regular i fixed
  have each b (M : ℕ+) (h : c.G (f b M) ≤ B) : (cond b c c.mirror).zp M ≤ M ^ (e + 3) * B := by
    rwa [value, show (cond b c c.mirror).z = 0 from b.rec z.2 z.1, zero_mul, sub_zero, inv_mul_le_iff₀ (by have := one M; positivity)] at h
  exact main fixed.1 z (fun I => by simpa [ψ] using sum_le_hasSum (I.map .inl) (fun i _ => pos i) sum) fun M p =>
    ⟨each true ⟨M, p.bot_lt⟩ (le_hasSum sum (.inr (.inl _)) fun i _ => pos i), each false ⟨M, p.bot_lt⟩ (le_hasSum sum (.inr (.inr _)) fun i _ => pos i)⟩

end FormsAsCovers.Summit.Far.Boxes.Series
