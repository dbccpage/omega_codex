import Gln.GaussianModel.FormsAsCovers.Boundary.LowerBound.FlatMajorant

noncomputable section
namespace FormsAsCovers.Boundary.Lower
open Grand Grand.𝔸 Grand.Chain MeasureTheory Filter Topology Finset
open scoped Matrix
variable {n : ℕ} {c : Chain n} {w ρ s ε : ℝ} {g q : GL (Fin n) ℝ} {x : Fin n → 𝔸} {i : Fin n}

def IsLower (g : GL (Fin n) ℝ) : Prop := ∀ ⦃i j⦄, i < j → g.1 i j = 0

def Close (w : ℝ) (g : GL (Fin n) ℝ) (i : Fin n) : Prop := ∀ j, |(g.1 - 1) j i| < w

theorem Close.mono {w'} (h : Close w g i) (l : w ≤ w') : Close w' g i := fun j => (h j).trans_le l

open scoped Matrix.Norms.Operator in
theorem map_nhds_one : map Units.val (𝓝 (1 : GL (Fin n) ℝ)) = 𝓝 1 := Units.isOpenEmbedding_val.map_nhds_eq 1

theorem eventually_close (z : 0 < w) : ∀ᶠ g : GL (Fin n) ℝ in 𝓝 1, ∀ i, Close w g i := eventually_all.2 fun i => eventually_all.2 fun j =>
  (((Units.continuous_val.sub continuous_const).matrix_elem j i).abs.tendsto _).eventually_lt_const (by simpa)

theorem exists_close {V} (m : V ∈ 𝓝 (1 : GL (Fin n) ℝ)) : ∃ w > 0, ∀ g, (∀ i, Close w g i) → g ∈ V :=
  have ⟨w, z, h⟩ := (Metric.mem_nhds_iff (α := Fin n → Fin n → ℝ)).1 (map_nhds_one ▸ image_mem_map (m := Units.val) m)
  ⟨w, z, fun _ a => Units.val_injective.mem_set_image.1 (h ((dist_pi_lt_iff z).2 fun j => (dist_pi_lt_iff z).2 (a · j)))⟩

def probe (i : Fin n) (w : ℝ) : Test (Fin n) ℝ := diff i (splitProductTest n i wide (narrow w))

open Classical in
theorem productBump_wide_narrow_apply (z : 0 < w) (x) :
    splitProductTest n i wide (narrow w) x = if Integral x then (∏ j with j < i, wide (x j).1) * ∏ j with i ≤ j, narrow w (x j).1 else 0 := by
  simp only [splitProductTest_apply isEvenBump_two_wide (isEvenBump_narrow z), lift, Fintype.prod_ite_zero]
  unfold Integral; split_ifs <;> simp [ite_apply, prod_ite]

theorem splitProductTest_nonneg (z : 0 < w) (x) : 0 ≤ splitProductTest n i wide (narrow w) x := (isEvenBump_two_wide.areEvenBumps_ite (isEvenBump_narrow z) _).nonneg x

theorem splitProductTest_le {w' y} (z : 0 < w) (z' : 0 < w') (m : Integral y) (e : ∀ j, (y j).1 = if j < i then (x j).1 else 0) :
    splitProductTest n i wide (narrow w) x ≤ splitProductTest n i wide (narrow w') y := by
  by_cases a : Integral x
  · simp only [productBump_wide_narrow_apply z, productBump_wide_narrow_apply z', a, m, ite_true]
    exact mul_le_mul (prod_congr rfl (by simp +contextual [e])).le (prod_le_prod₀ (fun _ _ => (isEvenBump_narrow z).nonneg _)
      (by simp +contextual [e, not_lt.2, narrow_zero z', narrow_le z])) (prod_nonneg fun _ _ => (isEvenBump_narrow z).nonneg _) (prod_nonneg fun _ _ => isEvenBump_two_wide.nonneg _)
  · classical rw [productBump_wide_narrow_apply z, ite_eq_right a]; exact splitProductTest_nonneg z' y

theorem integral_and_abs_lt_of_productBump_ne_zero (z : 0 < w) (h : splitProductTest n i wide (narrow w) x ≠ 0) : Integral x ∧ ∀ j ≥ i, |(x j).1| < w := by
  classical
  rw [productBump_wide_narrow_apply z, ite_ne_right_iff] at h
  exact ⟨h.1, fun j l => (isEvenBump_narrow z).lt (prod_ne_zero_iff.1 (right_ne_zero_of_mul h.2) j (by simpa))⟩

theorem Integral.sub_iff {y} (h : Integral y) : Integral (x - y) ↔ Integral x := 
  ⟨fun a i => by simpa using add_mem (a i) (h i), fun a i => sub_mem (a i) (h i)⟩

theorem test_function_apply_zero_eq (z : 0 < w) (l : w ≤ 1) : probe i w 0 = probe i 1 0 := by
  simp only [probe, diff, Test.sub_apply, translate_zero isEvenBump_two_wide (isEvenBump_narrow z) l, translate_zero isEvenBump_two_wide (isEvenBump_narrow one_pos) le_rfl]
  simp [productBump_wide_narrow_apply z, productBump_wide_narrow_apply one_pos, narrow_zero, z]

@[simp] theorem integral_testFunction : ∫ x, probe i w x = 0 := integral_sub_translate ..

theorem mirror_productBump_nonneg (z : 0 < w) (ξ) : 0 ≤ Test.mirror (splitProductTest n i wide (narrow w)) ξ :=
  (isEvenBump_two_wide.areEvenBumps_ite (isEvenBump_narrow z) _).definite (fun i => by split_ifs; exacts [definite_wide, definite_narrow z]) ξ

theorem Born.probe (B : Born c (i + 1) s) (z : 0 < w) : c.G (probe i w) = c.upto s (probe i w) :=
  G_eq_upto integral_testFunction (B.diff isEvenBump_two_wide (isEvenBump_narrow z) tile_wide)

theorem le_of_ne_zero {a b : ℝ} (p : 0 ≤ b) (h : a ≠ 0 → a ≤ b) : a ≤ b := (eq_or_ne a 0).elim (· ▸ p) h

theorem IsVec.high (v : IsVec i x) {j} (l : i ≤ j) : ((x - Pi.single i 1 : Fin n → 𝔸) j).1 = 0 := (v.sub_mem (isVec_single i) l).1

theorem Standard.testFunction_value_le (h : Standard c) (z : 0 < w) (l : w ≤ 1) : c.G (probe i w) ≤ c.G (probe i 1) := by
  obtain ⟨s, B, A⟩ := h.bar i
  rw [B.probe z, B.probe one_pos]
  refine upto_le (h.ball s) (test_function_apply_zero_eq z l) fun x m => sub_le_sub (le_of_eq ?_) (le_of_ne_zero (splitProductTest_nonneg z _) fun e => ?_)
  · have L {w} (z : 0 < w) (j : Fin n) := (isEvenBump_two_wide.areEvenBumps_ite (isEvenBump_narrow z) i j).choose_spec.nice.1
    have q := isEvenBump_narrow z
    rw [splitProductTest_apply isEvenBump_two_wide q, splitProductTest_apply isEvenBump_two_wide (isEvenBump_narrow one_pos)]
    exact A.prod_eq m (L z) (L one_pos) (fun j a => by simpa only [a.not_gt, ite_false] using IsEvenBump.interp {q with lt := (q.lt · |>.trans_le l)} (narrow_zero z))
      (fun j a => by simpa only [a.not_gt, ite_false] using interp_narrow) (by simp +contextual)
  have ⟨a, b⟩ := integral_and_abs_lt_of_productBump_ne_zero one_pos e
  exact splitProductTest_le one_pos z a fun j => (ite_eq_left_iff.2 fun l => ((A.isVec m ((isVec_single i).int.sub_iff.1 a) b).high (not_lt.1 l)).symm).symm

theorem Standard.le_testValue {κ : ℝ} (h : Standard c) (bar : Bar c ρ) (z : 0 < w) (l : w ≤ 2⁻¹) (low : IsLower q) (fix : ∀ a, ∀ b < i, q.1 a b = (1 : Matrix _ _ ℝ) a b)
    (near : ∀ j, Close (8 * n : ℝ)⁻¹ q j) (miss : κ = 0 ∨ κ = 1 ∧ ¬Close w q i) : c.G (probe i 1) + κ * ρ ≤ c.G ((up q)⁻¹ • probe i w) := by
  obtain ⟨a, b, ab, B, A, le⟩ := bar i
  have N := isEvenBump_narrow one_pos
  have T := translate_zero (i := i) isEvenBump_two_wide N le_rfl
  have keep {u : Fin n → ℝ} (e : ∀ j ≥ i, u j = 0) : q.1 *ᵥ u = u := by
    conv_rhs => rw [← Matrix.one_mulVec u]
    ext a; simp only [Matrix.mulVec, dotProduct]
    exact sum_congr rfl fun b _ => (lt_or_ge b i).elim (by simp only [fix a b ·]) (by simp [e b ·])
  have one : ρ ≤ c.upto b (Test.translate (Pi.single i 1) (splitProductTest n i wide (narrow 1))) := by
    have e := h.total_eq (B.mono (l := i) le_rfl) A (tiled_lift_ite tile_wide N le_rfl) fun j a => by simpa only [a.not_gt, ite_false] using interp_narrow
    have d := green_sub.symm.trans (B.diff isEvenBump_two_wide N tile_wide b)
    simp only [total, ← splitProductTest_apply isEvenBump_two_wide N, ← c.upto_sub ab] at e d
    unfold cubeUpto at le
    linarith [(integral_nonneg (splitProductTest_nonneg one_pos <| · - _)).trans_eq (c.upto_of_zero T a).symm]
  have two : c.upto b ((up q)⁻¹ • probe i w) ≤ c.G ((up q)⁻¹ • probe i w) := upto_le_G (integral_act_eq_zero _ integral_testFunction) fun d => by
    rw [← integral_map_mulVec, c.carries_smul (up q)]; exact translate_le (isEvenBump_two_wide.areEvenBumps_ite (isEvenBump_narrow z) _).even (mirror_productBump_nonneg z) _
  have zκ : 0 ≤ κ := by grind
  grw [← two, one, (B.mono ab le_rfl).probe one_pos, ← smul_eq_mul, ← map_smul, ← map_add]
  refine upto_le (h.ball b) (by rw [Test.add_apply, Test.smul_apply, T]; simp [test_function_apply_zero_eq z (by linarith)]) fun x m => ?_
  simp only [probe, diff, Test.add_apply, Test.sub_apply, Test.smul_apply, Test.act_apply, inv_inv, Test.translate_apply, smul_eq_mul]
  have int : Integral ((up q).1 *ᵥ x) ↔ Integral x := by rw [up_mulVec]; rfl
  have centre : splitProductTest n i wide (narrow 1) x ≤ splitProductTest n i wide (narrow w) ((up q).1 *ᵥ x) := le_of_ne_zero (splitProductTest_nonneg z _) fun e => by
    have ⟨a, b⟩ := A.integral_of_splitProductTest_ne_zero m isEvenBump_two_wide e
    refine splitProductTest_le one_pos z (int.2 a) fun j => ?_
    rw [up_mulVec, keep (b · · |>.1)]; exact (ite_eq_left_iff.2 fun l => .symm (b j (not_lt.1 l)).1).symm
  suffices splitProductTest n i wide (narrow w) ((up q).1 *ᵥ x - Pi.single i 1) ≤ (1 - κ) * splitProductTest n i wide (narrow 1) (x - Pi.single i 1) by linarith
  refine le_of_ne_zero (mul_nonneg (by grind) (splitProductTest_nonneg one_pos _)) fun e => ?_
  obtain ⟨I, small⟩ := integral_and_abs_lt_of_productBump_ne_zero z e
  rw [(isVec_single i).int.sub_iff, int] at I
  obtain ⟨u, eu⟩ : ∃ u : Fin n → ℝ, u = fun j => ((x - Pi.single i 1 : Fin n → 𝔸) j).1 := ⟨_, rfl⟩
  have formula (j) : (((up q).1 *ᵥ x - Pi.single i 1 : Fin n → 𝔸) j).1 = (q.1 *ᵥ u) j + (q.1 - 1) j i := by
    simp [up_mulVec, eu, Matrix.mulVec, dotProduct, mul_sub, Pi.single_apply, apply_ite Prod.fst, Matrix.one_apply]
  simp only [formula] at small
  have v := A.isVec m I <| by
    obtain ⟨k, mk, top⟩ := exists_max_image (Ici i) (|u ·|) nonempty_Ici
    have : |((q.1 - 1) *ᵥ u) k| ≤ ∑ _j : Fin n, (8 * n : ℝ)⁻¹ * |u k| := (abs_sum_le_sum_abs (fun j => (q.1 - 1) k j * u j) univ).trans <| sum_le_sum fun j _ => by
      obtain l | l := lt_or_ge j i
      · simp only [Matrix.sub_apply, fix k j l, sub_self, zero_mul, abs_zero]; positivity
      · rw [abs_mul]; exact mul_le_mul (near j k).le (top j (mem_Ici.2 l)) (abs_nonneg _) (by positivity)
    have n1 : (1 : ℝ) ≤ n := mod_cast i.pos
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, show n * ((8 * n : ℝ)⁻¹ * |u k|) = |u k| / 8 by field_simp, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply] at this
    have s := small k (mem_Ici.1 mk)
    have t := (near i k).trans_le (inv_anti₀ (by simp) (by linarith) : _ ≤ (8 : ℝ)⁻¹)
    refine fun j a => congrFun eu j ▸ (top j (mem_Ici.2 a)).trans_lt ?_
    rw [abs_le] at this; rw [abs_lt] at s t
    cases abs_cases (u k) <;> linarith
  have zu (j) (l : i ≤ j) : u j = 0 := eu ▸ v.high l
  rw [keep zu] at formula small
  have col {j} (l : j < i) : (q.1 - 1) j i = 0 := by simp [low l, l.ne]
  obtain rfl := miss.resolve_right fun a => a.2 fun j => (lt_or_ge j i).elim (by simpa only [col ·, abs_zero]) fun l => by simpa only [zu j l, zero_add] using small j l
  rw [sub_zero, one_mul]
  refine splitProductTest_le z one_pos ((isVec_single i).int.sub_iff.2 I) fun j => (congrFun eu j).symm.trans ?_
  split_ifs with l
  exacts [by rw [formula, col l, add_zero], zu j (not_lt.1 l)]

theorem G_moved (c : Chain n) (g : GL (Fin n) 𝔸) {φ : Test (Fin n) ℝ} (i : ∫ x, φ x = 0) : (g⁻¹ • c).G φ = c.G (g • φ) - φ 0 * c.G (g • origin n) := by
  rw [smul_G, i, inv_inv, zero_mul, sub_zero]

variable (n) in
theorem exists_penalty (k) (zε : 0 < ε) : ∃ V ∈ 𝓝 (1 : GL (Fin n) ℝ), ∀ W ∈ 𝓝 (1 : GL (Fin n) ℝ), ∃ Ψ,
    (∀ᶠ g in 𝓝 1, ∀ {c : Chain n} {U}, Tri c g → Bounds c 2 k U → c.G Ψ ≤ ε * U) ∧
    ∀ g ∈ V, ∀ {c U}, IsLower g → Tri c g → Bounds c 2 k U → Bar ((up g)⁻¹ • c) (ε * U) → -(ε * U) ≤ c.G Ψ ∧ (g ∉ W → U / ε - ε * U ≤ c.G Ψ) := by
  obtain ⟨C, zC, crude⟩ : ∃ C ≥ 0, ∀ {i : Fin n} {w c U}, 0 < w → w ≤ 1 → Bounds c 2 k U → c.G (probe i 1) - c.G (probe i w) ≤ C * U := by
    obtain ⟨D, zD, top⟩ : ∃ D ≥ 1, ∀ x, wide x ≤ D := ⟨max 1 (wide 0), le_max_left .., fun x =>
      le_max_of_le_right (mul_le_mul_of_nonneg_left (isEvenBump_chi.square_le x) (inv_pos.2 isEvenBump_chi.integral_pos).le)⟩
    obtain ⟨β, b⟩ := exists_bump (isCompact_univ_pi fun _ : Fin n => (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).prod isCompact_Zhat) isOpen_univ (Set.subset_univ _)
    have env {i : Fin n} {w} (z : 0 < w) (l : w ≤ 1) {u} (m : Integral u) (x) : splitProductTest n i wide (narrow w) (x - u) ≤ (D ^ n • Test.translate u β).seminorm k * Test.envelope 2 k x :=
      le_of_ne_zero (mul_nonneg (Test.seminorm_nonneg ..) (Test.envelope_nonneg ..)) fun e => by
        have ⟨I, _⟩ := integral_and_abs_lt_of_productBump_ne_zero z e
        rw [Test.envelope, Set.indicator_of_mem (one_le_lattice two_ne_zero (integral_iff.1 (m.sub_iff.1 I))), Pi.one_apply, one_mul, le_mul_inv_iff₀' (by positivity)]
        simp only [splitProductTest_apply isEvenBump_two_wide (isEvenBump_narrow z), lift_of_int (I _), ite_apply] at e ⊢
        refine le_trans (mul_le_mul_of_nonneg_left (le_trans ?_ (Real.le_norm_self _)) (by positivity)) (Test.le_seminorm _ k x)
        rw [Test.smul_apply, Test.translate_apply, b.eq_one fun j _ => ⟨abs_le.1 ?_, I j⟩]
        · exact (prod_le_prod₀ (g := fun _ => D) (fun _ _ => ite_nonneg (isEvenBump_two_wide.nonneg _) ((isEvenBump_narrow z).nonneg _))
            fun j _ => by split_ifs; exacts [top _, (narrow_le z _).trans zD]).trans (by simp)
        have := prod_ne_zero_iff.1 e j (mem_univ j)
        split_ifs at this
        exacts [(isEvenBump_two_wide.lt this).le, by linarith [(isEvenBump_narrow z).lt this]]
    obtain ⟨C, zC, le⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun i : Fin n => (eventually_ge_atTop ((Test.mirror (probe i 1)).gauge k)).and
      (eventually_ge_atTop ((D ^ n • Test.translate 0 β).seminorm k + (D ^ n • Test.translate (Pi.single i 1) β).seminorm k)))).exists
    refine ⟨C, zC, fun {i w c U} z l B => map_sub c.G .. ▸ B.le ⟨probe i 1 - probe i w, by simp [test_function_apply_zero_eq z l], by rw [← Test.mass_apply, map_sub]; simp⟩
      (Test.level_sub_dvd (level_diff i) (level_diff i)) C zC (fun x => ?_) fun x => ?_⟩
    · have := env (i := i) one_pos le_rfl integral_zero' x
      simp only [probe, diff, Test.sub_apply, Test.translate_apply, sub_zero] at this ⊢
      linarith [env (i := i) z l (isVec_single i).int x, splitProductTest_nonneg (i := i) z x, splitProductTest_nonneg (i := i) one_pos (x - Pi.single i 1),
        mul_le_mul_of_nonneg_right (le i).2 (Test.envelope_nonneg 2 k x)]
    refine le_trans ?_ (le_of_abs_le (le_envelope two_ne_zero ((Test.level_mirror_dvd _).trans (level_diff i)) (le i).1 x))
    rw [map_sub, Test.sub_apply]
    refine sub_le_self _ ?_
    rw [probe, diff, map_sub, Test.sub_apply, Bars.mirror_translate_even (θ := splitProductTest ..) (isEvenBump_two_wide.areEvenBumps_ite (isEvenBump_narrow z) _).even, sub_nonneg]
    exact mul_le_of_le_one_left (mirror_productBump_nonneg z x) ((Complex.re_le_norm _).trans (by simp))
  obtain ⟨K, K1, big⟩ := ((eventually_ge_atTop (1 : ℝ)).and ((tendsto_id.atTop_mul_const zε).eventually_ge_atTop (ε⁻¹ + n * C))).exists
  obtain ⟨η, zη, small⟩ := exists_pos_mul_lt zε (2 * ∑ i : Fin n, K ^ (n - i))
  have cont (w) := eventually_all.2 fun i : Fin n => eventually_up (φ := probe i w) (level_diff i) integral_testFunction k zη
  refine ⟨_, (cont 1).and (eventually_all.2 fun i : Fin n => eventually_close (w := (8 * n : ℝ)⁻¹) (by have := i.pos; positivity)), fun W m => ?_⟩
  obtain ⟨w₀, z₀, sub⟩ := exists_close m
  choose f zf hf using fun w => exists_close (cont w)
  obtain ⟨v, v0, vs⟩ : ∃ v : ℕ → ℝ, v 0 = min w₀ 2⁻¹ ∧ ∀ j, v (j + 1) = min (v j) (f (v j)) := ⟨Nat.rec _ fun _ w => min w (f w), rfl, fun _ => rfl⟩
  have anti : Antitone v := antitone_nat_of_succ_le (by simp [vs])
  have zv (j) : 0 < v j := by induction j <;> simp [*, zf]
  have lv (j) := le_min_iff.1 (v0 ▸ anti (Nat.zero_le j))
  have l1 (j) : v j ≤ 1 := by linarith [lv j]
  refine ⟨∑ i : Fin n, K ^ (n - i) • (probe i (v (n - i)) - probe i 1), ?_, fun g m c U low t B bar => ?_⟩ <;> simp only [map_sum, map_smul, map_sub, smul_eq_mul]
  · filter_upwards [cont 1, eventually_all.2 fun i : Fin n => cont (v (n - i))] with g a b c U t B
    grw [← mul_le_mul_of_nonneg_right small.le B.1, mul_comm 2, mul_assoc, mul_assoc, sum_mul]
    gcongr with i
    have := t.testFunction_value_le (i := i) (zv (n - i)) (l1 _)
    rw [G_moved _ _ integral_testFunction, G_moved _ _ integral_testFunction, test_function_apply_zero_eq (zv _) (l1 _)] at this
    linarith [abs_le.1 (a i B), abs_le.1 (b i i B)]
  have zU := B.1
  let X (i : Fin n) := c.G (probe i (v (n - i))) - c.G (probe i 1) + 2 * η * U
  have key {i : Fin n} {κ} (good : ∀ j < i, Close (v (n - j)) g j) (miss : κ = 0 ∨ κ = 1 ∧ ¬Close (v (n - i)) g i) : κ * (ε * U) ≤ X i := by
    have e : (Matrix.of fun a b => (if b < i then g.1 else 1) a b) * (Matrix.of fun a b => (if b < i then 1 else g.1) a b) = g.1 := by
      ext a b
      by_cases l : b < i
      · simp [Matrix.mul_apply, l, Matrix.one_apply]
      · rw [← congrFun₂ (one_mul g.1) a b, Matrix.mul_apply, Matrix.mul_apply]
        refine sum_congr rfl fun j _ => ?_
        by_cases m : j < i <;> simp [l, m]; exact .inr (low (by omega))
    have unit := g.isUnit
    rw [← e, Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, IsUnit.mul_iff] at unit
    obtain ⟨⟨p, ep⟩, q, eq⟩ := unit.imp (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_iff_isUnit_det _).2
    have pq : p * q = g := Units.ext (by rwa [← ep, ← eq] at e)
    have a := hf (v (n - i)) p (fun j a => by
      by_cases l : j < i
      · simpa [ep, l] using (good j l).mono ((anti (by omega : n - i + 1 ≤ n - j)).trans (vs _ ▸ min_le_right ..)) a
      · simpa [ep, l] using zf _) i B
    have := t.le_testValue (q := q) (i := i) (κ := κ) bar (zv (n - i)) (lv _).2 (fun a b l => by by_cases m : b < i <;> simp [eq, m, l.ne, low l]) (by simp +contextual [eq])
      (fun j a => by by_cases l : j < i; exacts [by simpa [eq, l] using i.pos, by simpa [eq, l] using m.2 i j a]) (by simpa [Close, eq] using miss)
    rw [G_moved _ _ integral_testFunction, G_moved _ _ (integral_act_eq_zero _ integral_testFunction), Test.act_apply, Matrix.mulVec_zero, test_function_apply_zero_eq (zv _) (l1 _), smul_smul,
      show up g * (up q)⁻¹ = up p by simp [← pq]] at this
    simp only [X]; linarith [abs_le.1 a, abs_le.1 (m.1 i B)]
  suffices 0 ≤ ∑ i : Fin n, K ^ (n - i) * X i ∧ (g ∉ W → U / ε ≤ ∑ i : Fin n, K ^ (n - i) * X i) by
    simp only [X, mul_add, sum_add_distrib, ← sum_mul] at this
    have s := mul_le_mul_of_nonneg_right small.le zU
    exact ⟨by linarith [this.1], fun a => by linarith [this.2 a]⟩
  by_cases all : ∀ i : Fin n, Close (v (n - i)) g i
  · exact ⟨sum_nonneg fun i _ => mul_nonneg (by positivity) (by simpa using key (fun j _ => all j) (.inl rfl)), (· (sub g fun i => (all i).mono (lv _).1) |>.elim)⟩
  obtain ⟨b, bad, first⟩ := wellFounded_lt.has_min {i : Fin n | ¬Close (v (n - i)) g i} (not_forall.1 all)
  have good (j) (l : j < b) := not_not.1 (first j · l)
  suffices U / ε ≤ _ from ⟨le_trans (by positivity) this, fun _ => this⟩
  calc _ ≤ K ^ (n - b - 1) * ((K * ε - n * C) * U) := by
        grw [← le_sub_iff_add_le.2 (show _ ≤ K * ε from big), ← one_le_pow₀ K1]; simp [div_eq_inv_mul]
    _ = ∑ i, K ^ (n - b - 1) * ((if i = b then K * (ε * U) else 0) - C * U) := by simp [← mul_sum, sub_mul, mul_assoc]
    _ ≤ _ := sum_le_sum fun i _ => by
      have p : 0 ≤ K ^ (n - b - 1) * (C * U) := by positivity
      obtain l | rfl | l := lt_trichotomy i b
      · have := mul_le_mul_of_nonneg_left (key (fun j a => good j (a.trans l)) (.inl rfl)) (by positivity : 0 ≤ K ^ (n - i))
        simp only [l.ne, ite_false]; linarith
      · grw [← key good (.inr ⟨rfl, bad⟩), ← pow_sub_one_mul (by omega : n - i ≠ 0)]; simp only [ite_true]; linarith
      · have : -(C * U) ≤ X i := by simp only [X]; linarith [crude (i := i) (zv (n - i)) (l1 _) B, mul_nonneg zη.le zU]
        grw [← this]
        simpa [l.ne'] using mul_le_mul_of_nonneg_right (pow_le_pow_right₀ K1 (by omega : n - i ≤ n - b - 1)) (mul_nonneg zC zU)

end FormsAsCovers.Boundary.Lower
