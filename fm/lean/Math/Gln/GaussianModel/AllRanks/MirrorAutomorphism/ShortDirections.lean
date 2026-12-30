import Gln.GaussianModel.AllRanks.MirrorAutomorphism.CountPreservation
import Gln.GaussianModel.AllRanks.Growth.ShortDirectionModel
import Gln.GaussianModel.AllRanks.Heights.ShortVectors.ShortLinearDirections
import Gln.GaussianModel.AllRanks.DegreeOnePrimes.Mertens

namespace Grand.Mirror
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms.Planes Filter Topology Finset Function Far 𝔸 Matrix NumberField Lifting
open GaussianFoundations.Integers (constants primesIn mem_primesIn)
open GaussianFoundations.Motives (Qbar)
open Growth (cube mem_cube Shaped Boxed)

variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) {n : ℕ} [HasField n] [NeZero n] (t : FarTest L n) {ε X Z : ℝ}

theorem shaped (one : 1 ≤ X) : Shaped X (shrink n X) := Growth.shaped_shrink one (by linarith) le_rfl (by linarith [one_le_pow₀ (n := n) one])

open Classical in
theorem exists_boxed : ∃ N K, N ≠ 0 ∧ 1 ≤ K ∧ ∀ s, Boxed N K (t.kind (t.frame s)) (t.label s).1 := by
  simpa only [forall_mem_image, mem_univ, forall_const] using Growth.exists_boxed (univ.image fun s => (t.kind (t.frame s), t.label s))

theorem exists_short (pos : 0 < ε) (z : 1 ≤ Z) : ∃ A ≥ (0 : ℝ), ∀ᶠ X in atTop, ∃ α, intDir α ∈ linearAt (shrink n X) ∧
    FarPoint.count W ⟨shrink n X, intDir α⟩ t ≤ genericCount W t + ε ∧ (∀ x ∈ cube n (Z * X), α ⬝ᵥ (x ·) = 0 → x = 0) ∧ ∀ i, house (α i : Fld n) ≤ A * X ^ (frank n - 1) := by
  obtain ⟨N, K, -, k, box⟩ := exists_boxed t
  obtain ⟨η, η0, fine⟩ := exists_pos_mul_lt pos (frank n + 2)
  obtain ⟨C, c, short⟩ := Pencil.exists_short_linear n
  obtain ⟨D, d, d₁, d₂⟩ := ((eventually_ge_atTop (1 : ℝ)).and ((eventually_ge_atTop ((3 * Z) ^ n)).and (eventually_ge_atTop (8 * K ^ 4 * t.weight ^ 2 / η ^ 2)))).exists
  refine ⟨C * D ^ (frank n - 1), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, ((tendsto_leastCount W t).comp
    (tendsto_stableRecedingFilter.2 ⟨tendsto_shrink, .of_forall isStable_shrink⟩)).eventually_le_const (lt_add_of_pos_right _ η0)] with X one least
  have r := density_shrink (n := n) (one_pos.trans_le one)
  have sc s := (levels W).scale_width (mul_pos (t.kind (t.frame s)).2 (density_pos (shrink n X)))
  have steady : Pencil.Steady (D * X ^ n) η fun a => FarPoint.count W ⟨shrink n X, a⟩ t := by
    refine ⟨fun a ne => SameCounts.of_alike _ (fun w => FarPoint.alike_smul ⟨_, a⟩ _ (l := id) ne (by simp) (by simp) (by simp)) t, fun a b S bad => ?_⟩
    have site c x : FarPoint.site ⟨shrink n X, a⟩ x + c * FarPoint.site ⟨shrink n X, b⟩ x = FarPoint.site ⟨shrink n X, a + c • b⟩ x := by
      simp [FarPoint.site, mul_add, sum_add_distrib, mul_sum, mul_left_comm]
    have := Pencil.card_countAt_le (fun s => (levels W).frame (t.kind (t.frame s) * density (shrink n X)))
      (fun s => (mul_pos (t.kind _).2 (density_pos _)).trans_eq (sc s).symm) t.frame ((constants L).incl t.coeff) (fun s => (t.label s).2 / t.kind (t.frame s))
      (fun s => vectors (shrink n X) (t.label s).1) (fun _ => FarPoint.site ⟨shrink n X, a⟩) (fun _ => FarPoint.site ⟨shrink n X, b⟩) (orders t (shrink n X))
      (D := K * X ^ n * K) (h := 2 * K * K) η0 (fun s => by
        have w := mul_pos (t.kind (t.frame s)).2 (density_pos (shrink n X))
        grw [sc, mul_sum, ← (box s).card_le (shaped one), ← nsmul_eq_mul]
        exact sum_le_card_nsmul _ _ _ fun x _ => (le_div_iff₀' w).1 (max_le (div_le_div_of_nonneg_right ((le_abs_self _).trans ((box s).abs_le _)) w.le) (by positivity)))
      (fun s => by
        have w := (t.kind (t.frame s)).2
        rw [sc, r]; grw [(box s).card_le (shaped one)]
        exact le_trans (le_of_eq (by field_simp)) (mul_le_mul_of_nonneg_left (box s).width (by positivity)))
      (s := S) fun c m => ⟨0, by simp only [Pencil.countAt, site, zero_smul, add_zero]; exact (bad c m).le⟩
    rw [weightOf_map, ← le_div_iff₀ (by positivity)] at this
    grw [this, ← d₂]; exact le_of_eq (by rw [RankTest.weight]; ring)
  obtain ⟨a, mem, inj, le⟩ := exists_int_direction W (fun _ : Unit => t) (shrink n X)
    (((insert 0 (cube n (Z * X))).finite_toSet.image fun x => address (shrink n X) (x ·)).isCompact) η0
  obtain ⟨α, lin, count, ne, size⟩ := short (f := fun a => FarPoint.count W ⟨shrink n X, a⟩ t) (ε := η) (one_le_mul_of_one_le_of_one_le d (one_le_pow₀ one))
    ⟨fun a ne => by simpa only [map_smul] using steady.1 (linDir n a) ne, fun a b S bad => steady.2 (linDir n a) (linDir n b) (by simpa only [map_add, map_smul] using bad)⟩
    (intDir a) (by simpa using mem) ((cube n (Z * X)).erase 0)
    (by grw [card_erase_le, (Growth.card_cube (one_le_mul_of_one_le_of_one_le z one)).2, ← d₁, ← mul_assoc, mul_pow]) fun x m e => (mem_erase.1 m).1 (by
      simpa [funext_iff] using @inj (x ·) ⟨x, mem_insert_of_mem (mem_erase.1 m).2, rfl⟩ _ ⟨0, mem_insert_self .., rfl⟩
        (by simpa [FarPoint.site, dotProduct, mul_comm] using e))
  refine ⟨α, by simpa using lin, by rw [Function.comp_apply] at least; linarith [le ()], fun x m e => by_contra fun o => ne x (mem_erase.2 ⟨o, m⟩) e,
    fun i => le_of_pow_le_pow_left₀ (NeZero.ne n) (by positivity) ((size i).trans ?_)⟩
  rw [mul_pow D, ← mul_assoc, mul_pow _ _ n, pow_right_comm]
  gcongr ?_ * _
  exact le_self_pow₀ (one_le_mul_of_one_le_of_one_le c (one_le_pow₀ d)) (NeZero.ne n)

omit [NeZero n] in
theorem exists_crossing_of (p) {g : GL (Fin n) 𝔸} (i : finiteGL g ∈ integralGL _) {α : Fin n → ℤ} (ne : α ≠ 0) : ∃ (c : Crossing n p) (k : ℤ), c.g = g ∧ α = k • c.α := by
  obtain ⟨β, e, one⟩ := extract_gcd α ((Function.ne_iff.1 ne).elim fun i _ => ⟨i, mem_univ i⟩)
  obtain ⟨π, d⟩ := gcd_eq_sum_mul univ β
  exact ⟨.swap ⟨_, g, π, β, (dotProduct_comm ..).trans (d.symm.trans one), i, rfl⟩, _, rfl, funext fun i => e i (mem_univ i)⟩

theorem exists_first (pos : 0 < ε) (B : ℝ) : ∃ D, ∃ᶠ p in largeSplit n, ∃ g α, FarPoint.count W ⟨g, intDir α⟩ t ≤ genericCount W t + ε ∧ Keeps W t g (intDir α) p 1 (2 * ε) ∧
    FarPoint.IsLinear ⟨g, intDir α⟩ ∧ ∀ 𝕜 : Residue W p, ∃ (c : Crossing n p) (k : ℤ), c.g = g ∧ resDir 𝕜 (intDir α) = k • c.α ∧
      c.Apart B ∧ c.swap.Apart B ∧ density c.h ≤ D ∧ (k : ZMod p) ≠ 0 := by
  classical
  obtain ⟨N, K, z, k, box⟩ := exists_boxed t
  obtain ⟨Z, z₁, z₂⟩ := ((eventually_ge_atTop (2 * K)).and (eventually_ge_atTop B)).exists
  have z₀ : 1 ≤ Z := by linarith
  obtain ⟨A, a0, short⟩ := exists_short W t pos z₀
  obtain ⟨δ, d0, thin⟩ := exists_pos_mul_lt pos (∑ s, 2 * K / (t.kind (t.frame s)).1)
  obtain ⟨κ, k0, many⟩ := FPrime.exists_le_sum_splits (Fld n)
  obtain ⟨D, D0, two, large, deep⟩ := ((eventually_gt_atTop (0 : ℝ)).and ((eventually_gt_atTop (Growth.smallConst n)).and ((eventually_gt_atTop ((n * A * Z) ^ fdeg n)).and
    ((tendsto_id.const_mul_atTop (mul_pos k0 (mul_pos pos d0))).eventually_gt_atTop
      (Fintype.card t.Slots * (Growth.smallConst n * K ^ 2 * (K ^ 2 + Real.log (2 + (n * A * K) ^ fdeg n)))))))).exists
  refine ⟨D * Real.exp 1, frequently_inf_principal.2 (frequently_iff_forall_eventually_exists_and.2 fun often => ?_)⟩
  have far := Real.tendsto_log_atTop.comp ((tendsto_pow_atTop (NeZero.ne n)).const_mul_atTop D0)
  obtain ⟨X, one, big, ⟨α, lin, count, inj, size⟩, many, good⟩ := ((eventually_ge_atTop 1).and ((eventually_gt_atTop B).and (short.and (far.eventually
    ((many 1 one_pos).and (Integers.eventually_primesIn (often.and
      ((tendsto_prime.eventually_ge_atTop B).and ((eventually_unit (Nat.cast_ne_zero.2 z)).and
        (eventually_isLow_of_compact (isCompact_iUnion fun s => (t.label s).1.hasCompactSupport))))) 1)))))).exists
  have x0 := one_pos.trans_le one
  have r := density_shrink (n := n) x0
  let S := {q ∈ primesIn 1 (Real.log (D * X ^ n)) | SplitsIn (Fld n) (q : Nat.Primes)}
  have range p (m : p ∈ S) : D * X ^ n ≤ p ∧ p < D * X ^ n * Real.exp 1 := by
    have ⟨_, m⟩ := And.intro p.2.pos (mem_filter.1 m).1
    rwa [mem_primesIn, Set.mem_Ico, Real.log_le_log_iff, Real.log_lt_iff_lt_exp, Real.exp_add, Real.exp_log] at m <;> positivity
  replace good p (m : p ∈ S) := good p (mem_filter.1 m).1
  choose u bij small unit using Growth.exists_small_model W (s := univ.image fun s => (t.kind (t.frame s), t.label s)) (forall_mem_image.2 fun s _ => box s) z
    (shaped one) a0 size (fun x m => inj x (mem_cube.2 fun i => (mem_cube.1 m i).trans (by nlinarith))) (Real.log 1)
  have small s := hasSize_zero.1 (small _ _ (mem_image_of_mem _ (mem_univ s)))
  obtain ⟨p, mem, keeps⟩ := exists_keeps (W := W) (t := t) (g := shrink n X) (α := N • α) (ε := ε) (S := S) one_pos d0 bij
    (fun p m s x h => (good p m).2.2.2 _ _ (shaped one).integral (Set.mem_iUnion_of_mem s (subset_tsupport _ (mem_vectors.1 h)))) (fun _ m => (mem_filter.1 m).2)
    (fun p m w θ o => unit w p θ o ((range p m).1.trans_lt' (by gcongr))) (fun s => (small s).1)
    (le_trans (by
      rw [sum_mul, r]
      refine sum_le_sum fun s _ => ?_
      have w := (t.kind (t.frame s)).2
      grw [(box s).card_le (shaped one)]; exact le_of_eq (by field_simp)) thin.le)
    ((sum_le_sum fun s _ => (small s).2).trans_lt (by
      have : D * X ^ n * (κ * 1) ≤ ∑ p ∈ S, Real.log p := (mul_le_mul_of_nonneg_left many (by positivity)).trans (by
        rw [mul_sum]; exact sum_le_sum fun p m => by have := p.2.pos; grw [(range p m).1]; exact le_of_eq (by field_simp))
      grw [← this]; simp only [Real.log_one, Real.exp_zero, sum_const, card_univ, nsmul_eq_mul]
      exact lt_of_eq_of_lt (by ring) ((mul_lt_mul_of_pos_right deep (pow_pos x0 n)).trans_eq (by rw [id]; ring))))
  have scale : intDir (N • α) = (N : Qbar) • intDir α := by ext; simp [intDir]
  have split := (mem_filter.1 mem).2
  refine ⟨p, ⟨split, _, _, ?_, keeps, ⟨isStable_shrink X, scale ▸ Submodule.smul_mem _ _ lin⟩, fun 𝕜 => ?_⟩, (good p mem).1⟩
  · rw [scale]
    exact (SameCounts.of_alike _ (fun w => FarPoint.alike_smul ⟨_, _⟩ _ (l := id) (Nat.cast_ne_zero.2 z) (by simp) (by simp) (by simp)) t).trans_le count
  obtain ⟨ρ, has⟩ := split.exists_res (𝕜.num.comp (embeddingInAlgebraicClosure₂ n))
  have val i : (resDir 𝕜 (intDir (N • α)) i : ZMod p) = ρ (N • α i) :=
    has_unique (has_resDir 𝕜 split _ i) (by rw [Residue.Has, map_sub, map_natCast]; exact (has _).2)
  generalize resDir 𝕜 (intDir (N • α)) = β at val
  have apart x (m : x ∈ cube n (Z * X)) (d : (p : ℤ) ∣ β ⬝ᵥ x) : x = 0 :=
    inj x m (Growth.site_eq_zero (ρ := ρ) size m ((range p mem).1.trans_lt' (by gcongr)) ((mul_eq_zero_iff_left (good p mem).2.2.1).1 (by
      rw [← (ZMod.intCast_zmod_eq_zero_iff_dvd ..).2 d]; simp [dotProduct, val, mul_sum, mul_assoc])))
  have ne : ¬(p : ℤ) ∣ β ⬝ᵥ 1 := fun d => one_ne_zero (apart 1 (mem_cube.2 fun _ => by simpa using one_le_mul_of_one_le_of_one_le z₀ one) d)
  obtain ⟨c, k, e, rfl⟩ := exists_crossing_of p (shaped (n := n) one).integral (α := β) fun e => ne (by simp [e])
  refine ⟨c, k, e, rfl, c.apart_iff.2 ⟨(good p mem).2.1, fun x b d => apart x (mem_cube.2 fun i => ?_) (by rw [smul_dotProduct]; exact d.mul_left k)⟩,
    ⟨(good p mem).2.1, fun x b => funext fun i => ?_⟩, ?_, fun d => ne (by rw [smul_dotProduct]; exact ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 d).mul_right _)⟩
  · simpa [e, address_shrink x0.ne', abs_of_pos x0, div_le_iff₀ x0] using ((PiLp.norm_apply_le _ i).trans b).trans z₂
  · have := ((PiLp.norm_apply_le _ i).trans b).trans_lt big
    rw [c.swap_h, e, address_apply, show (dualGL (shrink n X)).1 = diagonal fun _ => (X, 1) from (congrArg transpose
      (by simp only [shrink, x0.ne', dite_false, ← map_inv]; rfl)).trans (diagonal_transpose _)] at this
    exact Int.abs_lt_one_iff.1 ((Int.cast_lt (R := ℝ)).1 (by simpa [mulVec_diagonal, abs_of_pos x0, x0] using this))
  have := c.density_mul.trans_lt (range p mem).2
  rw [e, r] at this; nlinarith [pow_pos x0 n]

end Grand.Mirror
