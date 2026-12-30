import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EllipticFunctions.GroupLaw
import Gln.ForMathlib.Compatibility.MemLp
noncomputable section
open Filter Topology PowerSeries
namespace ArtinSoluble.L.Op.EllipticFunctions
open C.Rec Loc
variable {p : ℕ} [hp : Fact p.Prime] (𝔈 : Curve p) (s : Bool) {f g : ℂ_[p]⟦X⟧} {C : ℝ}

namespace Cv
open Finset

def torHom : Q2 p →+ (Std.PadicComplexEvaluation p s).Pt := .mk' (fun a => proj 𝔈 s (a • 𝔈.ξ s)) fun a b => by rw [add_smul, map_add]

theorem tor_sub (a b) : ‖tor 𝔈 s a - tor 𝔈 s b‖ = ‖tor 𝔈 s (a - b)‖ :=
  (P.Honda.IntegralType.Pt.norm_sub (torHom 𝔈 s a) (torHom 𝔈 s b)).trans (by rw [← map_sub]; rfl)

theorem tor_eq_iff {a b} : tor 𝔈 s a = tor 𝔈 s b ↔ ‖a - b‖ ≤ 1 := by
  simp only [tor, lev_eq_iff, ← add_smul, (𝔈.zeros s).inj.eq_iff]; simp only [← sub_eq_iff_eq_add', exists_eq_right']

theorem levels (a : Q2 p) : ‖a‖ ≤ 1 ∨ ∃ n : ℕ, ‖a‖ = p ^ (n + 1) := (le_or_gt ‖a‖ 1).imp_right fun h => by
  obtain ⟨n, e⟩ := Q2.exists_norm (norm_pos_iff.1 (one_pos.trans h))
  obtain ⟨n, rfl⟩ := Int.eq_succ_of_zero_lt ((one_lt_zpow_iff_right₀ (Std.p1 (p := p))).1 (e ▸ h))
  exact ⟨n, e.trans (zpow_natCast _ (n + 1))⟩

variable (p) in
def radius (n : ℕ) : ℝ := (p : ℝ)⁻¹ ^ (((p ^ 2 - 1) * (p ^ 2) ^ n : ℕ) : ℝ)⁻¹

theorem count_gt (n : ℕ) : 1 < (p ^ 2 - 1) * (p ^ 2) ^ n :=
  lt_mul_of_lt_of_one_le (by have := (mixed p).four_le; omega) NeZero.one_le

theorem radius_gt (n) : (p : ℝ)⁻¹ < radius p n :=
  Real.self_lt_rpow_of_lt_one (inv_pos.2 (one_pos.trans Std.p1)) (inv_lt_one_of_one_lt₀ Std.p1)
    (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 (count_gt n)))

theorem radius_pos (n) : 0 < radius p n := (radius_gt n).trans_le' (by positivity)

theorem radius_count (n) : radius p n ^ ((p ^ 2 - 1) * (p ^ 2) ^ n) = (p : ℝ)⁻¹ :=
  Real.rpow_inv_natCast_pow (by positivity) (Nat.ne_zero_of_lt (count_gt n))

theorem radius_lt (n) : radius p n < 1 :=
  not_le.1 fun h => (inv_lt_one_of_one_lt₀ Std.p1).not_ge ((one_le_pow₀ h).trans_eq (radius_count n))

theorem radius_pow (n k) : radius p (n + k) ^ (p ^ 2) ^ k = radius p n := by
  rw [← pow_left_inj₀ (pow_pos (radius_pos _) _).le (radius_pos _).le (Nat.ne_zero_of_lt (count_gt (p := p) n)),
    radius_count, ← radius_count (n + k), ← pow_mul]
  exact congrArg _ (by ring)

theorem norm_tor {a : Q2 p} {n : ℕ} (h : ‖a‖ = p ^ (n + 1)) : ‖tor 𝔈 s a‖ = radius p n := by
  suffices e : ‖𝔈.D.T (a • 𝔈.ξ s) () (ppow p (rot s))‖ = radius p n from
    (EllipticFunctions.Ser.norm_eq ((lev_spec 𝔈 s _).1.trans_lt (e ▸ radius_gt n))).trans e
  have e : 𝔈.D.rad (a • 𝔈.ξ s) ^ (p ^ 2) ^ (n + 1) = 𝔈.D.rad (𝔈.ξ s) := by
    rw [𝔈.rad_smul_rpow (norm_ne_zero_iff.1 (h.trans_ne (NeZero.ne _))), h, inv_pow, pow_right_comm (p : ℝ), ← Nat.cast_pow, ← Nat.cast_pow]
    exact Real.rpow_inv_natCast_pow (norm_nonneg _) (NeZero.ne _)
  have k := congrArg (· ^ p ^ rot s) (𝔈.rad_ξ s)
  rw [← e, ← radius_count n] at k
  rw [← pow_left_inj₀ (norm_nonneg _) (radius_pos _).le (Nat.ne_zero_of_lt (count_gt (p := p) (n + 1))), Tower₄.T_eq, Tower₄.norm_sharp,
    P.Phase.frobeniusIterate_natCast, norm_pow, ← Std.rad_unit]
  simp only [← pow_mul] at k ⊢
  refine (congrArg _ (by ring)).trans (k.trans (congrArg _ ?_))
  cases s <;> simp only [rot] <;> ring

theorem norm_tor_of_le {a : Q2 p} {n : ℕ} (h : ‖a‖ ≤ p ^ (n + 1)) :
    ‖a‖ ≤ 1 ∨ ∃ m k, n = m + k ∧ ‖a‖ = p ^ (m + 1) ∧ ‖tor 𝔈 s a‖ = radius p n ^ (p ^ 2) ^ k := (levels a).imp_right fun ⟨m, e⟩ => by
  rw [e, pow_le_pow_iff_right₀ Std.p1, add_le_add_iff_right] at h
  obtain ⟨k, rfl⟩ := exists_add_of_le h
  exact ⟨m, k, rfl, e, by rw [radius_pow, norm_tor 𝔈 s e]⟩

variable (p) in
theorem exists_spread (n : ℕ) : ∃ b : ℕ → Q2 p, (∀ i, ‖b i‖ ≤ p ^ n) ∧ ∀ m k, n = m + k → ∀ i j, ‖b i - b j‖ ≤ p ^ m → i ≡ j [MOD (p ^ 2) ^ k] := by
  induction n with
  | zero => exact ⟨0, by simp, fun m k e i j _ => by simp [show k = 0 by omega, Nat.modEq_one]⟩
  | succ n ih =>
    obtain ⟨b, le, h⟩ := ih
    have c := (Std.U2 p).card_digits
    have := Nat.finite_of_card_ne_zero (c.trans_ne (NeZero.ne _))
    obtain ⟨d⟩ := Finite.card_eq.1 ((Nat.card_zmod (p ^ 2)).trans c.symm)
    have d1 := fun i => LF.norm_digit _ (d i).2
    have nm : ∀ x : Q2 p, ‖x / (p : Q2 p) ^ (n + 1)‖ = ‖x‖ * p ^ (n + 1) := fun x => by
      rw [norm_div, norm_pow, LF.norm_p p, inv_pow, div_inv_eq_mul]
    have lt := pow_lt_pow_right₀ (Std.p1 (p := p)) n.lt_succ_self
    refine ⟨fun i => (d i).1 / (p : Q2 p) ^ (n + 1) + b (i / p ^ 2),
      fun i => EllipticFunctions.Ser.add_le (by grw [nm, d1, one_mul]) ((le _).trans lt.le), fun m k e i j l => ?_⟩
    obtain _ | k := k; · exact Nat.modEq_one
    simp only [add_sub_add_comm, ← sub_div] at l
    have z := (EllipticFunctions.Ser.sub_le (l.trans (pow_le_pow_right₀ Std.p1.le (by omega))) (EllipticFunctions.Ser.sub_le (le (i / p ^ 2)) (le (j / p ^ 2)))).trans_lt lt
    rw [add_sub_cancel_right, nm, mul_lt_iff_lt_one_left (lt.trans_le' (by positivity))] at z
    have z := d.injective (Subtype.ext (((Std.U2 p).existsUnique_digit (d1 i)).unique ⟨(d i).2, by simp⟩ ⟨(d j).2, z⟩))
    rw [z, sub_self, zero_div, zero_add] at l
    rw [Nat.ModEq, pow_succ' _ k, Nat.mod_mul, Nat.mod_mul, h m k (by omega) _ _ l, (ZMod.natCast_eq_natCast_iff' ..).1 z]

theorem exists_prod {x : ℂ_[p]} {m} (hx : ‖x‖ ≤ radius p m) (n : ℕ) : ∃ Z : Finset ℂ_[p], #Z < (p ^ 2) ^ (m + n) ∧
    (∀ z ∈ Z, z ≠ 0 ∧ ∃ a : Q2 p, ‖a‖ ≤ p ^ (m + n) ∧ tor 𝔈 s a = z) ∧ ∏ z ∈ Z, ‖x - z‖ ≤ (p : ℝ)⁻¹ ^ n := by
  classical
  induction n with
  | zero => exact ⟨∅, NeZero.pos _, by simp⟩
  | succ n ih =>
    obtain ⟨Z, c, mem, le⟩ := ih
    obtain ⟨b, hb, sp⟩ := exists_spread p (m + (n + 1))
    have q : (p ^ 2) ^ (m + (n + 1)) = (p ^ 2 - 1) * (p ^ 2) ^ (m + n) + (p ^ 2) ^ (m + n) := by rw [← add_one_mul, Std.q1_succ]; ring
    obtain ⟨W, sub, cW⟩ := exists_subset_card_eq (n := (p ^ 2 - 1) * (p ^ 2) ^ (m + n))
      (s := (range ((p ^ 2) ^ (m + (n + 1)))).image (fun i => tor 𝔈 s (b i)) \ insert 0 Z) (le_trans (by
        rw [card_image_of_injOn fun i hi j hj e => (sp 0 _ (zero_add _).symm i j (by rw [pow_zero]; exact (tor_eq_iff 𝔈 s).1 e)).eq_of_lt_of_lt
          (mem_range.1 hi) (mem_range.1 hj), card_range]
        have := card_insert_le 0 Z; omega) (le_card_sdiff _ _))
    rw [subset_sdiff, disjoint_insert_right] at sub
    refine ⟨Z ∪ W, (card_union_le _ _).trans_lt (by omega), forall_mem_union.2 ⟨fun z h => (mem z h).imp_right fun ⟨a, l, e⟩ =>
      ⟨a, l.trans (pow_le_pow_right₀ Std.p1.le (by omega)), e⟩, fun z h => ⟨ne_of_mem_of_not_mem h sub.2.1,
        let ⟨i, _, e⟩ := mem_image.1 (sub.1 h); ⟨_, hb i, e⟩⟩⟩, ?_⟩
    have pw := fun k => pow_le_of_le_one (radius_pos (p := p) (m + n)).le (radius_lt _).le (NeZero.ne ((p ^ 2) ^ (k : ℕ)))
    have : ∏ z ∈ W, ‖x - z‖ ≤ ∏ _ ∈ W, radius p (m + n) := prod_le_prod₀ (by simp) fun z h => by
      obtain ⟨i, -, rfl⟩ := mem_image.1 (sub.1 h)
      refine EllipticFunctions.Ser.sub_le (hx.trans (radius_pow (p := p) m n ▸ pw n)) ?_
      obtain z | ⟨_, k, -, -, e⟩ := norm_tor_of_le 𝔈 s (n := m + n) (hb i)
      · rw [(tor_eq_iff 𝔈 s (b := 0)).2 (by rwa [sub_zero]), tor, zero_smul, lev_zero, norm_zero]; exact (radius_pos _).le
      · exact e ▸ pw k
    grw [prod_union sub.2.2.symm, le, this, prod_const, cW, radius_count, pow_succ]

theorem coeff_le_of_nodes (h : Conv g) {r : ℝ} (r0 : 0 < r) (r1 : r < 1) {d : ℕ} (top : ∀ n > d, ‖coeff n g‖ * r ^ n < ‖coeff d g‖ * r ^ d)
    {z : ℕ → ℂ_[p]} {I : Finset ℕ} (c : #I = d + 1) (hz : ∀ i, ‖z i‖ ≤ r) (inj : Set.InjOn z I)
    (le : ∀ i ∈ I, ‖ev g (z i) / ∏ j ∈ I.erase i, (z i - z j)‖ ≤ C) : ‖coeff d g‖ ≤ C := by
  let Δ (I : Finset ℕ) (n : ℕ) := ∑ i ∈ I, z i ^ n / ∏ j ∈ I.erase i, (z i - z j)
  have low : ∀ I : Finset ℕ, Set.InjOn z I → ∀ n < #I, Δ I n = if #I - 1 = n then 1 else 0 := fun I inj n h => by
    simpa using (Lagrange.coeff_eq_sum inj (P := .X ^ n) (by simpa)).symm
  have high : ∀ n, ∀ I : Finset ℕ, Set.InjOn z I → ‖Δ I n‖ * r ^ #I ≤ r ^ (n + 1) := fun n => by
    induction n with (intro I inj; obtain rfl | ⟨k, hk⟩ := I.eq_empty_or_nonempty; (simp [Δ]; positivity))
    | zero => rw [low I inj 0 (card_pos.2 ⟨k, hk⟩), ← card_erase_add_one hk, Nat.add_sub_cancel]; split_ifs with e <;> simp [e, r0.le]
    | succ n ih =>
      have e : Δ I (n + 1) - z k * Δ I n = Δ (I.erase k) n := by
        simp only [Δ, mul_sum, ← sum_sub_distrib, pow_succ', mul_div_assoc, ← sub_mul]
        rw [← sum_erase (a := k) _ (by simp)]
        refine sum_congr rfl fun i hi => ?_
        rw [mem_erase] at hi
        rw [← mul_prod_erase _ _ (mem_erase.2 ⟨hi.1.symm, hk⟩), erase_right_comm, ← mul_div_assoc,
          mul_div_mul_left _ _ (sub_ne_zero.2 (inj.ne hi.2 hk hi.1))]
      rw [eq_add_of_sub_eq e, ← le_div_iff₀ (by positivity)]
      apply EllipticFunctions.Ser.add_le <;> rw [le_div_iff₀ (by positivity)]
      · grw [← card_erase_add_one hk, pow_succ, ← mul_assoc, ih _ (inj.mono (erase_subset k I)), ← pow_succ]
      · grw [norm_mul, mul_assoc, ih I inj, hz, ← pow_succ']
  have S := hasSum_sum fun i (_ : i ∈ I) => (h.hasSum ((hz i).trans_lt r1)).div_const (∏ j ∈ I.erase i, (z i - z j))
  simp only [mul_div_assoc, ← mul_sum] at S
  refine (EllipticFunctions.Ser.norm_eq (ArtinSoluble.C.Rec.Ser.hasSum_norm_lt (S.sub (hasSum_ite_eq d (coeff d g))) fun n => ?_)).ge.trans
    (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty (card_pos.1 (by omega)) le)
  change ‖_ * Δ I n - _‖ < _
  obtain l | l := le_or_gt n d
  · have pos := pos_of_mul_pos_left ((top _ d.lt_succ_self).trans_le' (by positivity)) (pow_pos r0 d).le
    rw [low I inj n (by omega), c]; by_cases e : n = d <;> simpa [e, eq_comm (a := d)] using pos
  · have := high n I inj
    rw [c, pow_succ, pow_succ, ← mul_assoc] at this
    refine lt_of_mul_lt_mul_right ((top n l).trans_le' ?_) (pow_pos r0 d).le
    grw [if_neg l.ne', sub_zero, norm_mul, mul_assoc, le_of_mul_le_mul_right this r0]

theorem coeff_le_of_tor (h : Conv g) (hC : ∀ a, ‖ev g (tor 𝔈 s a)‖ ≤ C) {n d : ℕ} (hd : d < (p ^ 2) ^ (n + 1))
    (top : ∀ m > d, ‖coeff m g‖ * radius p n ^ m < ‖coeff d g‖ * radius p n ^ d) : ‖coeff d g‖ * radius p n ^ ((n + 1) * d) ≤ C := by
  obtain ⟨b, hb, sp⟩ := exists_spread p (n + 1)
  have r0 := radius_pos (p := p) n; have r1 := radius_lt (p := p) n
  have inj : ∀ i ∈ range (d + 1), ∀ j ∈ range (d + 1), ‖b i - b j‖ ≤ 1 → i = j := fun i hi j hj e =>
    (sp 0 _ (zero_add _).symm i j (by rwa [pow_zero])).eq_of_lt_of_lt ((mem_range.1 hi).trans_le hd) ((mem_range.1 hj).trans_le hd)
  rw [← le_div_iff₀ (by positivity)]
  refine coeff_le_of_nodes h r0 r1 top (z := fun i => tor 𝔈 s (b i)) (card_range _) (fun i => ?_)
    (fun i hi j hj e => inj i hi j hj ((tor_eq_iff 𝔈 s).1 e)) fun i hi => ?_
  · obtain z | ⟨_, k, -, -, e⟩ := norm_tor_of_le 𝔈 s (hb i)
    · rw [(tor_eq_iff 𝔈 s (b := 0)).2 (by rwa [sub_zero]), tor, zero_smul, lev_zero, norm_zero]; exact r0.le
    · exact e.trans_le (pow_le_of_le_one r0.le r1.le (NeZero.ne _))
  rw [norm_div, norm_prod]
  refine div_le_div₀ ((norm_nonneg _).trans (hC 0)) (hC _) (by positivity) ?_
  have cnt : ∀ Q, ∑ j ∈ (range (d + 1)).erase i, (if i ≡ j [MOD Q] then Q else 0) ≤ d := fun Q => by
    rw [← sum_filter, sum_const, filter_erase, card_erase_of_mem (mem_filter.2 ⟨hi, .rfl⟩)]
    refine (Nat.mul_le_mul_right Q (tsub_le_iff_right.2 (le_trans ?_ (card_range _).le))).trans (Nat.div_mul_le_self d Q)
    exact card_le_card_of_injOn (· / Q) (fun j h => mem_range_succ_iff.2 (Nat.div_le_div_right (mem_range_succ_iff.1 (mem_filter.1 h).1)))
      fun j h k l e => Nat.ext_div_modEq e ((mem_filter.1 h).2.symm.trans (mem_filter.1 l).2)
  have := pow_le_pow_of_le_one r0.le r1.le (sum_le_card_nsmul (range (n + 1)) _ d fun k _ => cnt ((p ^ 2) ^ k))
  rw [card_range, sum_comm, ← prod_pow_eq_pow_sum] at this
  refine this.trans (prod_le_prod₀ (fun _ _ => by positivity) fun j hj => ?_)
  rw [mem_erase] at hj
  obtain ⟨m, k, e, l, t⟩ := (norm_tor_of_le 𝔈 s (EllipticFunctions.Ser.sub_le (hb i) (hb j))).resolve_left fun z => hj.1 (inj i hi j hj.2 z).symm
  rw [tor_sub, t]
  exact pow_le_pow_of_le_one r0.le r1.le ((single_le_sum (a := k) (by simp) (mem_range.2 (by omega))).trans'
    (if_pos (sp _ k (by omega) i j l.le)).ge)

end Cv

theorem SeriesBoundedBy.coeff_one (h : SeriesBoundedBy g C) (n : ℕ) (h0 : ∀ a : Q2 p, ‖a‖ ≤ p ^ n → ev g (tor 𝔈 s a) = 0) :
    ‖coeff 1 g‖ ≤ C * (p : ℝ)⁻¹ ^ n := by
  obtain ⟨Z, -, mem, le⟩ := Cv.exists_prod 𝔈 s (norm_zero.trans_le (Cv.radius_pos 0).le) n
  rw [zero_add] at mem
  obtain ⟨f, hf, rfl⟩ := h.exists_div (Z.cons 0 fun m => (mem 0 m).1 rfl) ((Finset.forall_mem_cons ..).2
    ⟨by simpa [tor, lev_zero] using h0 0, fun z m => by obtain ⟨-, a, l, rfl⟩ := mem z m; exact ⟨Cv.lev_lt .., h0 a l⟩⟩)
  rw [Finset.prod_cons, map_zero, sub_zero, mul_assoc, coeff_succ_X_mul]
  grw [← hf 0, ← le]; simp [mul_comm]

open Cv in
theorem Bdd.le_of_tor (h : Bdd g) (hC : ∀ a, ‖ev g (tor 𝔈 s a)‖ ≤ C) : SeriesBoundedBy g C := fun j => not_lt.1 fun lt => by
  obtain ⟨M, h⟩ := h
  obtain ⟨B, CB, lt⟩ := exists_between lt
  have B0 := ((norm_nonneg _).trans (hC 0)).trans_lt CB
  have j0 := B0.trans lt
  have r0 := radius_pos (p := p)
  choose d max top using fun n => exists_top h.conv (by rintro rfl; simp at j0) (r0 n) (radius_lt n)
  have pos := fun n => pos_of_mul_pos_left ((mul_pos j0 (pow_pos (r0 n) j)).trans_le (max n j)) (pow_pos (r0 n) _).le
  obtain ⟨v, hv⟩ : ∃ v : ℕ → ℝ, ∀ n, (radius p n).log = -v n := ⟨_, fun _ => (neg_neg _).symm⟩
  have v0 : ∀ n, 0 < v n := fun n => neg_lt_zero.1 (hv n ▸ Real.log_neg (r0 n) (radius_lt n))
  have vq : ∀ n k, ((p ^ 2) ^ k : ℕ) * v (n + k) = v n := fun n k => by simpa [hv] using congrArg Real.log (radius_pow (p := p) n k)
  have v2 : ∀ n, 4 * v (n + 1) ≤ v n := fun n =>
    vq n 1 ▸ mul_le_mul_of_nonneg_right (by rw [pow_one]; exact_mod_cast (mixed p).four_le) (v0 _).le
  have lg : ∀ {a : ℝ} n (k : ℕ), 0 < a → (a * radius p n ^ k).log = a.log - k * v n := fun n k h => by
    rw [Real.log_mul h.ne' (pow_pos (r0 n) k).ne', Real.log_pow, hv]; ring
  have max := fun n k h => (lg n k h).ge.trans ((Real.log_le_log (mul_pos h (pow_pos (r0 n) k)) (max n k)).trans (lg n _ (pos n)).le)
  have nn : ∀ (k : ℕ) n, 0 ≤ k * v n := fun k n => mul_nonneg k.cast_nonneg (v0 n).le
  have S : Summable fun n => (d n + j : ℕ) * v n := by
    let N n := ‖coeff (d n) g‖.log - (d n + j : ℕ) * v n
    refine summable_of_sum_range_le (c := 2 * (M.log - N 0)) (fun n => nn _ n) fun n =>
      (Finset.sum_le_sum (g := fun n => 2 * (N (n + 1) - N n)) fun n _ => ?_).trans ?_
    · have a := mul_le_mul_of_nonneg_left (v2 n) (d n + j).cast_nonneg
      simp only [N, Nat.cast_add] at a ⊢; linarith only [a, max (n + 1) _ (pos n), nn (d n) n, nn j n]
    · rw [← Finset.mul_sum, Finset.sum_range_sub]; simp only [N]; linarith only [Real.log_le_log (pos n) (h _), nn (d n + j) n]
  have gap := sub_pos.2 (Real.log_lt_log B0 lt)
  refine Real.not_summable_one_div_natCast ((S.div_const (‖coeff j g‖.log - B.log)).of_norm_bounded_eventually_nat ?_)
  filter_upwards [S.tendsto_atTop_zero.eventually_lt_const (v0 0), eventually_gt_atTop 0] with n small n0
  rw [← vq 0 n, zero_add] at small
  have := Real.log_le_log (mul_pos (pos n) (pow_pos (r0 n) _)) ((coeff_le_of_tor 𝔈 s h.conv hC
    ((le_self_add.trans_lt (Nat.cast_lt.1 (lt_of_mul_lt_mul_right small (v0 n).le))).trans ((mixed p).mono n.lt_succ_self)) (top n)).trans CB.le)
  rw [lg n _ (pos n)] at this
  rw [Real.norm_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) gap]
  push_cast at this ⊢
  linarith only [this, max n j j0, le_mul_of_one_le_left (nn j n) (Nat.one_le_cast.2 n0)]

end ArtinSoluble.L.Op.EllipticFunctions
