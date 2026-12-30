import Gln.GaussianModel.FiniteCovers.Rigidity.ScrambledMark

noncomputable section
namespace FiniteCoverTheory.Rigid
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions MeasureTheory Function Filter Topology
open Entropy (Leads)
open scoped ENNReal

variable {L : Lin} [World L] {ℓ N n d : ℕ} (R : Digits L ℓ) {α ι : Type} {x y : L.SubspaceFlag}

theorem le_pair_sum (y) (s : Finset α) (a : α → SlidingFunctions.Digit →₀ ℝ) : ∑ l ∈ s, pair (R.q (a l)) y ≤ pair (R.q (∑ l ∈ s, a l)) y := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons l s n ih => rw [Finset.sum_cons, Finset.sum_cons, R.q_add]; exact (add_le_add le_rfl ih).trans (le_pair_add_left ..)

theorem norm_sum_ones {U : α → Finset SlidingFunctions.Digit} (h : Pairwise (Disjoint on U)) {w : α → ℝ} (p : ∀ l, 0 ≤ w l) (s : Finset α) :
    ‖R.q (∑ l ∈ s, w l • ones (U l))‖ ^ 2 = ∑ l ∈ s, w l ^ 2 * (U l).card := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons l s n ih =>
    rw [Finset.sum_cons, Finset.sum_cons, R.q_add, Flag.norm_add_sq, ih, R.q_smul _ (p l), pair_smul_left _ _ (p l), R.pair_ones,
      Finset.sum_eq_zero (s := U l), Flag.norm_smul _ (p l), R.norm_ones]
    · simp [mul_pow]
    · refine fun i m => (Finset.sum_apply' _).trans (Finset.sum_eq_zero fun k j => ?_)
      simp [Finset.disjoint_left.1 (h (ne_of_mem_of_not_mem j n).symm) m]

variable {R} [Fact ℓ.Prime] [NeZero N] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : SlidingFunctions.Tower D Z) {κ f : Z → ℝ}
  {U : Fin d → Register ℕ (Fin ℓ) (ZMod (ℓ ^ N))} {j : Z → Fin d} {B : ℝ}

theorem respond_controls {m : Z → L.SubspaceFlag} {ϱ} (u : Pairwise (Disjoint on fun l => (U l).digits)) (J : Measurable j) (k : Confined κ) (p : ∀ ζ, 0 ≤ κ ζ)
    (b : ∀ ζ, κ ζ ≤ B) (h : BddFlags m) (F : BddReal f) (fin : y.height ≠ ∞) (o : LiesOn R (Set.range .inr)ᶜ x)
    (r : LiesOn R (Set.range .inr)ᶜ (R.q ϱ))
    (l : ∀ ζ v a, response v a (m ζ) y + pair (R.q ϱ) y ≤ response v a (R.q ((√N)⁻¹ • ones (U (j ζ)).lift.digits + ϱ)) y + f ζ) (t z) :
    T.respond κ m t z y ≤ √(∑ l, T.total ({ζ | j ζ = l}.indicator κ) z ^ 2) * d2 y x + d * (B * y.height.toReal / Real.exp (Z.pos z - t)) +
      T.total (fun ζ => κ ζ * f ζ) z := by
  let a l := (√N)⁻¹ • ones (U l).lift.digits
  let w l := T.total ({ζ | j ζ = l}.indicator κ) z
  have K l : Confined ({ζ | j ζ = l}.indicator κ) := k.indicator (J (.singleton l))
  have P l ζ : 0 ≤ {ζ | j ζ = l}.indicator κ ζ := Set.indicator_nonneg (fun ζ _ => p ζ) ζ
  have q l : 0 ≤ w l := T.total_nonneg (P l) z
  have h₁ := respond_le_add (y := y) (y' := y) (m' := fun ζ => R.q (a (j ζ) + ϱ)) T k p h ((BddFlags.of_finite fun l => R.q (a l + ϱ)).comp J)
    ((F.mul (.const 1)).add (.const (-pair (R.q ϱ) y))) (fun ζ _ v a => by linarith [l ζ v a]) t z
  rw [total_affine T k F] at h₁
  have h₂ : T.respond κ (fun ζ => R.q (a (j ζ) + ϱ)) t z y = ∑ l, T.respond ({ζ | j ζ = l}.indicator κ) (fun _ => R.q (a l + ϱ)) t z y := by
    simp only [Frobenius.respond]; rw [← integral_finsetSum _ fun l _ => T.integrable_respond (K l) (.const _) z y]; simp [Set.indicator_apply]
  have h₃ : ∑ l, w l = T.total κ z := by
    simp only [w, Frobenius.total]; rw [← integral_finsetSum _ fun l _ => T.integrable_total (K l) z]; simp [Set.indicator_apply]
  have h₄ := Finset.sum_le_sum (s := .univ) fun l _ => T.respond_const_le (K l) (P l)
    (fun ζ => (Set.indicator_le_self' (fun ζ _ => p ζ) ζ).trans (b ζ)) (R.neutral_q (a l + ϱ)) fin t z
  rw [← h₂, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at h₄
  have h₅ := le_pair_sum R y .univ fun l => w l • (a l + ϱ)
  simp only [R.q_smul _ (q _), pair_smul_left _ _ (q _)] at h₅
  simp only [_root_.smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, h₃] at h₅
  rw [add_comm (Finset.sum ..), R.q_add (_ • ϱ), R.q_smul _ (T.total_nonneg p z)] at h₅
  have h₆ := le_of_abs_le (abs_pair_cross_le (T.total κ z • R.q ϱ + R.q (∑ l, w l • a l)) (T.total κ z • R.q ϱ) y x)
  have h₇ : LiesOn R (Set.range .inr) (R.q (∑ l, w l • a l)) := LiesOn.mono (R.on_q _) (by rintro (i | i) <;> simp [a])
  have h₈ : ‖R.q (∑ l, w l • a l)‖ = √(∑ l, w l ^ 2) := by
    rw [← Real.sqrt_sq (Flag.norm_nonneg _)]; simp only [a, smul_smul]
    rw [norm_sum_ones R (fun _ _ n => by simpa [onFun] using u n) fun l => mul_nonneg (q l) (by positivity)]
    have e l : (U l).digits.card = N := Nat.pow_right_injective (Fact.out : ℓ.Prime).two_le (by simpa using (U l).card_eq.symm)
    simp [e, mul_pow, NeZero.ne]
  rw [(R.factors disjoint_compl_left).pair_add_left (r.smul _) h₇ o, R.mean_q, d2_add_self, h₈, pair_smul_left _ _ (T.total_nonneg p z)] at h₆
  simp only [w] at h₅ h₆; linarith

variable (c : Leads R) (M : Frame Z) {W : Loads Z ι} {μ : ι → ℕ} {δ : ι → Z → Controls ℓ → UnitAddCircle} {e : ι} {S : Set Z}
  (s : Separate W μ κ) (h : IsShift δ) (m : e ∈ W.index) (u : Pairwise (Disjoint on fun l => (U l).digits)) (J : Measurable j) (bad : MeasurableSet S)
  (good : ∀ ζ ∉ S, ∀ x, dist (δ e ζ x) ((U (j ζ)).read x).toAddCircle ≤ ((ℓ : ℝ) ^ N)⁻¹) (b : ∀ ζ, κ ζ ≤ B) (F : BddReal f)
  (l : ∀ n ζ, κ ζ ≠ 0 → gap W (M.marks c μ N n δ) (M.marks c μ N n 0) ζ ≤ f ζ)
include s h m u J bad good b F l

theorem Separate.norm_sq_le_only (n z) : ‖T.mixed W (M.marks c μ N n δ) 0 z‖ ^ 2 ≤ ‖T.mixed (Rigid.only W (μ · ≠ μ e)) (M.marks c μ N n δ) 0 z‖ ^ 2 +
    2 * (√(∑ l, T.total ({ζ | j ζ = l}.indicator κ) z ^ 2) * T.total (fun ζ => κ ζ * f ζ) z + d * B / W.price * (W.index.card * T.total κ z) ^ 2 +
      (T.total (fun ζ => κ ζ * (S.indicator 2 ζ + (c.C + 4) / √N)) z * T.total κ z + T.total κ z * (slack c n * (W.index.card * T.total κ z)))) := by
  classical
  have k := M.bddFlags_marks (N := N) (n := n) c μ h
  have k₀ := M.bddFlags_marks (N := N) (n := n) c μ .zero
  have w : T.burden W z = W.index.card * T.total κ z := by simp [Frobenius.burden, s.κ_eq]
  let Ω := digits M.D (-n) n ∪ (dial ℓ (N + n) (μ e)).digits
  have o j : .inr j ∉ Ω := by simp [Ω]
  have E : BddReal fun ζ => S.indicator 2 ζ + (c.C + 4) / √N := ((BddReal.const 2).indicator bad).add (.const _)
  have t : 0 ≤ (√N)⁻¹ := by positivity
  have v := respond_controls (R := R) (ϱ := (√N)⁻¹ • ones Ω) T u J s.confined s.nonneg b (k e)
    ((E.mul (.const (T.total κ z))).add (.const (slack c n * T.burden W z))) (T.isAverage W k 0 z).finite
    (M.liesOn_mixed (N := N) (n := n) (K := ∅) W c T μ .zero (fun _ _ _ _ _ => rfl)
      (fun j m => by obtain ⟨_, _, _, _, _, rfl⟩ := mem_digits.1 m; simp [digit]) (by simp [digit]) (by simp) 0 z)
    (by rw [R.q_smul _ t]; exact ((liesOn_ones R Ω).smul _).mono (by rintro _ m ⟨j, rfl⟩; exact o j m)) (fun ζ v a => by
      have H : DependsOn (hidden N n (μ e) (M.read (ℓ := ℓ) n (μ e) ζ)) Ω := dependsOn_hidden ((M.dependsOn_read ..).mono (by simp [Ω])) (by simp [Ω])
      have G := coarse_eq_gate_smul (R := R) (U (j ζ)) H o
      have p : response v a (M.marks c μ N n δ e ζ) _ ≤ _ + (d2 (M.marks c μ N n δ e ζ) _ * _ + _) :=
        (M.ignores W c T μ h 0 z).mark_response_le_coarse_add c (U (j ζ)) (M.plain_read n (μ e) ζ) (M.plain h ..) t (T.mixed W (M.marks c μ N n δ) 0 z) v a
      have q := le_rampPairing_add_left v a (y := (√N)⁻¹ • coarse n (μ e) R (U (j ζ)) (M.read n (μ e) ζ)) (y' := R.q ((√N)⁻¹ • ones Ω))
        (T.mixed W (M.marks c μ N n δ) 0 z) (In.smul (by rw [G, in_neutral_aut]; exact R.neutral_q _) (isLat_class _) _) (R.neutral_q _)
      conv_rhs at q => rw [R.q_smul _ t, ← Flag.smul_add _ _ t, coarse_add _ H o, ← R.q_smul _ t, _root_.smul_add]
      have r : d2 (M.marks c μ N n δ e ζ) ((√N)⁻¹ • coarse n (μ e) R (U (j ζ)) (M.read n (μ e) ζ)) ≤ S.indicator 2 ζ + (c.C + 4) / √N := by
        by_cases i : ζ ∈ S
        · refine (d2_triangle _ _ _).trans (add_le_add ?_ (d2_coarse (δ := fun x => ((U (j ζ)).read x).toAddCircle) c _ (M.plain_read ..)
            ((U _).finitary.map _) (by simp)))
          rw [Set.indicator_of_mem i]; exact d2_mark_le_two ..
        · rw [Set.indicator_of_notMem i, zero_add]; exact d2_coarse c _ (M.plain_read ..) (h.fin ..) (good ζ i)
      linarith [mul_le_mul r (s.d2_only T k (M.norm_marks_le c μ) m 0 z) (d2_nonneg ..) ((d2_nonneg ..).trans r),
        mul_le_mul_of_nonneg_left (norm_only_le (W := W) T (μ · ≠ μ e) k (M.norm_marks_le c μ) 0 z) (slack_nonneg c n)]) 0 z
  rw [total_affine T s.confined E, w] at v
  have r := (T.isAverage W k 0 z).le_rise (T.isAverage (Rigid.only W (μ · ≠ μ e)) k 0 z)
  rw [Frobenius.gain, Frobenius.gain, only_price, show (Rigid.only W (μ · ≠ μ e)).index = W.index.erase e by ext; simp [s.injective.eq_iff, and_comm],
    Finset.sum_erase_eq_sub m, show (Rigid.only W (μ · ≠ μ e)).κ = W.κ from rfl, s.κ_eq] at r
  have p := mul_le_mul_of_nonneg_left ((T.d2_mixed_le W k 0 z k₀).trans (s.weigh_le T k k₀ F (l n) z))
    (Real.sqrt_nonneg (∑ l, T.total ({ζ | j ζ = l}.indicator κ) z ^ 2))
  have q : d * (B * (T.mixed W (M.marks c μ N n δ) 0 z).height.toReal / Real.exp (Z.pos z - 0)) ≤ d * B / W.price * T.burden W z ^ 2 := by
    have := (s.nonneg 1).trans (b 1); have := W.price_pos
    calc _ ≤ d * (B * (Real.exp (Z.pos z - 0) / W.price * (T.burden W z * 1) ^ 2 / 1) / Real.exp (Z.pos z - 0)) := by
          gcongr _ * (_ * ?_ / _); refine (T.height_mixed_le W k 0 z).trans ?_
          have := T.weigh_nonneg W z (f := (‖M.marks c μ N n δ · ·‖)) fun _ _ _ _ => Flag.norm_nonneg _
          gcongr; exacts [Rigid.weigh_le W T z (fun i => (k i).norm) fun _ _ _ _ => M.norm_marks_le .., by norm_num]
      _ = _ := by field_simp
  rw [w] at q
  linarith [sq_nonneg (d2 (T.mixed W (M.marks c μ N n δ) 0 z) (T.mixed (Rigid.only W (μ · ≠ μ e)) (M.marks c μ N n δ) 0 z))]

theorem Separate.coh_le_only [SlidingFunctions.Values T] : M.coh W T c μ N δ ≤ M.coh (Rigid.only W (μ · ≠ μ e)) T c μ N δ +
    2 * (√(∑ l, (∫ ζ in {ζ | j ζ = l}, κ ζ) ^ 2) * (∫ ζ, κ ζ * f ζ) + d * B / W.price * W.index.card ^ 2 +
      ∫ ζ, κ ζ * (S.indicator 2 ζ + (c.C + 4) / √N)) := by
  have k := T.total_remote s.confined
  have E : BddReal fun ζ => S.indicator 2 ζ + (c.C + 4) / √N := ((BddReal.const 2).indicator bad).add (.const _)
  have o l : MeasurableSet {ζ | j ζ = l} := J (.singleton l)
  have r n := le_of_tendsto_of_tendsto' (tendsto_remoteBandCoherence W T (M.constantMarks c μ h)) ((tendsto_remoteBandCoherence _ T (M.constantMarks c μ h)).add
    (((((tendsto_finsetSum _ fun l _ => (T.total_remote (s.confined.indicator (o l))).pow 2).sqrt.mul (T.total_remote (s.confined.mul F))).add
      (((k.const_mul _).pow 2).const_mul _)).add (((T.total_remote (s.confined.mul E)).mul k).add (k.mul ((k.const_mul _).const_mul _)))).const_mul 2))
    (s.norm_sq_le_only T c M h m u J bad good b F l n)
  simp only [s.load, mul_one, one_mul, integral_indicator (o _)] at r
  simpa only [zero_mul, add_zero] using le_of_tendsto_of_tendsto' (M.tendsto_coh W T c μ h) ((M.tendsto_coh _ T c μ h).add
    (((((slack_arbitrarily_small c).mul_const _).const_add _).const_add _).const_mul 2)) r

end FiniteCoverTheory.Rigid
