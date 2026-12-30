import Gln.GaussianModel.AllRanks.Ample.WeightIntegral
noncomputable section
namespace Grand.Ample.Inner
open Limit Entry Real
variable {n C : ℕ} {ι P : Type} [Places n P] {R ε η ρ : ι → ℝ} {N : ι → Window} {F : ∀ i, (N i).Cell n → Profile n} {χ : ∀ i, AtomicBall n (N i) → ℝ}

theorem Regime.Regular.exists_dominated {S : Regime ι P} {u} (h : S.Regular u) :
    ∃ H v : ι → P → ℝ, (∀ i, Dominates (H i) (v i)) ∧ (S.Small fun i p => v i p - u i p) ∧ AuxOrderCondition S.R fun i M => S.Std i M (H i) := by
  obtain ⟨b, hb, b1, k⟩ := (h.up.and h.down).out
  choose Q hQ s N using fun i => (k i).1.2
  choose Q' hQ' s' N' using fun i => (k i).2.2
  choose D hD N using fun i => N i ()
  choose D' hD' N' using fun i => N' i ()
  simp only [abs_le] at N N'
  refine ⟨fun i p => (D i p + Q' i p + (D' i p + Q i p)) / 2, fun i p => (D i p + Q' i p - (D' i p + Q i p)) / 2,
    fun i => ⟨((hD i).add (hQ' i)).congr fun _ => by ring, ((hD' i).add (hQ i)).congr fun _ => by ring⟩,
    .of_le S.εh_nonneg hb fun i p => abs_le.2 ⟨by linarith [N i p, N' i p], by linarith [N i p, N' i p]⟩,
    .of_bounded ((hb.add hb).add hb) fun i M _ l => Regime.std_mono (Regime.std_close (S.std_add (s i) (s' i)) (by linarith [b1 i]) fun p => ?_) l⟩
  have := mul_le_mul_of_nonneg_left (S.le_e i p) (zero_le_one.trans (b1 i))
  exact abs_le.2 ⟨by linarith [N i p, N' i p], by linarith [N i p, N' i p]⟩

theorem Tolerance.exists_dominated (T : Tolerance n R ε) {g y Ψ u : ι → P → ℝ} {g0 hg} (h : (T.thinStandardScales (g := g) g0 hg y Ψ).Regular u) (hy : Ord R (fun _ => majorant) y)
    (hΨ : Ord R (fun _ => majorant) Ψ) (hu : Ord R (fun _ => majorant) u) : ∃ H v : ι → P → ℝ, (∀ i, Dominates (H i) (v i)) ∧ Ord R (fun _ => majorant) H ∧
      Ord R (fun _ => majorant) v ∧ ((T.thinStandardScales g0 hg y Ψ).Small fun i p => v i p - u i p) ∧
      ∃ a b : ι → ℝ, Bounded R a ∧ Bounded R b ∧ (T.thinStandardScales g0 hg y Ψ).Thin fun i p => H i p - a i * y i p - b i * Ψ i p := by
  obtain ⟨H, v, d, s, k⟩ := h.exists_dominated
  obtain ⟨M, hM, -, k⟩ := k.out
  choose a b ha hb k using k
  let S := T.thinStandardScales g0 hg y Ψ
  have t : S.Thin _ := .of_le S.e_nonneg hM k
  exact ⟨H, v, d, (((t.trans S.e_le).add (hy.smul (hM.of_abs_le ha))).add (hΨ.smul (hM.of_abs_le hb))).congr fun _ _ => by ring,
    (((S.thin_of_small s).trans S.e_le).add hu).congr fun _ _ => by ring, s, a, b, hM.of_abs_le ha, hM.of_abs_le hb, t⟩

theorem exists_approx (E : ∀ p : P, Estimates (chain p) C (majorant p)) (hχ : Basic R N χ) (hF : SmoothCells R F) (hρ : Bounded R ρ) (hη : Bounded R η)
    (η0 : ∀ i, 0 ≤ η i) (decay : ∀ i a, Decay (n + 2 * C + 4) (ρ i) (η i) (F i a)) : (∀ i (p : P), Converges (chain p) (N i) fun B => χ i B * thetaOf (F i) B) ∧
      ∃ ε : ι → ℝ, Negligible R ε ∧ AuxOrderCondition R fun i M => ∃ v : P → ℝ, DominatedSizeLE v M ∧
        SizeLE (fun p => (chain p).total (N i) (fun B => χ i B * thetaOf (F i) B) - v p) (M * (η i + ε i)) := by
  obtain ⟨ε, ε₀, b, T, h₀, hb, le⟩ := exists_tolerance n hη η0
  have ψ := isBump_round (E := Euc (Fin n)) one_pos
  obtain ⟨N', m, W, w, ℓ, y, Ψ, fine, -, h, av, -, -, K⟩ := exists_core T E hχ (.int 1) ψ.nonneg (one_pos.trans_eq ψ.zero.symm) (.const 0) hF hρ hb fun i a => (decay i a).mono (le i).2
  obtain ⟨r, a, hr, -, early⟩ := weight_early hχ.weight (chain (Divisors.nonempty P).some).dim_ne_zero
  obtain ⟨M, hM, M1, k⟩ := (h.ord.and ((AuxOrderCondition.le hr).and (.le h.bounded))).out
  have o := Ord.refl (R := R) fun _ => h_nonneg (X := P)
  have pos (i) : 0 < M i + 3 * M i ^ (C + 1) := by have := M1 i; positivity
  obtain ⟨u, b, hu, ou, hb, I⟩ := (K _ o.nonneg o).2 (fun i p => (M i + 3 * M i ^ (C + 1)) * majorant p)
    (((Regime.Up.up_of_isConvex fun _ => isConvex_majorant).mem ((Ord.refl (Regime.e_nonneg _)).le fun i p => (abs_of_pos (majorant_pos p)).trans_le
      (by dsimp only; linarith [(chain p).z_nonneg, mul_pos (T.pos i) (majorant_pos p)]))).smul (hM.add ((Bounded.const 3).mul (hM.pow _)))) fun i p => mul_pos (pos i) (majorant_pos p)
  replace I (i p) := I.total i p fun t l => by
    have m := h.mem (l.trans_lt (sub_lt_self _ (mul_pos (pos i) (majorant_pos p))))
    refine (early i _ ((Finer.Lowers.early ((fine i).exists_frame m) (early_ball (E p) ((h.two i).trans (k i).2.2) ((h.size i).trans (k i).2.2) m ?_)).mono
      (by nlinarith [(k i).2.1, M1 i]))).trans (early i _ (early_zero _)).symm
    linarith [(abs_le.1 ((k i).1 p)).2, mul_pos (pow_pos (one_pos.trans_le (M1 i)) (C + 1)) (majorant_pos p)]
  obtain ⟨H, v, d, oH, ov, s, -⟩ := T.exists_dominated hu h.ord av.ord ou
  refine ⟨fun i p => (I i p).1, ε₀, h₀, ((oH.and ov).and (s.add (.of_le s.nonneg hb fun i p => (I i p).2))).mono fun i M _ k => ⟨v i, ⟨k.1.2, H i, k.1.1, d i⟩, .symm fun p => ?_⟩⟩
  have := h_nonneg p
  grw [← (le i).1, mul_assoc, ← k.2 p]; simp

variable (R F) in
structure Controlled (s : ℕ → ι → ℝ) : Prop where
  mono (i) : Monotone (s · i)
  nonneg (l i) : 0 ≤ s l i
  smooth : ∃ l, ∀ {κ : Type} (S c : κ → ℝ) (e : κ → ι), (Bounded S fun k => R (e k)) → (Bounded S fun k => |c k| * s l (e k)) →
    SmoothCells S (N := fun k => N (e k)) fun k a u b q => c k * F (e k) a u b q
  decay (K) : ∃ C > 0, ∀ k ≤ K, ∀ i a, ∀ ρ ≥ 1, Decay k ρ (C * s (4 * K) i / ρ ^ K) (F i a)

theorem total_smul {N : Window} (c : Chain n) (a : ℝ) (G : AtomicBall n N → ℝ) :
    c.total N (fun B => a * G B) = a * c.total N G ∧ (a ≠ 0 → Converges c N (fun B => a * G B) → Converges c N G) := by
  simp only [Chain.total, Converges, Set.indicator_const_mul, ← mul_sub]
  exact ⟨MeasureTheory.integral_const_mul .., fun h => (MeasureTheory.integrable_const_mul_iff h.isUnit _).1⟩

variable (P) in
theorem Controlled.tameLE {s} (h : Controlled R F s) (hχ : Basic R N χ) : (∀ i (p : P), Converges (chain p) (N i) fun B => χ i B * thetaOf (F i) B) ∧
    ∀ k, ∃ l D : ℕ, ∀ i, TameLE k (fun p : P => (chain p).total (N i) fun B => χ i B * thetaOf (F i) B) (big (R i) ^ D * s l i) := by
  obtain ⟨C, E⟩ := (estimates P).exists
  obtain ⟨l, smooth⟩ := h.smooth
  choose A A0 decay using h.decay
  let κ := {x : ι × ℕ × ℝ × ℝ // big (R x.1) ≤ x.2.2.1 ∧ A x.2.1 ≤ x.2.2.1 ∧ n + 2 * C + 4 + l ≤ x.2.1 ∧ |x.2.2.2| * s (4 * x.2.1) x.1 ≤ 1}
  have two (x : κ) := (two_le_big _).trans x.2.1
  have hR : Bounded (fun x : κ => x.1.2.2.1) fun x => R x.1.1 := Bounded.self.of_abs_le fun x => (abs_le_big _).trans x.2.1
  obtain ⟨conv, ε, hε, D, H⟩ := exists_approx (η := fun x : κ => x.1.2.2.1 / x.1.2.2.1 ^ x.1.2.1) E (basic_comp hχ _ hR)
    (smooth _ (·.1.2.2.2) _ hR ((Bounded.const 1).of_nonneg (fun _ => mul_nonneg (abs_nonneg _) (h.nonneg ..)) fun x =>
      (mul_le_mul_of_nonneg_left (h.mono _ (by have := x.2.2.2.1; omega)) (abs_nonneg _)).trans x.2.2.2.2)) .self
    (Bounded.self.of_nonneg (fun x => by have := two x; positivity) fun x => div_le_self (by linarith [two x]) (one_le_pow₀ (by linarith [two x])))
    (fun x => by have := two x; positivity) fun x a u b q b0 psd far => by
      have := two x
      have := A0 x.1.2.1
      grw [abs_mul, mul_left_comm, decay x.1.2.1 _ (by have := x.2.2.2.1; omega) x.1.1 a _ (one_le_two.trans (two x)) u b q b0 psd far, ← mul_div_assoc, mul_left_comm, x.2.2.2.2, mul_one, x.2.2.1]
  have e (i c B) : χ i B * thetaOf (fun a u b q => c * F i a u b q) B = c * (χ i B * thetaOf (F i) B) := by
    obtain ⟨j, f, rfl⟩ := B.exists_frame
    simp only [thetaOf, AtomicBall.theta_ball, tsum_mul_left]; ring
  simp only [e, total_smul] at conv H
  refine ⟨fun i p => ?_, fun k => ?_⟩
  · obtain ⟨c, c0, k⟩ := exists_pos_mul_lt one_pos (s (4 * (n + 2 * C + 4 + l)) i)
    exact (total_smul _ c _).2 c0.ne' (conv ⟨(i, n + 2 * C + 4 + l, max (big (R i)) (A (n + 2 * C + 4 + l)), c),
      le_max_left .., le_max_right .., le_rfl, by rw [abs_of_pos c0, mul_comm]; exact k.le⟩ p)
  obtain ⟨K, K1, K2⟩ := exists_ge_ge (n + 2 * C + 4 + l) ((D + 1) * (k + 1) + 1)
  obtain ⟨M, hM⟩ := hε ((D + 1) * (k + 1))
  have := A0 K
  obtain ⟨D', hD⟩ := (AuxOrderCondition.le (R := fun r : ℝ => r) ((Bounded.self.big.add (.const (A K))).pow (D + 1))).and (.le (.const (1 + |M|)))
  refine ⟨4 * K, D', fun i => ?_⟩
  have main (c) (hc : |c| * s (4 * K) i ≤ 1) : TameLE k (fun p : P => c * (chain p).total (N i) fun B => χ i B * thetaOf (F i) B) (big (R i) ^ D') := fun J J1 => by
    have := two_le_big (R i)
    obtain ⟨S, l, e⟩ : ∃ S, big (R i) + A K ≤ S ∧ S ^ (D + 1) = (big (R i) + A K) ^ (D + 1) * J :=
      ⟨_, le_mul_of_one_le_right (by positivity) (one_le_rpow J1 (z := ((D + 1 : ℕ) : ℝ)⁻¹) (by positivity)), by rw [mul_pow, rpow_inv_natCast_pow (by positivity) (by simp)]⟩
    have S2 : 2 ≤ S := by linarith
    let x : κ := ⟨(i, K, S, c), by dsimp only; linarith, by dsimp only; linarith, K1, hc⟩
    obtain ⟨v, d, near⟩ := H x (S ^ (D + 1)) (by rw [big_eq S2]; exact pow_le S2 ..)
    refine ⟨v, d.mono (by grw [e, (hD (R i) _ le_rfl).1]), near.mono ?_⟩
    have a : ε x ≤ |M| / S ^ ((D + 1) * (k + 1)) := by grw [le_div_iff₀' (by positivity), ← le_abs_self M, ← hM x, big_eq S2, norm_eq_abs, ← le_abs_self]
    have b : S / S ^ K ≤ 1 / S ^ ((D + 1) * (k + 1)) := by grw [← pow_le S2 _ _ K2, pow_succ]; apply le_of_eq; field_simp
    grw [a, b, ← (hD (R i) _ le_rfl).2, show J ≤ S ^ (D + 1) from e ▸ le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith)), pow_mul, pow_succ _ k]
    apply le_of_eq; field_simp
  rcases (h.nonneg (4 * K) i).eq_or_lt' with z | z
  · refine ((DominatedSizeLE.zero (by simp [z])).tameLE k).congr fun p => Eq.symm (of_not_not fun ne => ?_)
    have := (main ((2 * big (R i) ^ D' * majorant p + 1) / (chain p).total (N i) fun B => χ i B * thetaOf (F i) B) (by simp [z])).sizeLE.le p
    rw [div_mul_cancel₀ _ ne] at this; linarith
  · exact (((main (s (4 * K) i)⁻¹ (by simp [abs_of_pos z, z.ne'])).const_mul (s (4 * K) i)).congr fun _ => mul_inv_cancel_left₀ z.ne' _).mono (by rw [abs_of_pos z, mul_comm])
end Grand.Ample.Inner
