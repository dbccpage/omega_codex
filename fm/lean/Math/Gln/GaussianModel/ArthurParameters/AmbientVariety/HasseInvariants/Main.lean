import Gln.GaussianModel.ArthurParameters.AmbientVariety.HasseInvariants.ZipOfDisplay

noncomputable section

namespace ArthurParameters.Ambient.Legs

open RamanujanBound RamanujanBound.Witt Zip

variable (𝔖 : Legs) {S S' : Type} [CommRing S] [Algebra 𝔖.k S] [CommRing S'] [Algebra 𝔖.k S']

def depth : ℕ → ℕ
  | 0 => 0
  | j + 1 => depth j + (𝔖.shape.exists_pow_iso 𝔖.k j (𝔖.F.p ^ depth j * (𝔖.N * (𝔖.F.q - 1)))).choose

variable {𝔖}

namespace Window

variable (x : 𝔖.Window S) {j : ℕ}

def invariant (j : ℕ) : S :=
  x.zip.hasse 𝔖.k j ^ (𝔖.F.p ^ 𝔖.depth (j + 1) * (𝔖.N * (𝔖.F.q - 1))) * x.ratio.1 ^ (𝔖.F.p ^ 𝔖.depth (j + 1) * 𝔖.shape.weight 𝔖.k j)

theorem invariant_map (a : S →ₐ[𝔖.k] S') (j) : (x.map a).invariant j = a (x.invariant j) := by
  simp only [invariant, zip_map, Shape.Point.hasse_map, ratio_map, map_mul, map_pow]; rfl

theorem hasse_pow (z : ∀ i < j, x.invariant i = 0) : ∀ i < j, x.zip.hasse 𝔖.k i ^ (𝔖.F.p ^ 𝔖.depth j * (𝔖.N * (𝔖.F.q - 1))) = 0 := fun i l =>
  pow_eq_zero_of_le (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right 𝔖.F.p_pos (monotone_nat_of_le_succ (f := 𝔖.depth) (fun _ => Nat.le_add_right ..) l)))
    ((x.ratio.isUnit.pow _).mul_left_eq_zero.1 (z i l))

theorem invariant_smul (h : 𝔖.Gauge S) (z : ∀ i < j, x.invariant i = 0) :
    (h • x).invariant j = (Gauge.char h).1 ^ ((𝔖.F.q - 1) * (𝔖.F.p ^ 𝔖.depth (j + 1) * 𝔖.shape.weight 𝔖.k j)) * x.invariant j := by
  have e := (RingHom.sub_mem_ker_iff (frob (𝔖.ι₀ S) (𝔖.depth (j + 1)))).1 <|
    pow_eq_zero_of_le ((Nat.le_add_left ..).trans (Nat.lt_pow_self (n := 𝔖.depth (j + 1)) 𝔖.F.p_prime.one_lt).le)
      ((𝔖.shape.exists_pow_iso 𝔖.k j _).choose_spec S _ _ (x.iso h) (x.hasse_pow z))
  rw [frob_apply, frob_apply] at e
  rw [invariant, invariant, pow_mul (x.zip.hasse ..), e, ratio_smul]; ring

end Window

theorem exists_equations (m : ℕ) : ∀ᶠ N in Filter.atTop, ∀ 𝔖 : Legs, 𝔖.N = N → 𝔖.T.Nonempty → 𝔖.T.card ≤ m →
    ∃ E : 𝔖.Equations, ∀ (S : Type) [CommRing S] [Algebra 𝔖.k S] [IsReduced S] (x : 𝔖.Window S), x.IsNear m → Setup.Short ⟨𝔖, E⟩ x := by
  filter_upwards [Filter.eventually_ge_atTop (2 * (m * m) + m + 3)] with _ big
  rintro 𝔖 rfl ne le
  have dim : 𝔖.shape.dim = 2 * ((𝔖.N - 𝔖.T.card) * 𝔖.T.card) := by 
    simp only [Shape.dim, Fintype.sum_bool, Bool.cond_true, Bool.cond_false, compl_compl]; rw [Finset.card_compl, Fintype.card_fin]; ring
  have := Nat.le_mul_of_pos_right (𝔖.N - 𝔖.T.card) ne.card_pos
  have := Nat.mul_le_mul_right m le
  obtain ⟨c, e⟩ : ∃ c, 𝔖.shape.dim = 2 * (m * m) + 2 + c := Nat.exists_eq_add_of_le (by omega)
  have q := Nat.sub_pos_of_lt 𝔖.F.one_lt_q
  refine ⟨{
    r := 2 * (m * m) + 2, c
    card_dir := by rw [← e, dim]; simp [two_mul]
    two_le := by omega
    weight j := (𝔖.F.q - 1) * (𝔖.F.p ^ 𝔖.depth (j + 1) * 𝔖.shape.weight 𝔖.k j)
    weight_pos j := mul_pos q (mul_pos (pow_pos 𝔖.F.p_pos _) (Shape.weight_pos ..))
    eqn := Window.invariant
    eqn_map a x := x.invariant_map a
    eqn_smul h x j := Ideal.Quotient.eq.1 ?_
    exists_ne x := ?_
    exists_turn := ?_ }, fun S _ _ _ x h j l => ?_⟩
  · let a := Ideal.Quotient.mkₐ 𝔖.k (.span (x.invariant '' Set.Iio j))
    have := (x.map a).invariant_smul (Gauge.map a h) fun i l =>
      (x.invariant_map a i).trans (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨i, l, rfl⟩))
    rwa [← Window.map_smul, Window.invariant_map, Window.invariant_map, Gauge.char_map] at this
  · by_contra! z
    obtain ⟨_, -, _, -, l⟩ := (Shape.below_iff (𝔗 := 𝔖.shape) 𝔖.k (j := 𝔖.shape.dim + 1)).2 fun i l =>
      eq_zero_of_pow_eq_zero (x.hasse_pow (fun i l => z i (by omega)) i l)
    omega
  · refine (𝔖.shape.exists_pow_turn 𝔖.k rfl (c := c) (by change _ + 𝔖.T.card ≤ 𝔖.N; omega)
      (𝔖.F.p ^ 𝔖.depth c * (𝔖.N * (𝔖.F.q - 1)))).imp fun n k S _ _ x z b i u j v =>
      pow_eq_zero_of_le (Nat.lt_pow_self 𝔖.F.p_prime.one_lt).le ?_
    suffices x.turn b x.back = x.zip.turn b from this ▸ k S x.zip (x.hasse_pow z) b i u j v
    have : x.back = x.zip.back := by
      simp only [Window.back, Matrix.map_mul, show (wt (𝔖.ι₀ S) 𝔖.T).map res = proj S 𝔖.Tᶜ by simp [wt, proj, apply_ite res]]; rfl
    rw [Window.turn, Shape.Point.turn, this]; congr! 3 with M
    have := 𝔖.four_le
    ext; simp only [Matrix.map_apply, frob_apply, ← pow_mul, ← pow_add, Bool.cond_true, Bool.cond_false]; congr 2; omega
  · change j < c at l
    change x.invariant j = 0
    simp [Window.invariant, h.hasse (j := j) (by omega), q.ne', show 𝔖.N ≠ 0 by omega]

end ArthurParameters.Ambient.Legs
