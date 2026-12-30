import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Polarisation.ConvexDifference

noncomputable section

namespace FormsAsCovers.Infinity.Polar

open Grand.Limit hiding Tame
open Filter Topology Set Real
open Norm (Size by₁)
open scoped ComplexConjugate Matrix

variable {n : ℕ} {x : Point n} {P : Type} [Divisors P] {R K : ℝ} {i : Fin n}

theorem convex_divisor_aux_of_bounded (f : ℝ → ℝ) (h : Grand.Limit.Bounded (fun R : ℝ => R) f := by bounded) : ∀ᶠ C : ℕ in atTop, ∀ R ≥ 2, f R ≤ R ^ C :=
  let ⟨C, h⟩ := pol f h; (eventually_ge_atTop C).mono fun _ l R b => (h R b).trans (pow_le_pow_right₀ (by linarith) l)

structure Natural (K : ℝ) (i : Fin n) (x : Point n) : Prop where
  top : ‖x.2.1 i‖ = ‖x.2.1‖
  row : ‖x.1 i‖ ≤ K * ‖x.2.1‖
  rest (j) : ‖x.1 j - (x.2.1 j / x.2.1 i) • x.1 i‖ ≤ K
  le : ‖x.2.2‖ ≤ K
  ge : 1 ≤ K * ‖x.2.2‖
  apart (t : Vec n) (B : ℝ) : ‖x.2.2 ⬝ᵥ t‖ ≤ B → ‖x.1 i ⬝ᵥ t‖ ≤ B * ‖x.2.1‖ → (∀ j, ‖(x.1 j - (x.2.1 j / x.2.1 i) • x.1 i) ⬝ᵥ t‖ ≤ B) → ‖t‖ ≤ K * B

theorem Natural.mono (h : Natural K i x) (l : K ≤ R) : Natural R i x :=
  ⟨h.1, h.2.trans (by gcongr), fun j => (h.3 j).trans l, h.4.trans l, h.5.trans (by gcongr),
    fun t B a b c => (h.6 t B a b c).trans (mul_le_mul_of_nonneg_right l ((norm_nonneg _).trans a))⟩

theorem Natural.centre {a : Fin n × Fin n} (h : Natural K a.1 x) (top : ‖x.2.2 a.2‖ = ‖x.2.2‖) {ρ m : ℝ} (ρ1 : 1 ≤ ρ) (big : 16 * ρ ≤ K) (m0 : 0 < m)
    (lo : 2⁻¹ ≤ m * ‖x.2.1‖) (up : m * ‖x.2.1‖ ≤ 1) : Centre (K ^ 3) ρ a (natural (K ^ 2) m a (invar x)) := by
  have K2 : 2 ≤ K := by linarith
  have K3 : 2 * K ≤ K ^ 3 := by rw [pow_succ]; gcongr; nlinarith
  have ne : x.2.1 a.1 ≠ 0 := fun z => by norm_num [← h.top, z] at lo
  obtain ⟨c, one, e⟩ := natural_invar (h := K ^ 2) (m := m) (a := a) (mul_ne_zero ne fun z => absurd h.ge (by simp [← top, z]))
  have s : ‖c * m * x.2.1 a.1‖ = m * ‖x.2.1‖ := by simp [one, h.top, m0.le]
  have q : ‖fun j => x.2.1 j / x.2.1 a.1‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
    rw [norm_div, h.top]; exact div_le_one_of_le₀ (norm_le_pi_norm ..) (norm_nonneg _)
  have W (j) : (raw (K ^ 2) m a.1 c x).2.1 j = K ^ 2 • (x.1 j - (x.2.1 j / x.2.1 a.1) • x.1 a.1) := by ext; simp [raw]
  rw [e]
  refine ⟨div_self ne, by simp [W, ne], max_le ?_ (max_le ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_) (max_le (q.trans (by linarith)) ?_)), q, ?_, ?_,
    fun v => ?_⟩
  · simp only [raw]; grw [norm_smul_of_nonneg m0.le, h.row, mul_left_comm, up]; linarith
  · grw [W, norm_smul_of_nonneg (sq_nonneg K), h.rest]; linarith
  · simp only [raw]; grw [norm_smul, s, up, h.le]; linarith
  · simp only [raw, Pi.smul_apply]; grw [norm_smul, s, ← lo, top, ← K3]; linarith [h.ge]
  · simp only [raw, Pi.smul_apply, norm_smul, top, le_refl]
  have b₁ := norm_fst_le ((raw (K ^ 2) m a.1 c x).2.2.2 ⬝ᵥ v, (raw (K ^ 2) m a.1 c x).1 ⬝ᵥ v)
  have b₂ := norm_snd_le ((raw (K ^ 2) m a.1 c x).2.2.2 ⬝ᵥ v, (raw (K ^ 2) m a.1 c x).1 ⬝ᵥ v)
  have b₃ := norm_le_pi_norm (side (raw (K ^ 2) m a.1 c x) v 0)
  have A0 := (norm_nonneg _).trans b₁; have B0 := (norm_nonneg _).trans (b₃ a.1)
  generalize ‖((raw (K ^ 2) m a.1 c x).2.2.2 ⬝ᵥ v, (raw (K ^ 2) m a.1 c x).1 ⬝ᵥ v)‖ = A at b₁ b₂ A0
  generalize ‖side (raw (K ^ 2) m a.1 c x) v 0‖ = B at b₃ B0
  simp only [side, W, zero_mul, add_zero, smul_dotProduct (K ^ 2), norm_smul_of_nonneg (sq_nonneg K)] at b₃
  simp only [raw, smul_dotProduct, norm_smul, s, norm_of_nonneg m0.le] at b₁ b₂
  have B' : 0 ≤ B / K ^ 2 := by positivity
  refine (h.apart v (2 * A + B / K ^ 2) (by grw [← b₁, ← lo]; linarith) ?_ fun j => le_add_of_nonneg_of_le (by linarith) ((le_div_iff₀' (by positivity)).2 (b₃ j))).trans ?_
  · grw [← B', ← b₂]; linarith [mul_le_mul_of_nonneg_right lo (norm_nonneg (x.1 a.1 ⬝ᵥ v))]
  grw [big, ← K3]; exact le_of_eq (by field_simp)

theorem Within.near (w : Within R x) (R0 : 0 < R) : ∀ᶠ y in 𝓝 x, Within (2 * R) y := by
  filter_upwards [(continuous_norm.tendsto x).eventually_le_const (u := 2 * R) (by linarith [w.le]),
    (Continuous.tendsto (f := fun y : Point n => R * (n * ‖x.1 - y.1‖)) (by fun_prop) x).eventually_le_const (u := 2⁻¹) (by simp),
    (Continuous.tendsto (f := fun y : Point n => 2 * R * ‖y.2.1‖) (by fun_prop) x).eventually_const_le (u := 1) (by linarith [w.dir])] with y a b c
  refine ⟨a, fun v => ?_, c⟩
  have l : ‖.of x.1 *ᵥ v - .of y.1 *ᵥ v‖ ≤ n * (‖x.1 - y.1‖ * ‖v‖) := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
    le_of_eq_of_le (by simp [Matrix.mulVec]) ((norm_dot_le ((x.1 - y.1) i) v).trans (by grw [norm_le_pi_norm (x.1 - y.1) i]))
  have := w.inv v
  grw [norm_le_insert' (.of x.1 *ᵥ v) (.of y.1 *ᵥ v), l] at this
  linarith [mul_le_mul_of_nonneg_right b (norm_nonneg v)]

theorem continuous_det : Continuous (detAt (n := n)) := Continuous.matrix_det (A := fun x : Point n => .of x.1) continuous_fst

theorem continuousAt_y (ne : detAt x ≠ 0) : ContinuousAt yAt x :=
  .div (Continuous.dotProduct (by fun_prop) (.matrix_mulVec (Continuous.matrix_adjugate (A := fun x : Point n => .of x.1) continuous_fst) (by fun_prop))).continuousAt
    continuous_det.continuousAt ne

theorem size_mono {S : Set (Idx n → ℂ)} {k w a b} (h : Size S k w a) (l : a ≤ b) : Size S k w b := by simpa using h.add .zero (by simpa)

namespace Labels

variable (L : Labels n P)

def Sees (H : P → ℝ) (x : Point n) (i : Fin n) (B : ℝ) : Prop := ∃ w > 0, w ≤ B ∧ ∃ X : Bool × Fin n × Option (Fin n × Bool) → Point n → ℝ,
  (∀ j, L.Squares H x w (X j)) ∧ ∀ u v M, u.1 i = 0 → v.1 i = 0 → Bounds X x u v M → ‖u‖ ≤ 2 * M

variable [NeZero n]

set_option maxHeartbeats 800000 in
theorem exists_local : ∃ y₀ > 0, ∃ C : ℕ, ∀ a (E : ℕ), ∃ ρ ≥ 1, ∀ᶠ X : ℝ in atTop, (∃ N : ℕ, X = N) → ∀ {y h m}, Centre X ρ a y → 1 ≤ h → h ≤ X → 0 < m → m ≤ 1 →
    X ^ C ≤ h / m → h / m ≤ X ^ E → ∃ H, IsConvex H ∧ SizeLE H (X ^ C) ∧ ∀ x, ‖natural h m a (invar x) - y‖ ≤ (X ^ C)⁻¹ →
      (∀ᶠ v in 𝓝 (invar x), ∀ x, invar x = v → Usable y₀ (X ^ E) a v) → 2⁻¹ ≤ m * ‖x.2.1 a.1‖ → m * ‖x.2.1 a.1‖ ≤ 1 → L.Sees H x a.1 (X ^ C * (h / m)) := by
  classical
  obtain ⟨y₀, y0, Cp, pair⟩ := L.exists_pair
  obtain ⟨c, region⟩ := exists_region n
  obtain ⟨κ, L₀, sees⟩ := exists_sees n
  obtain ⟨_, split⟩ := exists_split n
  obtain ⟨k, hb⟩ := exists_ball n
  obtain ⟨Cc, cells⟩ := L.exists_cells
  obtain ⟨A, A0, square⟩ := L.exists_square
  obtain ⟨d, hd⟩ : ∃ d, ∀ s, d = 3 + κ s + κ (!s) := ⟨3 + κ true + κ false, by simp; omega⟩
  obtain ⟨C, h₁, h₂, h₃, h₄⟩ := ((convex_divisor_aux_of_bounded fun X => (X ^ (c + 1)) ^ L₀).and ((convex_divisor_aux_of_bounded fun X => (X ^ (c + 1)) ^ d).and ((convex_divisor_aux_of_bounded fun X => 2 * ((X ^ (c + 1)) ^ d) ^ (k + 2)).and
    (convex_divisor_aux_of_bounded fun X => Fintype.card (Bool × Fin n × Option (Fin n × Bool)) * ((2 * (X ^ (c + 1)) ^ d) ^ Cc *
      (A * (((X ^ (c + 1)) ^ d) ^ Cp + 2 * (((X ^ (c + 1)) ^ d) ^ (k + 2)) ^ 2))))))).exists
  refine ⟨y₀, y0, C, fun a E => ?_⟩
  obtain ⟨ρ, ρ1, pair⟩ := ((eventually_ge_atTop 1).and (eventually_all.2 fun o => pair a E (bump_tilted (affine o).1 (affine o).2))).exists
  refine ⟨ρ, ρ1, ?_⟩
  filter_upwards [eventually_all.2 pair, region ρ ρ1, eventually_ge_atTop 6,
    (tendsto_pow_atTop (α := ℝ) (n := c + 1) (by simp)).eventually (sees.and (split.and (eventually_basic n 3)))] with X pair region X6 ⟨sees, split, sm⟩ ⟨N, eN⟩
  intro y h m centre h1 hX m0 m1 lo up
  have X2 : 2 ≤ X := by linarith
  have XR : X ≤ X ^ (c + 1) := le_self_pow₀ (by linarith) (by simp)
  obtain ⟨N, eN⟩ : ∃ N : ℕ, X ^ (c + 1) = N := ⟨N ^ (c + 1), by simp [eN]⟩
  replace h₁ := h₁ X X2; replace h₂ := h₂ X X2; replace h₃ := h₃ X X2; replace h₄ := h₄ X X2
  generalize X ^ (c + 1) = R at *
  obtain ⟨M, eM⟩ : ∃ M : ℕ, R ^ d = M := ⟨N ^ d, by simp [eN]⟩
  rw [eM] at h₂ h₃ h₄
  have R1 : 1 ≤ R := by linarith
  have big (s) : R ^ 3 * R ^ κ s ≤ M := by rw [← eM, ← pow_add, hd s]; exact pow_le_pow_right₀ R1 (by simp)
  have RM : 4 * R ^ 2 ≤ M := le_trans (by rw [pow_succ' R 2]; gcongr; linarith) ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ R1)).trans (big true))
  have RM' : 4 * R ≤ M := by nlinarith only [RM, R1]
  have M1 : (1 : ℝ) ≤ M := by linarith
  have z : 2 * M ≠ 0 := by have := Nat.one_le_cast.1 M1; omega
  obtain ⟨χ, reg⟩ := region centre (l := h / m) (by linarith)
  have good : Good _ (h / m) 1 R := { reg.good with side := fun u m v η b => reg.good.side u m v η (b.trans ρ1) }
  have l1 := good.one; have eT := (exp_log (x := R) (by linarith)).le
  have off (s i) := offset_of (X6.trans XR) (one_le_pow₀ (n := κ s) R1) (norm_tilt a.2 i) (reg.large i)
  let e (j : Bool × Fin n × _) := early (signOf χ) (basic j.2.2) (h / m) ((R ^ 2 * R ^ κ j.1)⁻¹ • tilt a.2 j.2.1) (log R)
  have le (j) {u} (mem : ‖u - y‖ < R⁻¹ / 2) : |e j u| ≤ 2 * ((M : ℝ) ^ (k + 2)) ^ 2 / (h / m) ^ 2 := by
    have RM : R ≤ M := by linarith
    refine ((reg_before good.1 (fun τ b => (hb (sm j.2.2) (good.mono RM) ((exp_le_exp.2 b).trans (eT.trans RM)) (off ..).le (abs_signOf χ)
      (.inr (.inr ((off j.1 j.2.1).mono (big _))))).1) fun _ => measurable_ball (sm _).bump _).1.le u
      (mem_ball_iff_norm.2 (mem.trans (half_lt_self (by positivity))))).trans ?_
    grw [eT, ← le_self_pow₀ (one_le_pow₀ (n := k + 2) M1) two_ne_zero, ← one_le_two (α := ℝ), RM, RM]; exact le_of_eq (by ring)
  choose H cH sH all using fun j => cells (2 * M) (by linarith) (A * (M ^ Cp + 2 * (M ^ (k + 2)) ^ 2)) (by positivity) _
    (fun O H => ∀ u, ‖u - y‖ < R⁻¹ / 2 → ∃ v, IsConvex v ∧ ∀ p x, O p x → ‖natural h m a (invar x) - y‖ < R⁻¹ / 2 → Usable y₀ (X ^ E) a (invar x) →
      v p = H p - L.z p * ((e j (natural h m a (invar x)) - e j u) ^ 2 / (2 * (2 * ((M : ℝ) ^ (k + 2)) ^ 2 / (h / m) ^ 2)))) z (by simp) fun ν => by
    have eq : (M : ℝ)⁻¹ • atomVec (N ^ (κ (!j.1) + 1) • (Pi.single j.2.1 1 + Pi.single a.2 2)) = (R ^ 2 * R ^ κ j.1)⁻¹ • tilt a.2 j.2.1 := by
      rw [← Unit.atomHom_apply, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_pow, ← eN, ← eM, hd j.1]; congr 1
      · field_simp; ring
      ext; simp [atomVec, tilt, Pi.single_apply, apply_ite GaussianInt.toComplex, map_ofNat]
    obtain ⟨W, pair⟩ := pair j.2.2 ν reg XR RM (by linarith) h1 (by linarith) m0 m1 up (eq ▸ (off ..).mono ((big _).trans (by linarith)))
    rw [eq] at pair
    obtain ⟨V, c₁, s₁, e₁⟩ := pair 1 (by simp)
    obtain ⟨V', c₂, s₂, e₂⟩ := pair (-1) (by simp)
    have l : (M : ℝ) ^ Cp ≤ M ^ Cp + 2 * (M ^ (k + 2)) ^ 2 := le_add_of_nonneg_right (by positivity)
    exact (square (μ := 2 * ((M : ℝ) ^ (k + 2)) ^ 2 / (h / m) ^ 2) c₁ c₂ (s₁.mono l) (s₂.mono l) (by positivity)
      (le_add_of_nonneg_of_le (by positivity) (div_le_self (by positivity) (one_le_pow₀ l1)))).imp fun G g => ⟨g.1, g.2.1, fun u b =>
      (g.2.2 _ (le j b)).imp fun v q => ⟨q.1, fun p x on b use => q.2 p (W p x) _ on.pos (le j b) (by rw [e₁ p x on b use, one_mul])
        (by rw [e₂ p x on b use, neg_one_mul, mul_neg]; rfl)⟩⟩
  refine ⟨_, convex_sum (s := .univ) fun j _ => cH j, (SizeLE.sum fun j _ => sH j).mono (by rw [Finset.sum_const, nsmul_eq_mul]; exact h₄), fun x near use p₁ p₂ => ?_⟩
  have near : ‖natural h m a (invar x) - y‖ < R⁻¹ / 2 := near.trans_lt (by rw [div_eq_mul_inv, ← mul_inv]; gcongr; linarith)
  have mem := mem_ball_iff_norm.2 (near.trans (half_lt_self (by positivity)))
  have ne {x} (u : Usable y₀ (X ^ E) a (invar x)) : outerProductEntry x a ≠ 0 := invar_pos.1 (lt_of_lt_of_le (by positivity) u.1)
  have ux := ne (use.self_of_nhds x rfl); have px := left_ne_zero_of_mul ux
  obtain ⟨u, one, eq⟩ := natural_invar (h := h) (m := m) ux
  have rot {u} (one : ‖u‖ = 1) (t o x) : scaled χ (h / m) (log R) t o (raw h m a.1 u x) = scaled χ (h / m) (log R) t o (raw h m a.1 1 x) := by
    simpa only [Norm.rescale_one] using scaled_coords_rescale (h := h) (m := m) (i := a.1) (x := x) (c := 1) (d := 1) one (by simp) χ (h / m) (log R) t o
  have smooth (s i o) := (split χ o ⟨good, log_nonneg R1, _, off s i⟩ eT (eq ▸ mem)).1
  have cont : ContinuousAt (natural h m a) (invar x) := by
    have : Continuous (homog a) := by unfold homog; fun_prop
    have := (sqrt_pos.2 (invar_pos.2 ux)).ne'
    unfold natural; fun_prop (disch := assumption)
  refine ⟨2 * M ^ (k + 2) * (h / m), by positivity, by gcongr,
    fun j x => scaled χ (h / m) (log R) ((R ^ 2 * R ^ κ j.1)⁻¹ • tilt a.2 j.2.1) j.2.2 (raw h m a.1 u x), fun j =>
    ⟨fun c d q x => (scaled_coords_rescale one q ..).trans (rot one ..).symm,
      ContDiffAt.comp (f := raw h m a.1 u) x (smooth j.1 j.2.1 j.2.2) (by unfold raw; simp only [div_eq_mul_inv]; fun_prop (disch := exact px)),
      _, z, _, use.and ((cont.sub_const y).norm.eventually_lt_const near), fun ν => ?_⟩, fun b c B b0 c0 l => ?_⟩
  · obtain ⟨H', above, q⟩ := all j ν
    obtain ⟨v, cv, ev⟩ := q _ near
    refine ⟨_, (cv.add above).add (convex_sum (s := Finset.univ.erase j) fun j _ => cH j), fun p x' on ⟨use, near⟩ => ?_⟩
    obtain ⟨u', one', eq'⟩ := natural_invar (h := h) (m := m) (ne (use x' rfl))
    simp only [(rot one _ _ x').trans (rot one' ..).symm, ← eq, ← eq']
    rw [ev p x' on near (use x' rfl), Finset.sum_erase_eq_sub (Finset.mem_univ j)]; simp only [scaled, e]; field_simp; ring
  have der (s i o) {b c} := fderiv_natural_coordinates (u := b) (v := c) ((smooth s i o).differentiableAt two_ne_zero) px (by linarith) m0.ne' (norm_ne_zero_iff.1 (one ▸ one_ne_zero))
  have key := sees (k := χ) (M := B) (i := a.1) (a := ((h / (m * x.2.1 a.1)) • b.1, (u * (m * x.2.1 a.1)) • b.2))
    (b := ((h / (u * (m * x.2.1 a.1))) • c.1, (m * x.2.1 a.1) • c.2)) good (log_nonneg R1) eT (h₁.trans lo) reg.large (eq ▸ mem) (reg.le _ (eq ▸ mem))
    (div_self px) (by simp [b0]) (by simp [c0]) fun s i o w w1 => by
      have u0 : u ≠ 0 := norm_ne_zero_iff.1 (one ▸ one_ne_zero)
      have l₁ := (l (s, i, o) w w1).1; have l₂ := (l (s, i, o) (w * u) (by simp [w1, one])).2
      rw [der s i o (by simp [b0, c0]) (by simp [b0, c0])] at l₁ l₂
      refine ⟨le_of_eq_of_le ?_ l₁, le_of_eq_of_le ?_ l₂⟩ <;> congr 3 <;> ext <;> simp [← Complex.inv_eq_conj one] <;> field_simp
  have b₁ := ((norm_fst_le _).trans (norm_fst_le _)).trans key; have b₂ := ((norm_snd_le _).trans (norm_fst_le _)).trans key
  simp only [norm_smul, norm_div, norm_mul, one, Complex.norm_real, norm_of_nonneg m0.le, norm_of_nonneg (zero_le_one.trans h1)] at b₁ b₂
  grw [← p₁] at b₂; grw [← (one_le_div (by linarith)).2 (p₂.trans h1)] at b₁
  exact max_le (by linarith [norm_nonneg b.1]) (by linarith)

end Labels

end FormsAsCovers.Infinity.Polar
