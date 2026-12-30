import Gln.GaussianModel.FiniteCovers.CostFunction.TestFunctions.Sums
import Gln.GaussianModel.FiniteCovers.CostFunction.TestFunctions.GeneralInductionStep
import Gln.GaussianModel.FiniteCovers.CostFunction.Boxes.Main
import Gln.GaussianModel.FiniteCovers.Entropy.FlagCalculus.GaussianFlagLines

noncomputable section
namespace FiniteCoverTheory.Cost.Tests
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Set Filter Function Plane.Band Entropy

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} {G : Gauss P.c.C} {T : Target P} {Ω A X I α β κ : Type}
  {a E Q N : ℕ} {R x y c W : ℝ} {z z' : Z}

theorem chi_ne (h : z ∈ T.H) : T.χ z ≠ 0 := fun e => (Real.exp_pos _).ne (by simpa [e, Flow.exp] using T.norm h)

theorem mem_zone (h : T.B.ψ z ≠ 0) (l : 1 ≤ R) : z ∈ T.zone R :=
  have ⟨m, a, b⟩ := targetProfileOn_ne_zero.1 h; ⟨m, abs_le.2 ⟨by linarith, by linarith⟩⟩

theorem norm_chi_le (h : z ∈ T.zone R) : ‖T.χ z‖ ≤ Real.exp (R / 2) ∧ ‖(T.χ z)⁻¹‖ ≤ Real.exp (R / 2) := by
  have : ‖T.χ z‖ = Real.exp (Z.pos z / 2) := by rw [Real.exp_half, ← Flow.exp, ← T.norm h.1, Real.sqrt_sq (norm_nonneg _)]
  rw [norm_inv, this, ← Real.exp_neg]; constructor <;> refine Real.exp_le_exp.2 ?_ <;> linarith [abs_le.1 h.2]

theorem norm_ratio_le (h : z ∈ T.zone R) (k : z' ∈ T.zone R) : ‖T.χ z / T.χ z'‖ ≤ Real.exp R :=
  (norm_mul_le_of_le (norm_chi_le h).1 (norm_chi_le k).2).trans_eq (by simp [← Real.exp_add])

variable (T a) in
theorem exists_rounds [Linear Z] (e : ℤ) : ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∃ A : Z → Arr a, Fine n (C * n) A ∧ ∀ z ∈ T.zone n, Rounds (2 ^ n) (A z) (T.χ z ^ e) := by
  let σ : T.H.toSubgroup →* Arr a := ⟨⟨fun z => monom (T.χ z ^ e), by simp [show T.χ 1 = 1 by simpa using T.real 0]⟩,
    fun x y => by simp [T.mul y.1 x.2, mul_zpow, monom_mul]⟩
  have : Continuous fun z : T.H.toSubgroup => T.χ z ^ e := (T.continuous.comp continuous_subtype_val).zpow₀ _ fun z => .inl (chi_ne z.2)
  obtain ⟨B, B1, _, lip⟩ := Linear.lipschitz_on T.H.isOpen σ (continuous_pi fun _ => (this.pow _).mul (this.star.pow _))
  obtain ⟨r, rp, ball⟩ := Metric.isOpen_iff.1 T.H.isOpen 1 (one_mem _)
  obtain ⟨K, k⟩ := exists_pow_lt_of_lt_one (lt_min rp (by positivity : 0 < (32 * B * Real.exp (2 * B))⁻¹)) (by norm_num : (2⁻¹ : ℝ) < 1)
  rw [lt_min_iff] at k
  obtain ⟨C, h⟩ := exists_centres Z
  refine ⟨K + 1 + C, fun n n1 => ?_⟩
  have n1' : (1 : ℝ) ≤ n := by exact_mod_cast n1
  obtain ⟨c, f, h⟩ := h n (K * n)
  refine ⟨fun z => monom (T.χ (c z) ^ e), (f.comp fun z => monom (T.χ z ^ e)).mono le_rfl (by push_cast; nlinarith [C.cast_nonneg (α := ℝ)]), fun z m => ?_⟩
  have h := h z m.2
  have m' : c z ∈ T.H := by
    have : z⁻¹ * c z ∈ T.H := ball (by
      rw [Metric.mem_ball, ← dist_mul_left z]
      simpa using (h.trans (pow_le_pow_of_le_one (by simp) (by norm_num) (Nat.le_mul_of_pos_right _ n1))).trans_lt k.1)
    simpa using mul_mem m.1 this
  have := ((Z.abs_pos_sub_le _ _).trans h).trans (pow_le_one₀ (by simp) (by norm_num))
  refine (lip (2 * n) ⟨_, m'⟩ ⟨z, m.1⟩ (by linarith [abs_sub_abs_le_abs_sub (Z.pos (c z)) (Z.pos z), m.2]) (by linarith [m.2])).trans ?_
  calc _ ≤ (4 * B) ^ n / 4 * Real.exp (2 * B) ^ n * (32 * B * Real.exp (2 * B))⁻¹ ^ n := by
        gcongr ?_ * ?_ * ?_
        exacts [by linarith [le_self_pow₀ (by linarith : 1 ≤ 4 * B) (by omega : n ≠ 0)], by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by linarith),
          h.trans (by rw [pow_mul]; gcongr; exact k.2.le)]
    _ = _ := by rw [← pow_mul, mul_comm n, pow_mul, inv_pow, show (32 : ℝ) = 4 * 2 ^ 3 by norm_num]; simp only [mul_pow]; field_simp

variable (T a R y Q E) in
structure Grid where
  A : Z → Arr a
  fine : Fine R y A
  rounds : ∀ z ∈ T.zone R, Rounds E (A z) (T.χ z)
  two_le : 2 ≤ R
  le_Q : 50 * (Real.exp R ^ (2 * a)) ^ 2 ≤ Q
  le_E : 4 * Q ≤ E

namespace Grid
variable (g : Grid T a E Q R y)
include g

theorem one_le : 1 ≤ Real.exp R := Real.one_le_exp (by linarith [g.two_le])
theorem mem (h : T.B.ψ z ≠ 0) : z ∈ T.zone R := mem_zone h (by linarith [g.two_le])
theorem le_Q' : 50 * Real.exp R ^ (2 * a) ≤ Q := by nlinarith [g.le_Q, one_le_pow₀ g.one_le (n := 2 * a)]

theorem big : (50 : ℝ) ≤ Q ∧ (4 * Q : ℝ) ≤ E := ⟨by linarith [g.le_Q', one_le_pow₀ g.one_le (n := 2 * a)], by exact_mod_cast g.le_E⟩

theorem mild (h : z ∈ T.zone R) : Mild a (T.χ z) Q := by
  have l : Real.exp (R / 2) ≤ Real.exp R := Real.exp_le_exp.2 (by linarith [g.two_le])
  refine ⟨chi_ne h.1, (norm_monom_le ((norm_chi_le h).1.trans l) g.one_le).trans ?_, (norm_monom_le ((norm_chi_le h).2.trans l) g.one_le).trans ?_⟩ <;>
    linarith [g.le_Q']

theorem norm_le (h : z ∈ T.zone R) : 16 * ‖g.A z‖ + 12 ≤ Q := by
  have : ‖g.A z - monom (T.χ z)‖ ≤ 1 := le_trans (g.rounds z h) (inv_le_one_of_one_le₀ (by
    linarith [one_le_pow₀ (by linarith [g.big] : (1 : ℝ) ≤ E) (n := 3)]))
  linarith [norm_sub_norm_le (g.A z) (monom (T.χ z)), (g.mild h).le, g.big]

variable [NeZero E] [Fintype I] [DecidableEq I]

theorem gap_le (w : 1 ≤ W) (h : z ∈ T.zone R) (k : z' ∈ T.zone R) {π : GaussianInt} (e : T.χ z' = T.χ z * π) :
    gap (fun s : DigitLevelRegister I a E => box (g.A z) W E s.vec) (fun s => box (g.A z') W E s.vec) ≤ 8 * carry I (Coord a) Q := by
  have K := one_le_pow₀ g.one_le (n := 2 * a)
  have main {z z'} (h : z ∈ T.zone R) (k : z' ∈ T.zone R) {p : ℕ} {π : GaussianInt} (o : 0 < p) (l : p ≤ Real.exp R ^ 2) (e : p * (T.χ z' / T.χ z) = π) :=
    given_box (ω := DigitLevelRegister.vec (I := I)) (B := Q) (A' := g.A z') DigitLevelRegister.norm_le (g.rounds z h) w (by linarith [g.big])
      (by rw [div_mul_cancel₀ _ (chi_ne h.1)]; exact g.rounds z' k) (pow_pos o (2 * a)) (by push_cast; exact smul_monom_mem e) (ρ := T.χ z' / T.χ z)
      (by push_cast; grw [l, pow_right_comm]; nlinarith [g.le_Q]) (by grw [norm_monom_le (norm_ratio_le k h) g.one_le]; linarith [g.le_Q'])
  have r : T.χ z' / T.χ z = π := by rw [e, mul_div_cancel_left₀ _ (chi_ne h.1)]
  have ne : (π : ℂ) ≠ 0 := right_ne_zero_of_mul (e ▸ chi_ne k.1)
  have n : (π.norm.natAbs : ℝ) = ‖(π : ℂ)‖ ^ 2 := by simp [Complex.sq_norm]
  have a := main h k (p := 1) (π := π) one_pos (by simpa using one_le_pow₀ g.one_le (n := 2)) (by simp [r])
  have b := main k h (p := π.norm.natAbs) (π := star π) (by rw [← Nat.cast_pos (α := ℝ), n]; positivity) (by grw [n, ← r, norm_ratio_le k h]) (by
    rw [← inv_div, r, ← Complex.ofReal_natCast, n, GaussianInt.toComplex_star, Complex.ofReal_pow, ← Complex.conj_mul', mul_inv_cancel_right₀ ne])
  unfold gap; linarith

variable (I) in
theorem exists_errors : ∃ (v : Z → DigitLevelRegister I a E → I → Coord a → ℤ) (r : Z → ℕ → DigitLevelRegister I a E → I → Coord a → ZMod E), Fine R y v ∧ Fine R y r ∧
    ∀ z ∈ T.zone R, IsError Q DigitLevelRegister.vec (T.χ z) (v z) (r z) := by
  choose v r h using exists_isError (ω := DigitLevelRegister.vec (I := I) (a := a) (E := E)) DigitLevelRegister.norm_le (by exact_mod_cast (by linarith [g.big] : (0 : ℝ) < Q)) g.le_E
  exact ⟨_, _, g.fine.comp v, g.fine.comp r, fun z m => h _ _ (g.rounds z m)⟩

omit [NeZero E] in
theorem pow_mem {p : Nat.Primes} (l : p ≤ Real.exp R) : p.1 ^ (2 * a) ∈ Finset.Icc 1 Q :=
  Finset.mem_Icc.2 ⟨pow_pos p.2.pos _, (Nat.cast_le (α := ℝ)).1 (by push_cast; grw [l]; linarith [g.le_Q', g.big])⟩

theorem given_le {v r} (e : IsError (E := E) Q (DigitLevelRegister.vec (I := I) (a := a) (E := E)) (T.χ z) v r) (h : z ∈ T.zone R) (m : z' ∈ T.zone R) {p : Nat.Primes}
    (l : p ≤ Real.exp R) {π : GaussianInt} (c : p * T.χ z = T.χ z' * π) {k : DigitLevelRegister I a E → α}
    (per : ∀ s s', k s = k s' → ∀ i, ∃ l ∈ lattice a, ‖monom (T.χ z') * (s.vec i - s'.vec i) - l‖ ≤ 3 / E ^ 2) :
    given (r (p.1 ^ (2 * a))) k ≤ Fintype.card I * (Fintype.card (Coord a) * (100 * Q ^ 3 / √E)) := e.given_le (g.pow_mem l) fun s s' x i => by
  have K := one_le_pow₀ g.one_le (n := 2 * a)
  obtain ⟨y, mem, n⟩ := err_periodic (q := p.1 ^ (2 * a)) (ρ := T.χ z / T.χ z')
    (by push_cast; exact smul_monom_mem (π := π) (by rw [← mul_div_assoc, c, mul_div_cancel_left₀ _ (chi_ne m.1)])) (per s s' x i)
  rw [div_mul_cancel₀ _ (chi_ne m.1)] at n
  refine ⟨y, mem, n.trans ?_⟩
  push_cast; grw [l, norm_monom_le (norm_ratio_le h m) g.one_le]; simp only [← mul_div_assoc]; gcongr; nlinarith [g.le_Q]

end Grid

variable [Fact (G.sites ⊆ P.sitesᶜ)]

def Forgets [Fintype A] [Fintype X] {B : P.Band} (M : Model G (A × X)) (hi : X → α) (Y : B.BandFlag) (K : ℝ) : Prop :=
  ∀ (h : Perms Z (A × X)), (∀ z s, (h.1 z s).1 = s.1) → ∀ η ≥ 0, (∀ z, 2 * gap (fun s => hi ((h.1 z).symm s).2) (hi ·.2) ≤ η ^ 8) → moves (M.gates h) Y ≤ K * η

variable [Linear Z] {Y : T.B.BandFlag}

theorem uses_box {M : Model G Ω} {k : Z → Ω → α} (h : T.Imitates x R (fun z => c • M.neg (k z)) Y) : M.Uses Y := fun g s =>
  dist_le_zero.1 ((h.moves_le le_rfl fun z _ _ _ => by simp [aut_smul, (s z).neg]).trans_eq (mul_zero _))

theorem leaks_box [Fintype Ω] [Nonempty Ω] {M : Model G Ω} {k : Z → Ω → α} {r : Nat.Primes → Z → Ω → κ} (h : T.Imitates x R (fun z => c • M.neg (k z)) Y) (o : 0 ≤ c)
    (e : ∀ p ∈ T.primes x, ∀ z, T.B.ψ z ≠ 0 → ∀ y ∈ T.zone R, (∃ π : GaussianInt, p * T.χ z = T.χ y * π) → c * (2 * √(given (r p z) (k y))) ≤ x⁻¹ ^ 1000) :
    Leaks N M Y x r x⁻¹ := by
  rintro S _ _ _ M' rfl φ f d
  refine h.harmless (fun p _ => (f p).comp fun φ => M'.gate (record φ)) fun p m z n y k w => le_trans ?_ (e p m z n y k w)
  rw [aut_smul, d2_smul _ _ o]
  exact mul_le_mul_of_nonneg_left (Controls.d2_le (g := record (φ p z)) (fun a s x => by simpa using d p z x) M' _) o

theorem forgets_box [Fintype A] [Fintype X] {M : Model G (A × X)} {k : Z → A → β} {hi : X → α}
    (h : T.Imitates x R (fun z => c • M.neg fun s => (k z s.1, hi s.2)) Y) (o : c ∈ Icc 0 1) : Forgets M hi Y (x ^ 3) := fun g e η p l =>
  h.moves_le p fun z _ y _ => by
    have e (s) : ((g.1 z).symm s).1 = s.1 := by simpa using (e z ((g.1 z).symm s)).symm
    rw [aut_smul, d2_smul _ _ o.1]
    refine (mul_le_of_le_one_left (d2_nonneg ..) o.2).trans ?_
    rw [show (M.gates g).1 z = M.gate (g.1 z) from rfl, M.gate_smul_neg, M.d2_neg]
    refine (M.d2_flag_le_gap _ _).trans (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
    grw [gap_pair_le, ← pow_mul, ← l z]; simp [e, gap]

variable (T G a) in
theorem exists_box : ∀ᶠ x : ℝ in atTop, ∀ {E Q R y} [NeZero E] (g : Grid T a E Q R y) {I X α : Type} [Fintype I] [DecidableEq I] [Fintype X] [Nonempty X]
    (hi : X → α) (M : Model G (DigitLevelRegister I a E × X)) {W ε ν : ℝ}, T.reach * Real.log x ≤ R → y ≤ x → ε ∈ Ioc 0 (1 / 2) → x⁻¹ ≤ ε ^ 100 → W ∈ Icc (1 : ℝ) E → 0 < ν →
    ν = Fintype.card I * (Fintype.card (Coord a) * Real.logb 2 W) → given id hi ≤ carry I (Coord a) Q → 16 * carry I (Coord a) Q ≤ (ε ^ 100) ^ 2 * ν →
      ∃ Y, T.FunctionalBoundedBy x⁻¹ Y ∧ Size (ε⁻¹ ^ 100) Y ∧ d2 Y (cellwiseNegFlag T.B M (√ν)⁻¹ fun z s => (box (g.A z) W E s.1.vec, hi s.2)) ≤ ε ∧
        T.Imitates x R (fun z => (√ν)⁻¹ • M.neg fun s => (box (g.A z) W E s.1.vec, hi s.2)) Y := by
  filter_upwards [T.exists_box] with x h E Q R y _ g I X α _ _ _ _ hi M W ε ν r yx e xe w p n l c
  have e1 : ε ^ 100 ∈ Icc 0 1 := ⟨pow_nonneg e.1.le _, pow_le_one₀ e.1.le (by linarith [e.2])⟩
  obtain ⟨Y, h⟩ := h R ε (fun z => (√ν)⁻¹ • M.neg fun s => (box (g.A z) W E s.1.vec, hi s.2)) r e xe
    ((g.fine.comp fun A => (√ν)⁻¹ • M.neg fun s => (box A W E s.1.vec, hi s.2)).mono le_rfl yx) (fun _ => M.constW_neg _ _) (fun z m => by
      generalize ε ^ 100 = δ at *
      refine ⟨_, Rules.law_smul (M.law_neg _) (by positivity), ?_⟩
      have f := abs_le.1 (abs_forgets_sub (I := I) (g.mild m).ne (g.rounds z m) w.1 (by linarith [g.big]) w.2 (g.norm_le m) (by linarith [(g.mild m).inv, g.big]))
      have i := info_fst_snd (fun s : DigitLevelRegister I a E => box (g.A z) W E s.vec) hi
      rw [info_eq, uniform_fst.ent_eq fun s : DigitLevelRegister I a E => box (g.A z) W E s.vec, uniform_snd.ent_eq] at i
      rw [Real.coe_toNNReal _ (mul_nonneg (sq_nonneg _) (given_nonneg ..)), inv_pow, Real.sq_sqrt p.le, inv_mul_eq_div, div_sub_one p.ne', abs_div,
        abs_of_pos p, div_le_iff₀ p, given_id, Fintype.card_prod, Nat.cast_mul, Real.logb_mul (by positivity) (by positivity), abs_le]
      rw [given_id] at f
      have := mul_le_mul_of_nonneg_right (pow_le_of_le_one e1.1 e1.2 two_ne_zero) p.le
      constructor <;> linarith [given_id hi, given_nonneg id hi]) fun z m z' m' ⟨π, k⟩ => by
      generalize ε ^ 100 = δ at *
      rw [d2_smul _ _ (by positivity), M.d2_neg, inv_mul_le_iff₀ (by positivity)]
      refine (M.d2_flag_le_gap _ _).trans (Real.sqrt_le_iff.2 ⟨mul_nonneg (by positivity) e1.1, ?_⟩)
      have := ((uniform_fst (Ω' := X)).gap_eq _ _).trans_le (g.gap_le (I := I) w.1 m m' k)
      grw [gap_pair_le, this, mul_pow, Real.sq_sqrt p.le]; simp only [gap, given_self]; linarith
  exact ⟨Y, h.1, h.2.2.2, h.2.1, h.2.2.1⟩

end FiniteCoverTheory.Cost.Tests
