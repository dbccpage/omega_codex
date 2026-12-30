import Gln.GaussianModel.FiniteCovers.Algebraicity.Fan.OddResidues
import Gln.GaussianModel.FiniteCovers.Algebraicity.Shtukas.Chart.FlagsOfReadings
import Gln.GaussianModel.FiniteCovers.Algebraicity.Shtukas.Chart.Entropy
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
namespace FiniteCoverTheory.DivisibilityMarkings.Fan
open Shtuka₂ FiniteCoverTheory.Flags Real
noncomputable section

variable (S : System)

section Sway
variable {A : Type} [AddCommGroup A]

@[simps] def slide : A × A ≃ A × A where
  toFun x := (x.1, x.2 + x.1)
  invFun x := (x.1, x.2 - x.1)
  left_inv _ := by simp
  right_inv _ := by simp

def shearDisplacement (y z : S.Flag A) : ℝ := dist (S.move slide (S.oplus y z)) (S.oplus y z)

variable [Finite A] (y z y' z' : S.Flag A)

theorem shearDisplacement_le : shearDisplacement S y z ≤ shearDisplacement S y' z' + 2 * (dist y y' + dist z z') := by
  have := dist_triangle4 (S.move slide (S.oplus y z)) (S.move slide (S.oplus y' z')) (S.oplus y' z') (S.oplus y z)
  rw [S.dist_move, dist_comm (S.oplus y' z')] at this
  unfold shearDisplacement
  linarith [S.dist_oplus_le y y' z z']

variable {S} in
theorem sway_flag_eq_dist {T : System} (f : S.Hom T) (h : S.Exact) :
    shearDisplacement T (f.flag y) (f.flag z) = dist (f.flag (S.move slide (S.oplus y z))) (f.flag (S.oplus y z)) := by
  rw [shearDisplacement, f.flag_move, f.flag_oplus _ _ h]

end Sway

def cells {Ω α : Type} (g : Ω → α) : S.Flag Ω := (S.read (Setoid.ker g) + S.whole Ω (-1))

theorem dist_cells {Ω α : Type} [Finite Ω] [Nonempty Ω] {g : Ω → α} (e : Ω ≃ Ω) (h : IsEquipartitionReading (Setoid.ker g)) {a : ℝ}
    (ha : 0 ≤ a) (few : ∀ x, (g ∘ e '' {y | g y = g x}).ncard ≤ ⌈exp a⌉₊ + 2) :
    dist (S.move e (cells S g)) (cells S g) ≤ 10000 * √(2 * (a + 3)) := by
  rw [← S.dist_move e.symm, S.move_symm_move, dist_comm, cells, S.move_add₂, S.move_whole, S.move_read _ h]
  refine (dist_coneAdd_le₂ ..).trans ?_
  rw [dist_self, add_zero]
  refine (S.dist_read_le_sqrt_log_of_entropy_eq (f := g ∘ e) (h.comap e) h (ent_comap (Setoid.ker g) e) few).trans ?_
  gcongr
  rw [log_le_iff_le_exp (by positivity), exp_add]
  push_cast
  nlinarith [Nat.ceil_lt_add_one (exp_pos a).le, one_le_exp ha, add_one_le_exp 3]

variable {n t t' : ℕ}

def high (n t : ℕ) (x : ZMod (2 ^ n)) : ℕ := x.val / 2 ^ t

def box (n t : ℕ) : S.Flag (ZMod (2 ^ n)) := cells S (high n t)

theorem high_spec (h : t ≤ n) : IsEquipartitionReading (Setoid.ker (high n t)) ∧ ent (Setoid.ker (high n t)) = (n - t) * log 2 := by
  have e : 2 ^ n = 2 ^ (n - t) * 2 ^ t := by rw [← pow_add, Nat.sub_add_cancel h]
  let f (x : ZMod (2 ^ n)) : Fin (2 ^ (n - t)) := ⟨x.val / 2 ^ t, Nat.div_lt_of_lt_mul (by rw [mul_comm, ← e]; exact x.val_lt)⟩
  let g (x : ZMod (2 ^ n)) : Fin (2 ^ t) := ⟨x.val % 2 ^ t, Nat.mod_lt _ (by positivity)⟩
  have bij : Function.Bijective fun x => (f x, g x) := (Fintype.bijective_iff_injective_and_card _).2
    ⟨fun x y k => ZMod.val_injective _ (Nat.ext_div_mod (congrArg (·.1.1) k) (congrArg (·.2.1) k)), by simpa using e⟩
  have r : IsEquipartitionReading (Setoid.ker f) := (isChart_pair bij).isReading_of_isChart 0
  rw [show Setoid.ker (high n t) = Setoid.ker f from Setoid.ext fun x y => (Fin.ext_iff (a := f x) (b := f y)).symm]
  exact ⟨r, by rw [r.ent_ker (Prod.fst_surjective.comp bij.2)]; simp [h]⟩

theorem box_eq_chart (h : t ≤ n) : ∃ (q : Fin 2 → Setoid (ZMod (2 ^ n))) (c : Fin 2 → ℝ), IsChart q ∧ box S n t = S.chart q c :=
  have c := (high_spec h).1.isChart
  ⟨_, _, c, by rw [box, cells, S.whole_eq_chart c, Spaces.read, S.chart_add_chart c]⟩

variable {S} in
theorem flag_box {T : System} (f : S.Hom T) (h : t ≤ n) : f.flag (box S n t) = box T n t := by
  have c := (high_spec h).1.isChart
  simp only [box, cells, System.whole_eq_chart _ c, Spaces.read, System.chart_add_chart _ c, f.flag_chart c]

theorem size_box (h : t ≤ n) : ‖box S n t‖ ^ 2 = t * log 2 := by
  obtain ⟨r, e⟩ := high_spec h
  rw [box, cells, GaussianFoundations.Flag.norm_add_sq, S.size_read_sq r, S.size_whole_sq, S.pair_read_whole _ r, e, Nat.card_zmod]
  push_cast
  rw [log_pow]
  ring

theorem exists_cells (t m : ℕ) (c : ZMod (2 ^ n)) : ∃ T : Finset ℕ, T.card ≤ m + 1 ∧ ∀ j ≤ m * 2 ^ t, high n t (c + j) ∈ T := by
  refine ⟨(Finset.Icc (c.val / 2 ^ t) (c.val / 2 ^ t + m)).image (· % 2 ^ (n - t)), Finset.card_image_le.trans ?_, fun j h =>
    Finset.mem_image.2 ⟨(c.val + j) / 2 ^ t, Finset.mem_Icc.2 ⟨Nat.div_le_div_right (by omega), ?_⟩, ?_⟩⟩
  · rw [Nat.card_Icc, add_assoc, Nat.add_sub_cancel_left]
  · rw [← Nat.add_mul_div_right _ _ (by positivity)]
    exact Nat.div_le_div_right (by omega)
  · rw [high, ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
    generalize c.val + j = x
    obtain le | le := le_total t n
    · rw [← Nat.mod_mul_right_div_self, ← pow_add, Nat.add_sub_cancel' le]
    · rw [Nat.sub_eq_zero_of_le le, pow_zero, Nat.mod_one,
        Nat.div_eq_of_lt ((Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right two_pos le))]

theorem exists_low (t : ℕ) (y : ZMod (2 ^ n)) : ∃ j : ℕ, j ≤ 2 ^ t ∧ y = 2 ^ t * high n t y + j :=
  ⟨y.val % 2 ^ t, (Nat.mod_lt _ (by positivity)).le, by
    conv_lhs => rw [← ZMod.natCast_zmod_val y, ← Nat.div_add_mod y.val (2 ^ t)]
    push_cast; rfl⟩

def turn (u : (ZMod (2 ^ n))ˣ) (y : S.Flag (ZMod (2 ^ n))) : S.Flag (ZMod (2 ^ n)) := S.move u.mulLeft y

variable (u u' : (ZMod (2 ^ n))ˣ) (y z : S.Flag (ZMod (2 ^ n)))

theorem turn_turn : turn S u (turn S u' y) = turn S (u * u') y := by
  simp only [turn, S.move_move]
  congr 1
  exact Equiv.ext fun x => (mul_assoc ..).symm

theorem turn_one : turn S 1 y = y := by
  rw [turn, show (1 : (ZMod (2 ^ n))ˣ).mulLeft = .refl _ from Equiv.ext fun x => one_mul x, S.move_refl]

theorem sway_turn_turn : shearDisplacement S (turn S u y) (turn S u z) = shearDisplacement S y z := by
  rw [shearDisplacement, shearDisplacement, ← S.dist_move (u.mulLeft.prodCongr u.mulLeft) _ (S.oplus y z), turn, turn, ← S.move_oplus, S.move_move,
    S.move_move]
  congr 2
  exact Equiv.ext fun x => Prod.ext rfl (mul_add ..).symm

variable {u} {c : ℕ} {a : ℝ}

theorem dist_turn_box (h : t ≤ n) (hu : (u : ZMod (2 ^ n)) = c) (ha : 0 ≤ a) (le : c ≤ exp a) :
    dist (turn S u (box S n t)) (box S n t) ≤ 10000 * √(2 * (a + 3)) := by
  refine dist_cells S _ (high_spec h).1 ha fun x => ?_
  obtain ⟨T, card, mem⟩ := exists_cells t ⌈exp a⌉₊ (c * (2 ^ t * high n t x) : ZMod (2 ^ n))
  refine (Set.ncard_le_ncard ?_ T.finite_toSet).trans (by rw [Set.ncard_coe_finset]; omega)
  rintro _ ⟨y, e, rfl⟩
  obtain ⟨j, lt, hy⟩ := exists_low t y
  rw [show high n t y = _ from e] at hy
  have := mem (c * j) (Nat.mul_le_mul (mod_cast le.trans (Nat.le_ceil _)) lt)
  simpa [hy, hu, mul_add] using this

theorem sway_turn_box_le (h : t ≤ n) (h' : t' ≤ n) (hu : (u : ZMod (2 ^ n)) = c) (ha : 0 ≤ a)
    (le : c * 2 ^ t' ≤ exp a * 2 ^ t) : shearDisplacement S (turn S u (box S n t')) (box S n t) ≤ 10000 * √(2 * (a + 3)) := by
  have ker : Setoid.ker (Prod.map (high n t') (high n t)) = (Setoid.ker (high n t')).prod (Setoid.ker (high n t)) :=
    Setoid.ext fun x y => Prod.ext_iff
  have sum : S.oplus (box S n t') (box S n t) = cells S (Prod.map (high n t') (high n t)) := by
    obtain ⟨⟨r, -⟩, r', -⟩ := And.intro (high_spec h) (high_spec h')
    have c := r.isChart; have c' := r'.isChart
    rw [cells, ker, ← S.oplus_read r' r, ← S.oplus_whole]
    simp only [box, cells, Spaces.read]
    conv_lhs => rw [S.whole_eq_chart c', S.chart_add_chart c', ← S.whole_eq_chart c', S.whole_eq_chart c, S.chart_add_chart c]
    conv_rhs => enter [2, 2]; rw [S.whole_eq_chart c']
    rw [S.whole_eq_chart c]
    simp only [S.oplus_chart _ _ c' c, S.chart_add_chart (c'.sum c), Sum.elim_add_add]
  let e := u.mulLeft.prodCongr (.refl (ZMod (2 ^ n)))
  rw [shearDisplacement, turn, ← S.move_refl (box S n t), ← S.move_oplus, ← S.dist_move e.symm, S.move_symm_move, S.move_move, S.move_move, sum]
  refine dist_cells S _ (ker ▸ (high_spec h').1.prod (high_spec h).1) ha fun x => ?_
  obtain ⟨T, card, mem⟩ := exists_cells t (⌈exp a⌉₊ + 1) (2 ^ t * high n t x.2 + c * (2 ^ t' * high n t' x.1) : ZMod (2 ^ n))
  refine (Set.ncard_le_ncard ?_ (T.image (high n t' x.1, ·)).finite_toSet).trans
    ((Set.ncard_coe_finset _).trans_le (Finset.card_image_le.trans card))
  rintro _ ⟨⟨y', y⟩, k, rfl⟩
  obtain ⟨k', k⟩ : high n t' y' = high n t' x.1 ∧ high n t y = high n t x.2 := Prod.ext_iff.1 k
  obtain ⟨j, lt, hy⟩ := exists_low t y
  obtain ⟨j', lt', hy'⟩ := exists_low t' y'
  have le : c * 2 ^ t' ≤ ⌈exp a⌉₊ * 2 ^ t := mod_cast le.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
  refine Finset.mem_image.2 ⟨_, mem (j + c * j') (by nlinarith), Prod.ext (by simpa [e] using k'.symm) ?_⟩
  rw [k] at hy; rw [k'] at hy'
  show _ = high n t (y + u * y')
  rw [hy, hy', hu]
  push_cast
  congr 1
  ring

end
end FiniteCoverTheory.DivisibilityMarkings.Fan
