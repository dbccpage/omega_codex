import Gln.GaussianModel.FiniteCovers.CostFunction.Markings.DigitLevels

noncomputable section
namespace FiniteCoverTheory.Cost.Marks
open Entropy

variable {a n n₀ k : ℕ} {e e' f f' : ℤ} {ω : Arr a} {χ ζ : ℂ}

structure Tame (a k : ℕ) (ζ : ℂ) : Prop where
  ne : ζ ≠ 0
  dim : dim a ≤ k
  up : Below k (monom ζ : Arr a)
  down : Below k (monom ζ⁻¹ : Arr a)

structure Rounds (a k n : ℕ) (χ ζ : ℂ) : Prop where
  left : Tame a k χ
  right : Tame a k ζ
  near : Below (-500 * n) (monom χ⁻¹ - monom ζ⁻¹ : Arr a)

theorem Rounds.symm (r : Rounds a k n χ ζ) : Rounds a k n ζ χ := ⟨r.2, r.1, by simpa using r.near.neg⟩
theorem Rounds.mono (r : Rounds a k n χ ζ) (l : n₀ ≤ n) : Rounds a k n₀ χ ζ := ⟨r.1, r.2, r.near.mono⟩

theorem Rounds.form (r : Rounds a k n χ ζ) (h : Below e ω) : Below (k + e - 500 * n) (form χ ω - form ζ ω) :=
  have := r.1.dim; (r.near.mul h).sigma.congr (by rw [sub_mul, map_sub]; rfl)

structure Thin (ζ : ℂ) (e f : ℤ) (ω : Arr a) : Prop where
  size : Below e ω
  form : Below f (form ζ ω)

theorem Thin.mono (h : Thin ζ e f ω) (p : e ≤ e' := by omega) (q : f ≤ f' := by omega) : Thin ζ e' f' ω := ⟨h.1.mono p, h.2.mono q⟩
theorem Thin.pow (h : Thin ζ e f ω) (t : ℕ) : Thin ζ (t + e) (t + f) ((2 : ℝ) ^ t • ω) :=
  ⟨(Below.pow t).smul h.1, ((Below.pow t).smul h.2).congr (map_smul ..)⟩

theorem Rounds.thin (r : Rounds a k n χ ζ) (h : Thin ζ e f ω) (l : k + e - 500 * n ≤ f := by omega) : Thin χ e (f + 1) ω :=
  ⟨h.1, ((r.form h.1).add h.2).congr (by ring)⟩

abbrev Cube (K : Coord a → ℕ) := ∀ c, ZMod (2 ^ K c)

def Cube.move {K : Coord a → ℕ} (y : Cube K) : Move a := fun c => (y c).val

theorem Cube.below {K : Coord a → ℕ} (y : Cube K) (c) : Below (K c) (y.move c : ℝ) := by
  rw [move, Int.cast_natCast]; exact below_val (by simp) _

theorem Cube.exists_perm (K : Coord a → ℕ) {F : Move a → Move a} (i : F.Injective) (l : ∀ c, e ≤ K c)
    (h : ∀ y c, Below (K c - e) ((F y c - y c : ℤ) : ℝ)) : ∃ π : Equiv.Perm (Cube K), Rare (dim a + 4 - e) fun y => (π y).move ≠ F y.move := by
  let g (y : Cube K) : Cube K := fun c => F y.move c
  obtain ⟨π, spec⟩ := Equiv.Perm.exists_extending_pair (fun y : {y // (g y).move = F y.move} => y.1) (g ·.1) Subtype.val_injective
    fun x y q => Subtype.ext (funext fun c => ZMod.val_injective _ (Int.ofNat_inj.1 (congrFun (i (x.2.symm.trans ((congrArg move q).trans y.2))) c)))
  refine ⟨π, (rare_exists (f := -e + 4) (Q := fun c (y : Cube K) => Close (-e) (0 + 2 ^ (-K c : ℤ) * (y c).val)) card_coord_le fun c =>
    rare_lens (.apply c) fun _ => ?_).imp fun y => not_imp_comm.1 fun far => ?_⟩
  · have := l c
    simpa only [Lens.apply_set, Function.update_self] using rare_close (N := 2 ^ K c) (e := -e) (by simp) (Below.zpow (-K c)).mono 0
  have : (g y).move = F y.move := funext fun c => by
    have := Isolation.Basics.val_add_eq (j := y c) (r := F y.move c - y.move c) (ε := 2 ^ (-e))
      (by simpa [div_eq_mul_inv] using (((h y.move c).mul (.zpow (-K c))).mono (f := -e)).abs) fun ⟨m, h⟩ => far ⟨c, m, ⟨by simpa using h⟩⟩
    rw [show y c + _ = g y c by simp [g, move]] at this
    exact Int.cast_injective (α := ℝ) (by simpa [move] using this)
  rwa [spec ⟨y, this⟩]

theorem folner_cube {v : Move a} (h : Below n (amount n v)) (l : dim a + 4 ≤ n) :
    ∃ π : Equiv.Perm (Cube fun _ : Coord a => 267 * n), Rare (-65 * n) fun y => (π y).move ≠ y.move + v :=
  (Cube.exists_perm (e := 66 * n) _ (add_left_injective v) (by omega) fun _ c =>
    (((Below.zpow (200 * n)).smul h).coord c).congr (by rw [← ofInt_eq]; simp)).imp fun _ h => h.mono

def shear (ζ : ℂ) : Equiv.Perm (Move a) where
  toFun y := y + Pi.single origin (y origin - ⌊form ζ (ofInt y)⌋)
  invFun m := m + Pi.single origin (⌊form ζ (ofInt m)⌋ - m origin)
  left_inv y := by simp only [map_add, form_single, Int.floor_add_intCast, add_assoc, ← Pi.single_add]; simp
  right_inv y := by simp only [map_add, form_single, Int.floor_add_intCast, add_assoc, ← Pi.single_add]; simp

theorem form_shear (y : Move a) : form ζ (ofInt (shear ζ y)) = y origin + (form ζ (ofInt y) - ⌊form ζ (ofInt y)⌋) := by
  simp only [shear, Equiv.coe_fn_mk, map_add, form_single]; push_cast; ring

def slabSize (n : ℕ) (c : Coord a) : ℕ := if c = origin then 116 * n else 267 * n

def thinVectorSet (n : ℕ) (ζ : ℂ) (y : Cube (a := a) (slabSize n)) : Move a := shear ζ y.move

theorem exists_perm_folner_slab {v : Move a} (h : Thin ζ (2 * n) (-150 * n + 1) (amount n v)) (l : dim a + 4 ≤ n) :
    ∃ π : Equiv.Perm _, Rare (-64 * n) fun y => thinVectorSet n ζ (π y) ≠ thinVectorSet n ζ y + v := by
  refine (Cube.exists_perm (e := 65 * n) (slabSize n) (F := fun y => (shear ζ).symm (shear ζ y + v)) (fun _ _ => by simp)
    (fun c => by unfold slabSize; split <;> omega) fun y c => ?_).imp fun _ h => h.imp fun _ => mt (Equiv.eq_symm_apply _).1
  unfold slabSize; split
  next e =>
    have : (shear ζ).symm (shear ζ y + v) origin = ⌊form ζ (ofInt (shear ζ y + v))⌋ := by generalize shear ζ y + v = m; simp [shear]
    refine ((((Below.zpow (200 * n)).smul h.2).add (.floor (form ζ (ofInt y)))).sub (.floor (form ζ (ofInt (shear ζ y + v))))).congr ?_
    rw [e, this, ← map_smul, ← ofInt_eq, map_add, map_add, form_shear]; push_cast; ring
  next e => exact (((Below.zpow (200 * n)).smul h.1).coord c).congr (by rw [← ofInt_eq]; simp [shear, e])

theorem thin_amount_slab (t : Tame a k ζ) (l : 2 * k + 9 ≤ n) (y) : Thin ζ (68 * n) (-83 * n) (amount n (thinVectorSet (a := a) n ζ y)) := by
  have o : Below (116 * n) (y.move origin : ℝ) := (y.below origin).mono (by simp [slabSize])
  have b (c) : Below (267 * n) (y.move c : ℝ) := (y.below c).mono (by unfold slabSize; split <;> omega)
  have := t.dim
  have s := o.add (.floor (form ζ (ofInt y.move)))
  refine ⟨(below_amount (e := 268 * n - 1) fun c => ?_).mono, ((Below.zpow (-200 * n)).smul s).congr (by rw [amount_apply, map_smul, thinVectorSet, form_shear])⟩
  rcases eq_or_ne c origin with rfl | e
  · refine ((o.add s).sub (t.down.mul (below_of_coord (ω := ofInt y.move) (e := 267 * n) (by simpa using b))).sigma).congr ?_
    simp only [thinVectorSet, shear, Equiv.coe_fn_mk, Pi.add_apply, Pi.single_eq_same, ← form_apply]
    push_cast; ring
  · exact (b c).congr (by simp [thinVectorSet, shear, e])

structure Harmless (n n₀ d : ℕ) (χ : ℂ) (ω : Arr a) : Prop where
  size : Below (100 * n) ω
  near : ∃ l ∈ lattice a, Below (-198 * n₀) (monom χ⁻¹ * ω - (d : ℝ) • l)

theorem exists_remainder (t : Tame a k ζ) (h : Thin ζ (72 * n) (-79 * n) ω) {d : ℕ} (p : 0 < d) (b : Below k (d : ℝ)) (lo : 100 * (k + 1) ≤ n₀)
    (hi : 2 * n₀ ≤ n) : ∃ m, ∀ χ, Rounds a k n χ ζ → Thin χ n₀ (-151 * n₀) (amount n₀ m) ∧ Harmless n n₀ d χ (ω - amount n₀ m) := by
  have := t.dim
  set X := monom ζ⁻¹ * ω
  obtain ⟨μ, r⟩ : ∃ μ, Below (1 + k) (X - (d : ℝ) • ofInt μ) :=
    ⟨_, ⟨(norm_sub_smul_intPart (by positivity) X).trans (by grw [two_add, zpow_one, b.le'])⟩⟩
  obtain ⟨j, ej⟩ : ∃ j : ℤ, sigma (ofInt μ) = j := ⟨∑ k, μ (k, false), by simp only [sigma_apply, coord_ofInt, Int.cast_sum]⟩
  have bj : Below (2 * k + 2) (d * j : ℝ) := (h.2.sub r.sigma).congr (by simp [ej, form_apply, X])
  let O : Arr a := ofInt (Pi.single origin 1)
  have bo : Below (0 + 1) O := below_of_coord fun c => ⟨by by_cases h : c = origin <;> simp [O, h]⟩
  have so : sigma O = 1 := by simpa [form_apply] using form_single (a := a) 1 1
  let l := ofInt μ - (j : ℝ) • O
  have r : Below (2 * k + 4) (X - (d : ℝ) • l) := (r.add (bj.smul bo)).congr (by simp only [l]; module)
  obtain ⟨m, err⟩ := exists_amount n₀ (monom ζ * (X - (d : ℝ) • l))
  have size : Below n₀ (amount n₀ m) := ((t.up.mul r).sub err).congr (by ring)
  have err : Below (-199 * n₀) (monom ζ⁻¹ * (ω - amount n₀ m) - (d : ℝ) • l) :=
    (t.down.mul err).congr (by rw [mul_sub _ (_ * _), ← mul_assoc, monom_inv_mul t.ne]; simp only [X]; ring)
  have thin : Thin ζ n₀ (-155 * n₀) (amount n₀ m) := ⟨size, (h.2.sub err.sigma).congr (by simp [form_apply, mul_sub, l, so, ej])⟩
  have big : Below (100 * n) (ω - amount n₀ m) := (h.1.sub size).mono
  exact ⟨m, fun χ r => ⟨(r.thin thin).mono, big, l, sub_mem (ofInt_mem _) (Int.cast_smul_eq_zsmul ℝ j O ▸ zsmul_mem (ofInt_mem _) j),
    (err.add (r.near.mul big)).congr (by ring)⟩⟩

end FiniteCoverTheory.Cost.Marks
