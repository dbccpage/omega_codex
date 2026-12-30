import Gln.GaussianModel.ArthurParameters.DualGroup.Defs

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters
open Matrix Function
attribute [local instance 100] LieRing.ofAssociativeRing
variable {ι m J : Type} [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m] [Fintype J] [DecidableEq J] {C : Cartan ι}

section
variable (g g' : ι → ℂˣ) (μ ν : ι → ℤ)
@[simp] theorem value_ne_zero : value g μ ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (g i).ne_zero
@[simp] theorem value_zero : value g 0 = 1 := by simp [value]
@[simp] theorem value_one : value 1 μ = 1 := by simp [value]
@[simp] theorem value_single (i) : value g (Pi.single i 1) = g i := by simp [value, Pi.single_apply]
theorem value_add : value g (μ + ν) = value g μ * value g ν := by simp [value, zpow_add₀, Finset.prod_mul_distrib]
theorem value_neg : value g (-μ) = (value g μ)⁻¹ := by simp [value]
theorem value_sub : value g (μ - ν) = value g μ / value g ν := by rw [sub_eq_add_neg, value_add, value_neg, div_eq_mul_inv]
theorem value_mul : value (g * g') μ = value g μ * value g' μ := by simp [value, mul_zpow, Finset.prod_mul_distrib]
theorem value_pow (d : ℕ) : value (g ^ d) μ = value g μ ^ d := by induction d <;> simp [pow_succ, value_mul, *]
theorem value_sum (s : Finset J) (μ : J → ι → ℤ) : value g (∑ j ∈ s, μ j) = ∏ j ∈ s, value g (μ j) := by
  induction s using Finset.induction <;> simp [value_add, *]
end

namespace DualLieAlgebra

def tens : (J → Matrix m m ℂ) →* Matrix (J → m) (J → m) ℂ where
  toFun M := of fun a b => ∏ j, M j (a j) (b j)
  map_one' := by ext a b; simp [one_apply, Finset.prod_ite_zero, funext_iff]
  map_mul' M N := by ext a b; simp [mul_apply, Finset.prod_univ_sum, Finset.prod_mul_distrib]

theorem tens_apply (M : J → Matrix m m ℂ) (a b) : tens M a b = ∏ j, M j (a j) (b j) := rfl

theorem trace_tens (M : J → Matrix m m ℂ) : (tens M).trace = ∏ j, (M j).trace := by simp [trace, tens_apply, Finset.prod_univ_sum]

theorem tens_single (j : J) (X : Matrix m m ℂ) (a b) : tens (Pi.mulSingle j X) a b = if update a j (b j) = b then X (a j) (b j) else 0 := by
  rw [tens_apply, Fintype.prod_eq_mul_prod_compl j, Finset.prod_congr rfl (g := fun i => if a i = b i then 1 else 0) fun i h => by
    simp_all [one_apply]]
  simp [Finset.prod_ite_zero, update_eq_iff]

def slot (j : J) : Matrix m m ℂ →ₐ[ℂ] Matrix (J → m) (J → m) ℂ := .ofLinearMap
  { toFun X := tens (Pi.mulSingle j X)
    map_add' X Y := by ext a b; simp only [Matrix.add_apply, tens_single]; split_ifs <;> simp
    map_smul' c X := by ext a b; simp [tens_single] }
  (by simp) (by simp [Pi.mulSingle_mul])

theorem slot_def (j : J) (X : Matrix m m ℂ) : slot j X = tens (Pi.mulSingle j X) := rfl

theorem slot_mul_apply (j : J) (X : Matrix m m ℂ) (Y : Matrix (J → m) (J → m) ℂ) (a b) :
    (slot j X * Y) a b = ∑ c, X (a j) c * Y (update a j c) b := by
  refine (Fintype.sum_of_injective (update a j) (update_injective a j) _ _ (fun c h => ?_) fun c => ?_).symm
  · simp only [slot_def, tens_single, if_neg fun e => h ⟨_, e⟩, zero_mul]
  · simp [slot_def, tens_single]

theorem slot_comm {i j : J} (ne : i ≠ j) (X Y : Matrix m m ℂ) : slot i X * slot j Y = slot j Y * slot i X := by
  rw [slot_def, slot_def, ← map_mul, ← map_mul]
  congr 1 with k : 1
  by_cases e : k = i <;> simp [e, ne]

variable (J) in
def spread : Matrix m m ℂ →ₗ⁅ℂ⁆ Matrix (J → m) (J → m) ℂ where
  toFun X := ∑ j, slot j X
  map_add' := by simp [Finset.sum_add_distrib]
  map_smul' := by simp [Finset.smul_sum]
  map_lie' {X Y} := by
    rw [sum_lie]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lie_sum, Fintype.sum_eq_single (f := fun j => ⁅slot i X, slot j Y⁆) i fun j ne => by simp only [Ring.lie_def, slot_comm ne, sub_self]]
    simp [Ring.lie_def]

theorem spread_def (X : Matrix m m ℂ) : spread J X = ∑ j, slot j X := rfl

theorem spread_transpose (X : Matrix m m ℂ) : spread J Xᵀ = (spread J X)ᵀ := by
  ext a b
  simp only [spread_def, transpose_apply, Matrix.sum_apply, slot_def, tens_single, update_eq_iff, true_and, eq_comm (a := a _)]

theorem spread_diagonal (d : m → ℂ) : spread J (diagonal d) = diagonal fun a => ∑ j, d (a j) := by
  ext a b
  rw [← mul_one (spread _ _), spread_def, Finset.sum_mul, Matrix.sum_apply]
  simp only [slot_mul_apply, diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq]
  simp [one_apply]

theorem spread_ne {W : Type} [AddCommGroup W] {w : m → W} {δ : W} {X : Matrix m m ℂ} (h : ∀ a b, X a b ≠ 0 → w a = w b + δ) (a b)
    (ne : spread J X a b ≠ 0) : ∑ j, w (a j) = ∑ j, w (b j) + δ := by
  rw [spread_def, Matrix.sum_apply] at ne
  obtain ⟨j, -, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
  rw [slot_def, tens_single, ite_ne_right_iff, update_eq_iff] at ne
  rw [Fintype.sum_eq_add_sum_compl j, Fintype.sum_eq_add_sum_compl j, h _ _ ne.2, add_right_comm,
    Finset.sum_congr rfl fun i m => congrArg w (ne.1.2 i (by simpa using m))]

theorem commute_spread {P X : Matrix m m ℂ} (h : Commute P X) : Commute (tens fun _ => P) (spread J X) := by
  rw [spread_def]
  refine Commute.sum_right _ _ _ fun j _ => ?_
  rw [commute_iff_eq, slot_def, ← map_mul, ← map_mul]
  congr 1 with i : 1
  by_cases e : i = j <;> simp [e, h.eq]

theorem spread_pow {P X : Matrix m m ℂ} {k : ℕ} (h : X ^ (k + 1) * P = 0) : spread J X ^ (Fintype.card J * k + 1) * tens (fun _ => P) = 0 := by
  suffices ∀ n (a : J → ℕ), Fintype.card J * k < n + ∑ j, a j → spread J X ^ n * tens (fun j => X ^ a j * P) = 0 by
    simpa using this (_ + 1) 0 (Nat.lt_add_right _ (Nat.lt_succ_self _))
  intro n
  induction n with
  | zero =>
    intro a lt
    obtain ⟨j, -, lt⟩ := Finset.exists_lt_of_sum_lt (s := .univ) (f := fun _ => k) (g := a) (by simpa using lt)
    have : X ^ a j * P = 0 := by rw [← pow_sub_mul_pow X lt, mul_assoc, h, mul_zero]
    rw [pow_zero, one_mul]
    ext a b
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [this])
  | succ n ih =>
    intro a lt
    rw [pow_succ, mul_assoc]
    nth_rw 2 [spread_def]
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_eq_zero fun j _ => Eq.trans ?_ (ih (a + Pi.single j 1) (by simp [Finset.sum_add_distrib]; omega))
    rw [slot_def, ← map_mul]
    congr 2 with i : 1
    by_cases i = j <;> simp [pow_succ', mul_assoc, *]

end DualLieAlgebra

namespace DualRep
open _root_.ArthurParameters.DualLieAlgebra
variable (V : DualRep C m)

variable (J) in
@[simps] def pow : DualRep C (J → m) where
  wt a := ∑ j, V.wt (a j)
  e i := spread J (V.e i)
  f i := spread J (V.f i)
  wt_e i := spread_ne (V.wt_e i)
  wt_f i := spread_ne (δ := -_) (V.wt_f i)
  lie i j := by
    rw [← Ring.lie_def, ← LieHom.map_lie, Ring.lie_def, V.lie]
    split_ifs <;> simp [spread_diagonal, dotProduct_sum]

theorem pow_torus (g) : (V.pow J).torus g = tens fun _ => V.torus g := by
  ext a b
  simp [torus, tens_apply, diagonal_apply, Finset.prod_ite_zero, funext_iff, pow, value_sum]

variable {V} (J) in
theorem IsProjector.pow {P} (h : V.IsProjector P) : (V.pow J).IsProjector (tens fun _ => P) :=
  ⟨by rw [← map_mul, Pi.mul_def, h.idem], fun i => commute_spread (h.e i), fun i => commute_spread (h.f i)⟩

theorem trace_pow (g P) : ((V.pow J).torus g * tens fun _ => P).trace = (V.torus g * P).trace ^ Fintype.card J := by
  simp [pow_torus, ← map_mul, trace_tens]

end DualRep
end ArthurParameters
