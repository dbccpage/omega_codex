import Mathlib

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Metabelian.Bundle

open MvPowerSeries

theorem isUnit_two {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) : IsUnit (2 : ℤ_[p]) :=
  PadicInt.isUnit_iff.2 <| (PadicInt.norm_natCast_eq_one_iff (n := 2)).2 <|
    (Nat.coprime_primes Fact.out Nat.prime_two).2 hp

variable {ι κ R : Type} [CommRing R] {j k : ℕ}

variable (ι R) in
def orderIdeal (j : ℕ) : Ideal (MvPowerSeries ι R) where
  carrier := {F | (j : ℕ∞) ≤ F.order}
  zero_mem' := by simp
  add_mem' h h' := (le_min h h').trans min_order_le_add
  smul_mem' _ _ h := (le_add_left h).trans le_order_mul

section Series

variable {F G : MvPowerSeries ι R}

theorem mem_orderIdeal : F ∈ orderIdeal ι R j ↔ ∀ d : ι →₀ ℕ, d.degree < j → coeff d F = 0 :=
  ⟨fun h _ hd => coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.2 hd) h), nat_le_order⟩

theorem mem_orderIdeal_zero (F : MvPowerSeries ι R) : F ∈ orderIdeal ι R 0 :=
  mem_orderIdeal.2 (by simp)

theorem mem_orderIdeal_one : F ∈ orderIdeal ι R 1 ↔ constantCoeff F = 0 :=
  one_le_order_iff_constCoeff_eq_zero

theorem mul_mem_orderIdeal (hF : F ∈ orderIdeal ι R j) (hG : G ∈ orderIdeal ι R k) :
    F * G ∈ orderIdeal ι R (j + k) :=
  (Nat.cast_add j k).trans_le ((add_le_add (α := ℕ∞) hF hG).trans le_order_mul)

theorem subst_mem_orderIdeal [Finite ι] {s : ι → MvPowerSeries ι R} (hs : ∀ i, constantCoeff (s i) = 0)
    (hF : F ∈ orderIdeal ι R j) : subst s F ∈ orderIdeal ι R j :=
  le_trans (α := ℕ∞) hF <| le_trans
    (le_mul_of_one_le_left' (le_iInf fun i => one_le_order_iff_constCoeff_eq_zero.2 (hs i)))
    (le_order_subst (hasSubst_of_constantCoeff_zero hs) F)

theorem coeff_mul_of_mem_orderIdeal (hF : F ∈ orderIdeal ι R j) (G : MvPowerSeries ι R) {d : ι →₀ ℕ}
    (hd : d.degree < j + 1) : coeff d (F * G) = coeff d F * constantCoeff G := by
  have := mem_orderIdeal.1 (mul_mem_orderIdeal hF
    (mem_orderIdeal_one.2 (by simp : constantCoeff (G - C (constantCoeff G)) = 0))) d hd
  rwa [mul_sub, map_sub, coeff_mul_C, sub_eq_zero] at this

theorem constantCoeff_subst_eq [Finite ι] {s : ι → MvPowerSeries ι R} (hs : ∀ i, constantCoeff (s i) = 0)
    (F : MvPowerSeries ι R) : constantCoeff (subst s F) = constantCoeff F := by
  have h := hasSubst_of_constantCoeff_zero hs
  have := constantCoeff_subst_eq_zero h hs (f := F - C (constantCoeff F)) (by simp)
  rwa [subst_sub h, subst_C, map_sub, constantCoeff_C, sub_eq_zero] at this

end Series

def Vanishes (j : ℕ) (M : Matrix κ κ (MvPowerSeries ι R)) : Prop := ∀ a b, M a b ∈ orderIdeal ι R j

variable {M N : Matrix κ κ (MvPowerSeries ι R)}

theorem vanishes_iff : Vanishes j M ↔ ∀ a b (d : ι →₀ ℕ), d.degree < j → coeff d (M a b) = 0 := by
  simp only [Vanishes, mem_orderIdeal]

theorem vanishes_sub_iff :
    Vanishes j (M - N) ↔ ∀ a b (d : ι →₀ ℕ), d.degree < j → coeff d (M a b) = coeff d (N a b) := by
  simp only [vanishes_iff, Matrix.sub_apply, map_sub, sub_eq_zero]

theorem vanishes_zero (M : Matrix κ κ (MvPowerSeries ι R)) : Vanishes 0 M :=
  fun _ _ => mem_orderIdeal_zero _

theorem vanishes_one_iff : Vanishes 1 M ↔ M.map constantCoeff = 0 := by
  simp only [Vanishes, mem_orderIdeal_one, ← Matrix.ext_iff, Matrix.map_apply, Matrix.zero_apply]

namespace Vanishes

theorem zero : Vanishes j (0 : Matrix κ κ (MvPowerSeries ι R)) := fun _ _ => zero_mem _

theorem of_eq (h : Vanishes j M) (e : N = M) : Vanishes j N := e ▸ h

theorem add (h : Vanishes j M) (h' : Vanishes j N) : Vanishes j (M + N) :=
  fun a b => add_mem (h a b) (h' a b)

theorem sub (h : Vanishes j M) (h' : Vanishes j N) : Vanishes j (M - N) :=
  fun a b => sub_mem (h a b) (h' a b)

theorem neg (h : Vanishes j M) : Vanishes j (-M) := fun a b => neg_mem (h a b)

theorem subst [Finite ι] (h : Vanishes j M) {s : ι → MvPowerSeries ι R}
    (hs : ∀ i, constantCoeff (s i) = 0) : Vanishes j (M.map (MvPowerSeries.subst s)) :=
  fun a b => subst_mem_orderIdeal hs (h a b)

variable [Fintype κ]

theorem mul (h : Vanishes j M) (h' : Vanishes k N) : Vanishes (j + k) (M * N) :=
  fun a b => sum_mem fun c _ => mul_mem_orderIdeal (h a c) (h' c b)

theorem mul' (h : Vanishes j M) (h' : Vanishes k N) : Vanishes (k + j) (M * N) :=
  add_comm j k ▸ h.mul h'

theorem mul_right (h : Vanishes j M) (N : Matrix κ κ (MvPowerSeries ι R)) : Vanishes j (M * N) :=
  h.mul (vanishes_zero N)

theorem mul_left (h : Vanishes j M) (N : Matrix κ κ (MvPowerSeries ι R)) : Vanishes j (N * M) :=
  (vanishes_zero N).mul' h

end Vanishes

theorem eq_zero_of_vanishes (k : ℕ) (h : ∀ j, Vanishes (k + j) M) : M = 0 := by
  ext a b d
  exact vanishes_iff.1 (h (d.degree + 1)) a b d (by omega)

theorem exists_fixedPoint (Φ : Matrix κ κ (MvPowerSeries ι R) → Matrix κ κ (MvPowerSeries ι R))
    (h : ∀ j M N, Vanishes j (M - N) → Vanishes (j + 1) (Φ M - Φ N)) : ∃ M, Φ M = M := by
  have iterate (j M N) : Vanishes j (Φ^[j] M - Φ^[j] N) := by
    induction j with
    | zero => exact vanishes_zero _
    | succ j ih => simpa only [Function.iterate_succ_apply'] using h _ _ _ ih
  let M : Matrix κ κ (MvPowerSeries ι R) := fun a b d => coeff d (Φ^[d.degree + 1] 0 a b)
  have hM (j) : Vanishes j (M - Φ^[j] 0) := vanishes_sub_iff.2 fun a b d hd => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.add_one_le_of_lt hd)
    rw [Function.iterate_add_apply Φ (d.degree + 1)]
    exact vanishes_sub_iff.1 (iterate (d.degree + 1) 0 _) a b d (Nat.lt_add_one _)
  refine ⟨M, sub_eq_zero.1 (eq_zero_of_vanishes 1 fun j => ?_)⟩
  rw [add_comm]
  exact ((h _ _ _ (hM j)).sub (hM (j + 1))).of_eq (by rw [Function.iterate_succ_apply']; abel)

def withCoeffsIn [Fintype κ] [DecidableEq κ] (S : Subring R) :
    Subring (Matrix κ κ (MvPowerSeries ι R)) where
  carrier := {M | ∀ a b d, coeff d (M a b) ∈ S}
  zero_mem' _ _ _ := S.zero_mem
  add_mem' h h' a b d := S.add_mem (h a b d) (h' a b d)
  neg_mem' h a b d := S.neg_mem (h a b d)
  one_mem' a b d := by
    classical
    rw [Matrix.one_apply, apply_ite (coeff d), coeff_one]
    split_ifs <;> simp
  mul_mem' h h' a b d := by
    classical
    simp only [Matrix.mul_apply, map_sum, coeff_mul]
    exact sum_mem fun c _ => sum_mem fun e _ => S.mul_mem (h _ _ _) (h' _ _ _)

end MainClauses.AnabelianReciprocity.Tower.Metabelian.Bundle
