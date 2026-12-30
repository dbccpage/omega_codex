import Gln.GaussianModel.FormsAsCovers.Period.Shtukas
import Gln.GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.PolytopeLimits

noncomputable section

namespace FormsAsCovers.Cover.Thick
open Grand Grand.Limit FormsAsCovers.Graph FormsAsCovers.Tests Filter Topology
open FormsAsCovers.Period (total)

variable {P : Type} {d : ℕ} [Meets d P] {J V u : P → ℝ} {x y : Graph.Cycle P}

theorem tendsto_deg_of_le {D : ℕ → P → ℝ} {Z : P → ℝ} (div : ∀ n, IsDivisor (D n)) (pos : ∀ n, 0 ≤ D n) (j : IsDivisor J) (z : IsDivisor Z) (z0 : 0 ≤ Z) (le : ∀ n, D n ≤ J)
    (on : ∀ n, ∃ k : ℝ, ∀ p, D n p ≤ k * Z p) (lim : ∀ x, Nef x → Tendsto (fun n => deg (cl (Z ⊓ D n) * x)) atTop (𝓝 0)) (x) :
    Tendsto (fun n => deg (cl (D n) * x)) atTop (𝓝 0) := by
  induction x using cycle_induction with
  | add x y a b => simpa [mul_add] using a.add b
  | smul c x a => simpa using a.const_mul c
  | nef x nef =>
    refine tendsto_order.2 ⟨fun _ l => .of_forall fun k => l.trans_le (nef.nonneg (div k) (pos k)), fun ε e => ?_⟩
    let f (k : ℝ) := deg (cl (fun p => min (J p) (max 1 k * Z p)) * x)
    have cut (k : ℝ) := j.min (z.const_mul (max 1 k))
    obtain ⟨m, near⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ k, f k) (half_pos e))
    filter_upwards [((lim x nef).const_mul (max 1 m)).eventually_lt_const (u := ε / 2) (by simpa)] with n small
    obtain ⟨k, on⟩ := on n
    have top : f (max m k) ≤ _ := le_ciSup ⟨_, Set.forall_mem_range.2 fun k => nef.mono (cut k) j fun _ => min_le_left ..⟩ _
    have := nef.mono (div n) (((cut (max m k)).sub (cut m)).add (IsDivisor.const_mul (show IsDivisor (Z ⊓ D n) from z.min (div n)) (max 1 m))) fun p => by
      have z0 : 0 ≤ Z p := z0 p
      have a : D n p ≤ max 1 (max m k) * Z p := (on p).trans (by gcongr; simp)
      have b : max 1 m * Z p ≤ max 1 (max m k) * Z p := by gcongr; simp
      have c := le_mul_of_one_le_left (show 0 ≤ D n p from pos n p) (le_max_left 1 m); have d := le n p
      rw [Pi.inf_apply, mul_min_of_nonneg _ _ (by positivity)]
      generalize max 1 (max m k) * Z p = A, max 1 m * Z p = B, max 1 m * D n p = C at *
      clear * - a b c d; grind
    simp only [cl_add, cl_sub, cl_mul, add_mul, sub_mul, smul_mul_assoc, map_add, map_sub, map_smul, smul_eq_mul] at this
    linarith [show _ ≤ f (max m k) - f m + max 1 m * deg (cl (Z ⊓ D n) * x) from this]

variable (P) in
def null : Ideal (Graph.Cycle P) where
  carrier := {x | ∀ y, deg (x * y) = 0}
  zero_mem' := by simp
  add_mem' a b y := by simp [add_mul, a y, b y]
  smul_mem' c x a y := by rw [smul_eq_mul, mul_comm c, mul_assoc, a]

theorem flat_null {D : P → ℝ} (div : IsDivisor D) (pos : 0 ≤ D) (a : IsDivisor u) : (total P).FlatOn {p | 0 < D p} u → cl D * cl u ∈ null P := by
  have key {u x} (a : IsDivisor u) (n : Nef x) : (total P).ConvexOn {p | 0 < D p} u → 0 ≤ deg (cl D * cl u * x) := fun ⟨v, (c : IsConvex v), e⟩ => by
    have := cl_mul_cl div (a.sub c.isDivisor) fun p => (pos p).eq_or_lt.imp Eq.symm fun l => sub_eq_zero.2 (e l)
    rw [cl_sub, mul_sub, sub_eq_zero] at this
    rw [this, mul_assoc]; exact (n.cons c).nonneg div pos
  exact fun h => eq_zero_of_nef deg fun x n => le_antisymm (by simpa using key (u := -u) a.neg n h.2) (key a n h.1)

theorem mul_sub_pow {A : Type} [CommRing A] {e b : A} (h : e * b * b = 0) (g : A) : ∀ n : ℕ, e * (g - b) ^ n = e * g ^ n - n * (e * b * g ^ (n - 1))
  | 0 => by simp
  | 1 => by simp [mul_sub]
  | n + 2 => by have := mul_sub_pow h g (n + 1); push_cast at this ⊢; linear_combination (g - b) * this + (n + 1) * g ^ n * h

variable (J V) in
structure IsBox : Prop where
  div : IsDivisor J ∧ IsDivisor V
  nonneg : 0 ≤ J ∧ 0 ≤ V
  flat : (total P).FlatOn {p | 0 < (J ⊓ V) p} J ∧ (total P).FlatOn {p | 0 < (J ⊓ V) p} V

local notation "π" => Ideal.Quotient.mk (null P)

theorem deg_congr (h : π x = π y) : deg x = deg y := by simpa [sub_eq_zero] using Ideal.Quotient.eq.1 h 1

theorem IsBox.rules (h : IsBox J V) : π (cl (J ⊓ V)) * π (cl J) = 0 ∧ π (cl (J ⊓ V)) * π (cl V) = 0 ∧ π (cl (J ⊓ V)) ^ 2 = -(π (cl J) * π (cl V)) := by
  have div : IsDivisor (J ⊓ V) := h.div.1.min h.div.2
  have a := Ideal.Quotient.eq_zero_iff_mem.2 (flat_null div (le_inf_iff.2 h.nonneg) h.div.1 h.flat.1)
  have b := Ideal.Quotient.eq_zero_iff_mem.2 (flat_null div (le_inf_iff.2 h.nonneg) h.div.2 h.flat.2)
  have c := congrArg π (cl_mul_cl (h.div.1.sub div) (h.div.2.sub div) fun p => by simp [sub_eq_zero, le_total])
  simp only [cl_sub, map_mul, map_sub, map_zero] at a b c
  exact ⟨a, b, by linear_combination a + b + c⟩

theorem IsBox.volume_eq (h : IsBox J V) (sq : cl J * cl J = 0) (g : P → ℝ) :
    volume g - volume (-J + g) - (volume (-V + g) - volume (-J + (-V + g))) = d * deg (cl J * cl V * cl g ^ (d - 1)) / d.factorial := by
  obtain ⟨-, b, c⟩ := h.rules
  have one (g) := mul_sub_pow (e := 1) (b := π (cl J)) (by rw [one_mul, ← map_mul, sq, map_zero]) g (d + 1)
  have := deg_congr (x := cl g ^ (d + 1) - cl (-J + g) ^ (d + 1) - (cl (-V + g) ^ (d + 1) - cl (-J + (-V + g)) ^ (d + 1))) (y := ((d + 1) * d) • (cl J * cl V * cl g ^ (d - 1))) (by
    simp only [one_mul, Nat.add_sub_cancel, Nat.cast_succ] at one
    simp only [neg_add_eq_sub, map_sub, map_pow, map_nsmul, map_mul, one]
    linear_combination -(d + 1 : Graph.Cycle P ⧸ null P) * mul_sub_pow (e := π (cl J)) (b := π (cl V)) (by linear_combination π (cl V) * c - π (cl (J ⊓ V)) * b) (π (cl g)) d)
  simp only [Tests.volume, ← sub_div, ← map_sub deg, this, map_nsmul]
  simp [Nat.factorial_succ]; field_simp

theorem tendsto_volume {V : ℕ → P → ℝ} (h : ∀ n, IsBox J (V n)) (lim : ∀ x, Tendsto (fun n => deg (cl (J ⊓ V n) * x)) atTop (𝓝 0))
    (small : ∀ x, Tendsto (fun n => deg (cl J * cl (V n) * x)) atTop (𝓝 0)) (t : ℝ) (g : P → ℝ) : Tendsto (fun n => volume (t • (J ⊓ V n) + g)) atTop (𝓝 (volume g)) := by
  have key : ∀ k x, Tendsto (fun n => deg (cl (J ⊓ V n) ^ k * x)) atTop (𝓝 (deg (0 ^ k * x)))
    | 0, _ => by simp
    | 1, x => by simpa using lim x
    | 2, x => by simpa using (small (-x)).congr fun n => deg_congr (y := cl (J ⊓ V n) ^ 2 * x) (by simp [(h n).rules.2.2])
    | k + 3, x => tendsto_const_nhds.congr fun n => deg_congr (by
      obtain ⟨a, -, c⟩ := (h n).rules
      simp only [map_mul, map_pow, map_zero]
      linear_combination π (cl (J ⊓ V n)) ^ k * π x * (π (cl (V n)) * a - π (cl (J ⊓ V n)) * c))
  rw [Tests.volume, show cl g = t • (0 : Graph.Cycle P) + cl g by simp]
  simp only [Tests.volume, map_add, map_smul, add_pow, map_sum, _root_.smul_pow, smul_mul_assoc, mul_assoc]
  exact (tendsto_finsetSum _ fun k _ => (key k _).const_smul _).div_const _

theorem deg_of_between {F S : P → ℝ} {m : ℝ} (j : IsConvex J) (pos : 0 ≤ J) (same : cl J = cl F) (sq : cl J * cl J = 0) (v : IsDivisor V)
    (h : ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ ε > 0, ∃ (U : P → ℝ) (a b : ℝ), IsDivisor U ∧ cl U = a • cl S + b • cl F ∧ |a - m| ≤ ε ∧ ∀ p, 0 < J p → s * V p ≤ s * U p) (x) :
    deg (cl J * cl V * x) = m * deg (cl F * cl S * x) := by
  suffices deg ((cl J * cl V - m • (cl F * cl S)) * x) = 0 by simpa [sub_mul, sub_eq_zero] using this
  refine eq_zero_of_nef deg (fun x n => ?_) x
  have key (s) (e : s = 1 ∨ s = -1) : s * (deg (cl J * cl V * x) - m * deg (cl F * cl S * x)) ≤ 0 := le_zero_of_small (C := |deg (cl F * cl S * x)|) fun ε p _ => by
    obtain ⟨U, a, b, u, eq, near, le⟩ := h s e ε p
    have w := (u.sub v).const_mul s
    have z := cl_mul_cl j.isDivisor ((w.max .zero).sub w) fun p => (pos p).eq_or_lt.imp Eq.symm fun l => sub_eq_zero.2 (max_eq_left (by linarith [le p l]))
    have l := (n.cons j).nonneg (w.max .zero) fun _ => le_max_right ..
    rw [cl_sub, mul_sub, sub_eq_zero] at z
    rw [← mul_assoc, mul_comm _ (cl J), z, cl_mul, cl_sub, eq, ← same] at l
    simp only [mul_smul_comm, mul_sub, mul_add, sq, smul_zero, add_zero, smul_mul_assoc, sub_mul, map_smul, map_sub, smul_eq_mul] at l
    have r := abs_le.1 ((abs_mul ..).trans_le (mul_le_mul_of_nonneg_right near (abs_nonneg (deg (cl F * cl S * x)))))
    rw [← same] at r ⊢; rcases e with rfl | rfl <;> linarith [r.1, r.2]
  simp only [sub_mul, map_sub, smul_mul_assoc, map_smul, smul_eq_mul]
  linarith [key 1 (by simp), key (-1) (by simp)]

end FormsAsCovers.Cover.Thick
