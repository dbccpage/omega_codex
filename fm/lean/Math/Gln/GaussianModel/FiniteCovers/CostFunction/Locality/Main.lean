import Gln.GaussianModel.FiniteCovers.CostFunction.LowCostFlags
import Gln.GaussianModel.FiniteCovers.CostFunction.Slopes.Main
import Gln.GaussianModel.FiniteCovers.CostFunction.Locality.GateCost
import Gln.GaussianModel.FiniteCovers.CostFunction.Locality.CosetPartition
import Gln.GaussianModel.FiniteCovers.CostFunction.Locality.CosetArrays

noncomputable section
namespace FiniteCoverTheory.Cost
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules GaussianFoundations.Motives MeasureTheory Set Filter Plane.Band

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} [Linear Z] {P : Plane L Z} [P.HasInfinity]

namespace Target
variable (T : Target P)

theorem functionalBoundedBy_gate_smul : ∃ C > 0, ∀ (c b x η : ℝ) (g : P.Gates) (Y), T.FunctionalBoundedBy c Y → ‖Y‖ ≤ b → 1 ≤ b → 1 ≤ x → Fine 2 x g.1 → 0 < η →
    (η < 1 → moves g Y ≤ η ^ 4) → T.FunctionalBoundedBy (c + C * b * x * η) (g • Y) := by
  obtain ⟨C, p, h⟩ := Locality.functionalBoundedBy_gate_smul T
  refine ⟨C * 2, by positivity, fun c b x η g Y a l big one F q m => ?_⟩
  refine (h x one g c Y F a (2 * b) (by positivity) (by linarith) η q ?_).mono (le_of_eq (by ring))
  obtain k | k := lt_or_ge η 1
  · exact (m k).trans (le_mul_of_one_le_left (by positivity) (by linarith))
  grw [moves_le_d2, d2_triangle _ 0, d2_comm 0, ← k]; simp; linarith

theorem bounded_gate_smul_of_dist_le (a : ℕ) : ∃ C > 0, ∀ (c b x N : ℝ) (g : P.Gates) (Y) (J : Type) [Fintype J] (φ : J → Z → ℝ) (Γ : (J → Idx a → ℂ) → Aut L),
    T.FunctionalBoundedBy c Y → ‖Y‖ ≤ b → 1 ≤ b → 1 ≤ x → Fine 2 x g.1 → Fintype.card J ≤ (2 : ℝ) ^ x → 1 ≤ N → N ≤ 2 ^ x → (∀ j, T.IsPolynomial a N (φ j)) →
    (∀ A, Γ A ∈ P.Gate) →
    (∀ (A : Z → J → Idx a → ℂ) (h : P.Gates), Stepwise A → (∀ z, h.1 z = Γ (A z)) →
      (∀ z, T.B.ψ z ≠ 0 → ∀ j, (∀ k, ‖A z j k‖ ≤ C * N) ∧ ‖∑ k, monom (T.χ z)⁻¹ k * A z j k - φ j z‖ ≤ 2⁻¹ ^ x) → dist (h • Y) (g • Y) ≤ x⁻¹ ^ 4) →
    T.FunctionalBoundedBy (c + C * b) (g • Y) := by
  obtain ⟨C, pC, main⟩ := Locality.bounded_gate_smul_local T
  obtain ⟨D, pD, arrays⟩ := Locality.exists_array a T
  obtain ⟨E, pE, tubes⟩ := Locality.exists_tubes Z
  obtain ⟨y₀, large⟩ := eventually_atTop.1 <|
    (((tendsto_pow_const_mul_const_pow_of_lt_one 7 (r := 2⁻¹) (by norm_num) (by norm_num)).const_mul ((2 * E : ℝ) ^ 7)).eventually_le_const (u := 1) (by simp)).and
    (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)).const_mul (7 * D)).eventually_le_const (u := 1) (by simp))
  refine ⟨max D (C * (1 + 2 * E * (4 + y₀))), by positivity, fun c b x N g Y J _ φ Γ cheap l big one F _ pN lN poly mem H => ?_⟩
  have ceil := Nat.le_ceil x
  have ceil' := Nat.ceil_le_two_mul (a := x) (by linarith)
  have oE : (1 : ℝ) ≤ E := Nat.one_le_cast.2 pE
  set y := ⌈x⌉₊ + ⌈x⌉₊ + y₀ with ey
  have xy : x ≤ y := ceil.trans (Nat.cast_le.2 (by omega))
  have xE : x ≤ E * y := xy.trans (le_mul_of_one_le_left y.cast_nonneg oE)
  have small : D * N * (7 * 2⁻¹ ^ y) ≤ 2⁻¹ ^ x := calc
    _ = 7 * D * 2⁻¹ ^ y₀ * (N * (2⁻¹ ^ (⌈x⌉₊ : ℝ)) ^ 2) := by rw [Real.rpow_natCast, ey]; ring
    _ ≤ 1 * (2 ^ x * (2⁻¹ ^ x) ^ 2) := by grw [(large y₀ le_rfl).2, lN, Real.rpow_le_rpow_of_exponent_ge (x := 2⁻¹) (by norm_num) (by norm_num) ceil]
    _ = _ := by rw [Real.inv_rpow zero_le_two]; field_simp
  obtain ⟨centre, fine, cosets⟩ := tubes y (Nat.one_le_cast.1 (one.trans xy))
  refine (main _ (fun z => (centre z, g.1 z)) (2 * E * y) (by linarith) g c Y ((fine.prod (F.mono le_rfl xE)).mono le_rfl (by linarith))
    (fun _ _ e => (Prod.ext_iff.1 e).2) cheap b big l x⁻¹ (by positivity) fun γ m => ?_).mono ?_
  swap
  · have : y ≤ (4 + y₀) * x := by rw [ey]; push_cast; linarith [le_mul_of_one_le_right y₀.cast_nonneg one]
    grw [← le_max_right, this, mul_assoc C, ← mul_assoc, mul_inv_cancel_right₀ (by positivity), one_add_mul]
    gcongr c + C * (b + ?_); exact le_mul_of_one_le_right (by positivity) big
  obtain ⟨t, near, rare⟩ := cosets ((MulAut.conj γ).toMonoidHom.comp P.ι.toMonoidHom).range
  choose! A bound close using fun j => arrays N _ (poly j) γ m
  let rep (w : Z) := Classical.epsilon fun z => T.B.ψ z ≠ 0 ∧ t w = t (centre z)
  have s := fine.1.comp fun w j => A j (rep w)
  refine ⟨⟨fun z => Γ fun j => A j (rep (centre z)), s.comp Γ, fun _ => mem _⟩, fun _ _ e => by simp only [(Prod.mk.inj e).1],
    (H _ _ s (fun _ => rfl) fun z n j => ?_).trans (pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ one) (by simp)), fun u => ?_⟩
  · obtain ⟨n', e⟩ : T.B.ψ (rep (centre z)) ≠ 0 ∧ t (centre z) = t (centre (rep (centre z))) :=
      Classical.epsilon_spec (p := fun w => T.B.ψ w ≠ 0 ∧ t (centre z) = t (centre w)) ⟨z, n, rfl⟩
    obtain ⟨_, ⟨u, rfl⟩, d⟩ := near _ _ (Locality.abs_pos_le T n) (Locality.abs_pos_le T n') e
    exact ⟨fun k => by grw [bound j _ (targetProfileOn_ne_zero.1 n').1, ← le_max_left],
      (close j _ (targetProfileOn_ne_zero.1 n').1 z (targetProfileOn_ne_zero.1 n).1 (Locality.abs_pos_le T n) u _ ((le_mul_of_one_le_left (by positivity)
        (one_le_mul_of_one_le_of_one_le pD pN)).trans (small.trans (Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)))) d).trans small⟩
  refine le_trans (measure_mono fun z k => by exact ⟨Locality.abs_pos_le T k.1, Locality.abs_pos_le T k.2.1, fun e => k.2.2 (by simp only [rep, e])⟩)
    ((rare (γ * P.ι u * γ⁻¹) ⟨u, rfl⟩).trans (ENNReal.ofReal_le_ofReal ?_))
  rw [← one_div (_ ^ 7), le_div_iff₀' (pow_pos (by linarith) 7), mul_pow, mul_assoc]
  exact (large y (by omega)).1

end Target
end FiniteCoverTheory.Cost
