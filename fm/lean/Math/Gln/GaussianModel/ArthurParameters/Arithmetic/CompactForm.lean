import Gln.GaussianModel.ArthurParameters.Arithmetic.Points
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.RingTheory.LocalProperties.Basic

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters
open Matrix
open scoped MatrixGroups
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] {C : Cartan ι} (G : Chevalley C n)

namespace Arithmetic
open Chevalley
open scoped ComplexOrder MatrixOrder
variable (B : Matrix n n ℤ)

@[simp] theorem map_intMap (f : R →+* S) : (intMap R B).map f = intMap S B := by ext; simp

variable (R) in
def isometries [StarRing R] : Subgroup (GL n R) where
  carrier := {g | g.1ᴴ * intMap R B * g = intMap R B}
  one_mem' := by simp
  mul_mem' {g h} (p : _ = _) (q : _ = _) := Eq.trans (by simpa [mul_assoc] using congr(h.1ᴴ * $p * h)) q
  inv_mem' {g} (p : _ = _) := congr(g⁻¹.1ᴴ * $p * g⁻¹.1).symm.trans (by simp only [mul_assoc, g.mul_inv]; simp [← mul_assoc, ← conjTranspose_mul])

variable {B}

theorem mem_isometries [StarRing R] {g} : g ∈ isometries R B ↔ g.1ᴴ * intMap R B * g = intMap R B := .rfl

theorem map_mem_isometries [StarRing R] [StarRing S] (f : R →+* S) (h : ∀ x, f (star x) = star (f x)) {g} (m : g ∈ isometries R B) :
    GeneralLinearGroup.map f g ∈ isometries S B := by
  simpa only [mem_isometries, coe_map, Matrix.map_mul, map_intMap, conjTranspose_map _ h] using congr(($(mem_isometries.1 m)).map f)

theorem posDef_complex (h : B.PosDef) : (B.map ((↑) : ℤ → ℂ)).PosDef := by
  have re (x : n → ℝ) : 0 ≤ ∑ i, x i * ∑ j, B i j * x j := by
    refine (DenseRange.piMap fun _ : n => Rat.denseRange_cast (𝕜 := ℝ)).induction_on x (isClosed_le (by fun_prop) (by fun_prop)) fun q => ?_
    obtain ⟨n, k⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) q
    choose z k using k
    have e i : (z i : ℝ) = n.1 * q i := by simpa using congrArg ((↑) : ℚ → ℝ) (k i)
    refine nonneg_of_mul_nonneg_right (a := (n.1 : ℝ) ^ 2) ?_ (by have := nonZeroDivisors.coe_ne_zero n; positivity)
    convert Int.cast_nonneg (R := ℝ) (h.posSemidef.dotProduct_mulVec_nonneg z) using 1
    simp [dotProduct, mulVec, e, Finset.mul_sum]; congr! 2; ring
  have s : (B.map ((↑) : ℤ → ℂ)).IsHermitian := h.1.map _ fun _ => by simp
  refine (PosSemidef.of_dotProduct_mulVec_nonneg s fun x => Complex.nonneg_iff.2 ⟨?_, (s.im_star_dotProduct_mulVec_self x).symm⟩).posDef_iff_det_ne_zero.2 ?_
  · simpa [dotProduct, mulVec, Finset.sum_add_distrib] using add_nonneg (re fun i => (x i).re) (re fun i => (x i).im)
  · rw [← Int.cast_det, Int.cast_ne_zero, Ne, ← exists_mulVec_eq_zero_iff]
    exact fun ⟨v, n, z⟩ => by simpa [z] using h.dotProduct_mulVec_pos n

theorem exists_conj_unitary (h : (intMap ℂ B).PosDef) : ∃ s : GL n ℂ, ∀ g ∈ isometries ℂ B, (s * g * s⁻¹).1 ∈ unitaryGroup n ℂ := by
  obtain ⟨_, ⟨s, rfl⟩, e : intMap ℂ B = _⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 h.isStrictlyPositive
  refine ⟨s, fun g m => mem_unitaryGroup_iff'.2 (congrArg Units.val (show star (s * g * s⁻¹) * (s * g * s⁻¹) = 1 from ?_))⟩
  rw [mem_isometries, e] at m
  have m : star g * (star s * s) * g = star s * s := Units.ext m
  simpa [mul_assoc] using congr((star s)⁻¹ * $m * s⁻¹)

theorem bounded_isometries (h : (intMap ℂ B).PosDef) : ∃ r, ∀ g ∈ isometries ℂ B, ∀ a b, ‖g a b‖ ≤ r := by
  obtain ⟨s, u⟩ := exists_conj_unitary h
  obtain ⟨r, l⟩ := (isCompact_closedBall (0 : ℂ) 1).matrix.exists_bound_of_continuousOn (f := fun (X : Matrix n n ℂ) (p : n × n) => (s⁻¹.1 * X * s.1) p.1 p.2)
    (Continuous.continuousOn (by fun_prop))
  exact ⟨r, fun g m a b => by
    simpa [mul_assoc] using (norm_le_pi_norm _ (a, b)).trans (l _ fun a b => mem_closedBall_zero_iff.2 (entry_norm_bound_of_unitary (u g m) a b))⟩

theorem eq_one_of_trace (h : (intMap ℂ B).PosDef) {g} (m : g ∈ isometries ℂ B) (e : ((g⁻¹.1 - 1) * (g.1 - 1)).trace = 0) : g = 1 := by
  obtain ⟨s, u⟩ := exists_conj_unitary h
  refine (conj_eq_one_iff (a := s)).1 (Units.ext (sub_eq_zero.1 (trace_conjTranspose_mul_self_eq_zero_iff.1 (.trans ?_ ((trace_units_conj s _).trans e)))))
  rw [conjTranspose_sub, ← star_eq_conjTranspose, ← Units.inv_eq_of_mul_eq_one_left (u g m).1]
  simp [mul_sub, sub_mul, mul_assoc, -Matrix.coe_units_inv]

end Arithmetic

namespace Chevalley
open Arithmetic

def posForm : Matrix n n ℤ := G.exists_form.choose

theorem posDef_posForm : G.posForm.PosDef := G.exists_form.choose_spec.1

theorem x_transpose (i) (c : R) : ∀ α ∈ ({C.simple i, -C.simple i} : Set _), (G.x α c).1ᵀ * intMap R G.posForm = intMap R G.posForm * G.x (-α) c := by
  have key {X Y : Matrix n n ℤ} (p : Divided X) (q : Divided Y) (e : Xᵀ * G.posForm = G.posForm * Y) :
      (exp X c)ᵀ * intMap R G.posForm = intMap R G.posForm * exp Y c := by
    rw [q.semiconj (Y := Xᵀ) (u := 1) ⟨p.nil.imp fun _ e => by simp [← transpose_pow, e], fun k a b => transpose_pow X k ▸ p.dvd k b a⟩ (by simpa [SemiconjBy] using e.symm)]
    congr 1; ext; simp [exp_apply, dpow, ← transpose_pow]
  have e : _ * G.posForm = G.posForm * _ := G.exists_form.choose_spec.2 i
  rintro α m
  rw [coe_x, coe_x]
  refine key (G.divided_E _) (G.divided_E _) ?_
  obtain rfl | rfl := m
  · rwa [E_simple, E_neg_simple]
  · simpa [E_simple, E_neg_simple, G.posDef_posForm.isHermitian.isSymm.eq] using congr($eᵀ).symm

theorem sl_transpose (i) (m : SL(2, R)) : (G.sl (C.simple i) m).1ᵀ * intMap R G.posForm = intMap R G.posForm * G.sl (C.simple i) m.transpose := by
  wlog loc : IsLocalRing R generalizing R
  · refine Matrix.ext fun a b => sub_eq_zero.1 (eq_zero_of_localization _ fun J _ => ?_)
    have := this (m.map (algebraMap R (Localization.AtPrime J))) inferInstance
    rw [show (m.map (algebraMap R (Localization.AtPrime J))).transpose = m.transpose.map (algebraMap R _) from rfl, ← map_sl, ← map_sl] at this
    simpa [mul_apply, sub_eq_zero] using congr($this a b)
  obtain ⟨a, b, c, d, rfl⟩ := SL2.exists_word m
  rw [show (SL2.lower a * (SL2.upper b * SL2.lower c * SL2.upper d)).transpose = SL2.lower d * SL2.upper c * SL2.lower b * SL2.upper a by
    apply SL2.ext <;> simp [SpecialLinearGroup.transpose] <;> ring]
  have p (c : R) : SemiconjBy _ _ _ := (G.x_transpose i c _ (.inl rfl)).symm
  have q (c : R) : SemiconjBy _ _ _ := (G.x_transpose i c _ (.inr rfl)).symm
  simpa [sl_upper, sl_lower, mul_assoc] using ((((p d).mul_right (q c)).mul_right (p b)).mul_right (q a)).symm

theorem sl_mem_isometries [StarRing R] (i) {m : SL(2, R)} (h : m.1ᴴ * m = 1) : G.sl (C.simple i) m ∈ isometries R G.posForm := by
  change (GeneralLinearGroup.map (starRingEnd R) (G.sl _ m)).1ᵀ * _ * _ = _
  rw [map_sl, sl_transpose, mul_assoc, ← Units.val_mul, ← map_mul, show (m.map (starRingEnd R)).transpose * m = 1 from Subtype.ext h]; simp

theorem exists_dual {g} (m : g ∈ G.points R) : ∃ h ∈ G.points R, h.1ᵀ * intMap R G.posForm * g = intMap R G.posForm := by
  let H : Subgroup (GL n R) :=
    { carrier := {g | ∃ h ∈ G.points R, h.1ᵀ * intMap R G.posForm * g = intMap R G.posForm}
      one_mem' := ⟨1, one_mem _, by simp⟩
      mul_mem' := fun {_ g} ⟨h, p, e⟩ ⟨k, q, f⟩ => ⟨_, mul_mem p q, .trans (by simpa [mul_assoc] using congr(k.1ᵀ * $e * g)) f⟩
      inv_mem' := fun {g} ⟨h, p, e⟩ => ⟨_, inv_mem p,
        congr(h⁻¹.1ᵀ * $e * g⁻¹.1).symm.trans (by simp only [mul_assoc, g.mul_inv]; simp [← mul_assoc, ← transpose_mul])⟩ }
  have key (i c) (α) (m : α ∈ ({C.simple i, -C.simple i} : Set _)) : G.x (-α) c ∈ H :=
    ⟨_, G.x_mem α (-c), by rw [G.x_transpose i _ α m, x_neg, Units.inv_mul_cancel_right]⟩
  exact G.points_le (H := H) (fun i c => ⟨by simpa using key i c _ (.inr rfl), key i c _ (.inl rfl)⟩) m

end Chevalley
end ArthurParameters
