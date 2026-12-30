import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreCurve.Negation
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LegendreReduction
open PadicSections.G.LocalCurveModels
open WeierstrassCurve.Affine

variable {K L : Type} [Field K] [Field L] {V : ValuationSubring K}

theorem sq_mem {y : K} (h : y ^ 2 ∈ V) : y ∈ V := by
  rcases V.mem_or_inv_mem y with h' | h'
  · exact h'
  · by_cases hy : y = 0
    · rw [hy]; exact V.zero_mem
    · have : y = y ^ 2 * y⁻¹ := by field_simp
      rw [this]; exact V.mul_mem _ _ h h'

theorem inv_mem_of (R : V →+* L) [IsLocalHom R] {y : K} (hy : y ∈ V) (h : R ⟨y, hy⟩ ≠ 0) : y⁻¹ ∈ V := by
  have hu : IsUnit (⟨y, hy⟩ : V) := isUnit_of_map_unit R _ (Ne.isUnit h)
  obtain ⟨u, hu⟩ := hu
  have e : ((u : V) : K) * ((u⁻¹ : Vˣ) : V) = 1 := by
    rw [← Subring.coe_mul, Units.mul_inv]; rfl
  rw [hu] at e
  have hy0 : y ≠ 0 := by rintro rfl; simp at e
  have e2 : y * ((u⁻¹ : Vˣ) : V) = 1 := e
  have : y⁻¹ = ((u⁻¹ : Vˣ) : V) := by field_simp; first | linear_combination e2 | linear_combination -e2
  rw [this]; exact SetLike.coe_mem _

theorem R_zero (R : V →+* L) [IsLocalHom R] {y : K} (hy : y ∈ V) (h : y⁻¹ ∉ V) : R ⟨y, hy⟩ = 0 := by
  by_contra h'; exact h (inv_mem_of R hy h')

theorem R_inv_zero (R : V →+* L) [IsLocalHom R] {y : K} (h : y ∉ V) (h' : y⁻¹ ∈ V) : R ⟨y⁻¹, h'⟩ = 0 :=
  R_zero R h' (by rw [inv_inv]; exact h)

theorem legendre_nonsingular_of_equation₄ {F : Type} [Field F] {a x y : F} (ha : IsLegendreParameter a) (h : y ^ 2 = x * (x - 1) * (x - a)) :
    (LegendreAffineCurve a).Nonsingular x y := by
  rw [PadicSections.G.LegendreNegation.legendre_nonsingular_iff]
  refine ⟨h, ?_⟩
  by_contra hc
  push Not at hc
  obtain ⟨hq, hy⟩ := hc
  have h2 : (2 : F) ≠ 0 := ha.1
  have y0 : y = 0 := by
    have : 2 * y = 0 := by linear_combination hy
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' h2
    · exact h'
  rw [y0] at h
  have hf : x * (x - 1) * (x - a) = 0 := by linear_combination -h
  rcases mul_eq_zero.mp hf with h' | h'
  · rcases mul_eq_zero.mp h' with h'' | h''
    · rw [h''] at hq; exact ha.2.1 (by linear_combination hq)
    · have : x = 1 := by linear_combination h''
      rw [this] at hq; exact ha.2.2 (by linear_combination -hq)
  · have : x = a := by linear_combination h'
    rw [this] at hq
    have : a * (a - 1) = 0 := by linear_combination hq
    rcases mul_eq_zero.mp this with h'' | h''
    · exact ha.2.1 h''
    · exact ha.2.2 (by linear_combination h'')

theorem coeffs {F : Type} [Field F] (a x0 x1 x2 m c : F) :
    (X - C x0) * (X - C x1) * (X - C x2) = X * (X - 1) * (X - C a) - (C m * X + C c) ^ 2 ↔
      (x0 + x1 + x2 = 1 + a + m ^ 2 ∧ x0 * x1 + x0 * x2 + x1 * x2 = a - 2 * m * c ∧ x0 * x1 * x2 = c ^ 2) := by
  have hl : (X - C x0) * (X - C x1) * (X - C x2) =
      Cubic.toPoly ⟨1, -(x0 + x1 + x2), x0 * x1 + x0 * x2 + x1 * x2, -(x0 * x1 * x2)⟩ := by
    simp only [Cubic.toPoly, map_one, map_neg, map_add, map_mul]; ring
  have hr : X * (X - 1) * (X - C a) - (C m * X + C c) ^ 2 =
      Cubic.toPoly ⟨1, -(1 + a + m ^ 2), a - 2 * m * c, -(c ^ 2)⟩ := by
    simp only [Cubic.toPoly, map_one, map_neg, map_add, map_mul, map_sub, map_pow, map_ofNat]; ring
  rw [hl, hr, Cubic.toPoly_injective, Cubic.ext_iff]
  simp only [true_and, neg_inj]

theorem ymem {a : V} {x y : K} (hx : x ∈ V) (h : (LegendreAffineCurve (a : K)).Nonsingular x y) : y ∈ V := by
  apply sq_mem
  rw [((PadicSections.G.LegendreNegation.legendre_nonsingular_iff _ _ _).mp h).1]
  exact V.mul_mem _ _ (V.mul_mem _ _ hx (V.sub_mem hx V.one_mem)) (V.sub_mem hx a.2)

theorem eqR (R : V →+* L) (a : V) {x y : K} (hx : x ∈ V) (hy : y ∈ V)
    (h : (LegendreAffineCurve (a : K)).Nonsingular x y) :
    R ⟨y, hy⟩ ^ 2 = R ⟨x, hx⟩ * (R ⟨x, hx⟩ - 1) * (R ⟨x, hx⟩ - R a) := by
  have e : (⟨y, hy⟩ : V) ^ 2 = ⟨x, hx⟩ * (⟨x, hx⟩ - 1) * (⟨x, hx⟩ - a) :=
    Subtype.ext (by push_cast; exact ((PadicSections.G.LegendreNegation.legendre_nonsingular_iff _ _ _).mp h).1)
  have := congrArg R e
  simpa only [map_pow, map_mul, map_sub, map_one] using this

def red (R : V →+* L) (a : V) (ha : IsLegendreParameter (R a)) : Pt (a : K) → Pt (R a)
  | .zero => 0
  | .some x y h => if hx : x ∈ V then
      .some (R ⟨x, hx⟩) (R ⟨y, ymem hx h⟩) (legendre_nonsingular_of_equation₄ ha (eqR R a hx (ymem hx h) h)) else 0

theorem bad_mV (R : V →+* L) [IsLocalHom R] (a : V) {m c x : K} (hm : m ∈ V) (hc : c ∈ V) (bx : x ∉ V)
    (heq : (m * x + c) ^ 2 = x * (x - 1) * (x - a)) : False := by
  have ht : x⁻¹ ∈ V := (V.mem_or_inv_mem x).resolve_left bx
  have hx0 : x ≠ 0 := by rintro rfl; exact bx V.zero_mem
  have e : (⟨x⁻¹, ht⟩ : V) * (⟨m, hm⟩ + ⟨c, hc⟩ * ⟨x⁻¹, ht⟩) ^ 2 = (1 - ⟨x⁻¹, ht⟩) * (1 - a * ⟨x⁻¹, ht⟩) :=
    Subtype.ext (by push_cast; field_simp; linear_combination heq)
  have := congrArg R e
  simp only [map_mul, map_pow, map_add, map_sub, map_one, R_inv_zero R bx ht] at this
  simp at this

theorem residue_inv_sq_mul_eq_one_of_slope_not_mem (R : V →+* L) [IsLocalHom R] (a : V) {m c x : K} (hm : m ∉ V) (hk : c * m⁻¹ ∈ V) (bx : x ∉ V)
    (heq : (m * x + c) ^ 2 = x * (x - 1) * (x - a)) : ∃ hw : m⁻¹ ^ 2 * x ∈ V, R ⟨_, hw⟩ = 1 := by
  have ht : x⁻¹ ∈ V := (V.mem_or_inv_mem x).resolve_left bx
  have hx0 : x ≠ 0 := by rintro rfl; exact bx V.zero_mem
  have hm0 : m ≠ 0 := by rintro rfl; exact hm V.zero_mem
  have Rt := R_inv_zero R bx ht
  have hw : m⁻¹ ^ 2 * x ∈ V := by
    rcases V.mem_or_inv_mem (m⁻¹ ^ 2 * x) with h | h
    · exact h
    · have e : (1 + ⟨c * m⁻¹, hk⟩ * ⟨x⁻¹, ht⟩) ^ 2 * (⟨_, h⟩ : V) = (1 - ⟨x⁻¹, ht⟩) * (1 - a * ⟨x⁻¹, ht⟩) :=
        Subtype.ext (by push_cast; field_simp; linear_combination heq)
      have := congrArg R e
      simp only [map_mul, map_pow, map_add, map_sub, map_one, Rt, mul_zero, add_zero, sub_zero, one_pow,
        one_mul] at this
      have := inv_mem_of R h (by rw [this]; exact one_ne_zero)
      rwa [inv_inv] at this
  refine ⟨hw, ?_⟩
  have e : (1 + ⟨c * m⁻¹, hk⟩ * ⟨x⁻¹, ht⟩) ^ 2 = (⟨_, hw⟩ : V) * ((1 - ⟨x⁻¹, ht⟩) * (1 - a * ⟨x⁻¹, ht⟩)) :=
    Subtype.ext (by push_cast; field_simp; linear_combination heq)
  have := congrArg R e
  simp only [map_mul, map_pow, map_add, map_sub, map_one, Rt, mul_zero, add_zero, sub_zero, one_pow,
    mul_one] at this
  exact this.symm

end PadicSections.G.LegendreReduction
