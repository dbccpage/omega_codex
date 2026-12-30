import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreCurve.PointReduction
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LegendreReduction
open PadicSections.G.LocalCurveModels
open WeierstrassCurve.Affine

variable {K L : Type} [Field K] [Field L] {V : ValuationSubring K}

theorem two_good (R : V →+* L) [IsLocalHom R] (a : V) {m c xi yi xj yj xk yk : K} (gi : xi ∈ V) (gj : xj ∈ V)
    (bk : xk ∉ V) (hyi : yi ∈ V) (hyj : yj ∈ V) (li : yi = m * xi + c) (lj : yj = m * xj + c)
    (lk : yk = m * xk + c) (ek : yk ^ 2 = xk * (xk - 1) * (xk - a))
    (e1 : xi + xj + xk = 1 + a + m ^ 2) (e2 : xi * xj + xi * xk + xj * xk = a - 2 * m * c) :
    R ⟨xi, gi⟩ = R ⟨xj, gj⟩ ∧ R ⟨yi, hyi⟩ = -R ⟨yj, hyj⟩ := by
  have heq : (m * xk + c) ^ 2 = xk * (xk - 1) * (xk - a) := by rw [← lk]; exact ek
  have hm : m ∉ V := by
    intro hm
    have hc : c ∈ V := by
      have : c = yi - m * xi := by linear_combination -li
      rw [this]; exact V.sub_mem hyi (V.mul_mem _ _ hm gi)
    exact bad_mV R a hm hc bk heq
  have hμ : m⁻¹ ∈ V := (V.mem_or_inv_mem m).resolve_left hm
  have Rμ := R_inv_zero R hm hμ
  have hm0 : m ≠ 0 := by rintro rfl; exact hm V.zero_mem
  constructor
  · have e : (⟨xi, gi⟩ : V) - ⟨xj, gj⟩ = ⟨m⁻¹, hμ⟩ * (⟨yi, hyi⟩ - ⟨yj, hyj⟩) :=
      Subtype.ext (by push_cast; field_simp; first | linear_combination li - lj | linear_combination lj - li)
    have := congrArg R e
    simp only [map_sub, map_mul, Rμ, zero_mul] at this
    exact sub_eq_zero.mp this
  · have hg : m * (yi + yj) = xi ^ 2 + xi * xj + xj ^ 2 - (1 + a) * (xi + xj) + a := by
      linear_combination m * li + m * lj - (xi + xj) * e1 + e2
    have e : (⟨yi, hyi⟩ : V) + ⟨yj, hyj⟩ = ⟨m⁻¹, hμ⟩ * ((⟨xi, gi⟩ : V) ^ 2 + ⟨xi, gi⟩ * ⟨xj, gj⟩ + ⟨xj, gj⟩ ^ 2
        - (1 + a) * (⟨xi, gi⟩ + ⟨xj, gj⟩) + a) :=
      Subtype.ext (by push_cast; field_simp; linear_combination hg)
    have := congrArg R e
    simp only [map_add, map_mul, Rμ, zero_mul] at this
    exact eq_neg_of_add_eq_zero_left this

theorem one_good (R : V →+* L) [IsLocalHom R] (a : V) {m c xi yi xj yj xk yk : K} (gi : xi ∈ V)
    (hyi : yi ∈ V) (bj : xj ∉ V) (bk : xk ∉ V) (li : yi = m * xi + c) (lj : yj = m * xj + c)
    (lk : yk = m * xk + c) (ej : yj ^ 2 = xj * (xj - 1) * (xj - a)) (ek : yk ^ 2 = xk * (xk - 1) * (xk - a))
    (e1 : xi + xj + xk = 1 + a + m ^ 2) : False := by
  have hj : (m * xj + c) ^ 2 = xj * (xj - 1) * (xj - a) := by rw [← lj]; exact ej
  have hk' : (m * xk + c) ^ 2 = xk * (xk - 1) * (xk - a) := by rw [← lk]; exact ek
  have c_eq : c = yi - m * xi := by linear_combination -li
  by_cases hm : m ∈ V
  · have hc : c ∈ V := by rw [c_eq]; exact V.sub_mem hyi (V.mul_mem _ _ hm gi)
    exact bad_mV R a hm hc bj hj
  have hμ : m⁻¹ ∈ V := (V.mem_or_inv_mem m).resolve_left hm
  have Rμ := R_inv_zero R hm hμ
  have hm0 : m ≠ 0 := by rintro rfl; exact hm V.zero_mem
  have hk : c * m⁻¹ ∈ V := by
    have : c * m⁻¹ = yi * m⁻¹ - xi := by rw [c_eq]; field_simp
    rw [this]; exact V.sub_mem (V.mul_mem _ _ hyi hμ) gi
  obtain ⟨wj, Rj⟩ := residue_inv_sq_mul_eq_one_of_slope_not_mem R a hm hk bj hj
  obtain ⟨wk, Rk⟩ := residue_inv_sq_mul_eq_one_of_slope_not_mem R a hm hk bk hk'
  have e : (⟨_, wj⟩ : V) + ⟨_, wk⟩ = ⟨m⁻¹, hμ⟩ ^ 2 * (1 + a - ⟨xi, gi⟩) + 1 :=
    Subtype.ext (by push_cast; field_simp; linear_combination e1)
  have := congrArg R e
  simp only [map_add, map_mul, map_pow, map_one, Rj, Rk, Rμ] at this
  have h10 : (1 : L) = 0 := by linear_combination this
  exact one_ne_zero h10

end PadicSections.G.LegendreReduction
