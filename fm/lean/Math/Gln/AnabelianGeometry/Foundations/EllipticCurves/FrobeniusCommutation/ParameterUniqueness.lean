import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.FrobeniusCommutation.Coordinates
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
open WeierstrassCurve.Affine

section Qb

theorem point_eq_of_parameter_eq_of_one_lt_norm {l : ℕ} [Fact l.Prime] {lam : ℂ_[l]} (hlam : ‖lam‖ = 1) {P P' : Pt lam} {x y x' y' t : ℂ_[l]}
    (hP : HasAffineCoordinates₂ P x y) (hP' : HasAffineCoordinates₂ P' x' y') (ht : t ≠ 0) (hx : x = -t * y) (hx' : x' = -t * y') (h1 : 1 < ‖x‖) (h1' : 1 < ‖x'‖) :
    P = P' := by
  have e := legendre_equation_of_coords₂ hP
  have e' := legendre_equation_of_coords₂ hP'
  have hx0 : x ≠ 0 := by intro h; rw [h, norm_zero] at h1; linarith
  have hx0' : x' ≠ 0 := by intro h; rw [h, norm_zero] at h1'; linarith
  have q : x = t ^ 2 * ((x - 1) * (x - lam)) := by
    have h2 : x * (x - t ^ 2 * ((x - 1) * (x - lam))) = 0 := by
      have : x ^ 2 = t ^ 2 * y ^ 2 := by rw [hx]; ring
      rw [e] at this; linear_combination this
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd h hx0
    · linear_combination h
  have q' : x' = t ^ 2 * ((x' - 1) * (x' - lam)) := by
    have h2 : x' * (x' - t ^ 2 * ((x' - 1) * (x' - lam))) = 0 := by
      have : x' ^ 2 = t ^ 2 * y' ^ 2 := by rw [hx']; ring
      rw [e'] at this; linear_combination this
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd h hx0'
    · linear_combination h
  have hxx : x = x' := by
    by_contra hne
    have hs : t ^ 2 * (x + x' - 1 - lam) = 1 := by
      have h3 : (x - x') * (t ^ 2 * (x + x' - 1 - lam) - 1) = 0 := by linear_combination q' - q
      rcases mul_eq_zero.1 h3 with h | h
      · exact absurd (sub_eq_zero.1 h) hne
      · linear_combination h
    have hp : x * x' = lam := by
      have h4 : t ^ 2 * (x * x' - lam) = 0 := by linear_combination q + x * hs
      rcases mul_eq_zero.1 h4 with h | h
      · exact absurd ((pow_eq_zero_iff two_ne_zero).1 h) ht
      · linear_combination h
    have h5 : ‖x * x'‖ = 1 := by rw [hp, hlam]
    rw [norm_mul] at h5
    nlinarith
  have hyy : y = y' := by
    have h6 : t * (y - y') = 0 := by linear_combination hx - hx' - hxx
    rcases mul_eq_zero.1 h6 with h | h
    · exact absurd h ht
    · exact sub_eq_zero.1 h
  exact point_eq_of_coords_eq₂ hP (by rw [hxx, hyy]; exact hP')
end Qb

end PadicSections.G.LocalCurveModels
