import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace HasseDavenportLift

open Polynomial Finset

variable {F R : Type} [Field F] [CommRing R]

def lam (χ : MulChar F R) (ψ : AddChar F R) (f : F[X]) : R :=
  ψ (-(f.nextCoeff)) * χ ((-1) ^ f.natDegree * f.coeff 0)

theorem lam_mul (χ : MulChar F R) (ψ : AddChar F R) {f g : F[X]} (hf : f.Monic) (hg : g.Monic) :
    lam χ ψ (f * g) = lam χ ψ f * lam χ ψ g := by
  unfold lam
  rw [hf.nextCoeff_mul hg, hf.natDegree_mul hg, mul_coeff_zero, neg_add, AddChar.map_add_eq_mul,
    show ((-1 : F) ^ (f.natDegree + g.natDegree) * (f.coeff 0 * g.coeff 0)) =
      ((-1) ^ f.natDegree * f.coeff 0) * ((-1) ^ g.natDegree * g.coeff 0) by ring, map_mul]
  ring

theorem lam_one (χ : MulChar F R) (ψ : AddChar F R) : lam χ ψ 1 = 1 := by
  simp [lam, nextCoeff]

theorem lam_pow (χ : MulChar F R) (ψ : AddChar F R) {f : F[X]} (hf : f.Monic) (k : ℕ) :
    lam χ ψ (f ^ k) = lam χ ψ f ^ k := by
  induction k with
  | zero => simp [lam_one]
  | succ k ih => rw [pow_succ, lam_mul χ ψ (hf.pow k) hf, ih, pow_succ]

end HasseDavenportLift
end G
end PadicSections
