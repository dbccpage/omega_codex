import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.InducedUnramified
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.LocalExactness
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.Z.Ind
open Polynomial Filter Function PartialLFunctionIdentity
variable {p : ℕ} [Fact p.Prime] {B : Base p} {G G₁ : Subgroup GQ} {ψ : GQ → ℂ_[p]} {π α : Form} {v : QPlace}

theorem le_natDegree (le : π.G ≤ B.E) (h : π.Unr v) : π.N ≤ (π.euler (π.pl v)).natDegree := by
  obtain ⟨V, par, u⟩ := h
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (LocalCorrespondence.lf (π.pl v)).W, LocalCorrespondence.LF.deg Φ = -1 := by
    obtain ⟨_, _, Φ, _, _, h, -⟩ := L.Fam.Partner.locWell.1 π (π.pl v) fun g h => B.imaginary (by
      simpa using (Subgroup.normal_of_index_eq_two B.index).mem_comm (le h))
    exact ⟨Φ, h⟩
  have top : ∀ c : ℂ, LinearMap.det (1 - c • Form.FC.frob V Φ) = (1 - c • V.ρ Φ).det := fun c => by
    rw [← LinearMap.det_toLin',
      ← LinearMap.det_conj _ (LinearEquiv.ofTop V.inertiaInvariantsKerMonodromy (by simp [LocalCorrespondence.WD.inertiaInvariantsKerMonodromy, u.1, u.2])), map_sub, map_smul, Matrix.toLin'_one]; rfl
  have e : π.euler (π.pl v) = ((((LocalCorrespondence.lf (π.pl v)).q : ℂ) ^ (-π.x : ℂ)) • V.ρ Φ).charpolyRev := Polynomial.funext fun t => by
    rw [par.eval_euler hΦ, top, Matrix.charpolyRev, ← coe_evalRingHom, RingHom.map_det]
    congr 1; ext i j; by_cases h : i = j <;> simp [h] <;> ring
  rw [e, ← Matrix.reverse_charpoly, reverse_natDegree, natTrailingDegree_eq_zero.2 (.inr (right_ne_zero_of_mul
    ((Matrix.det_eq_sign_charpoly_coeff _).symm.trans_ne ?_)))]
  · simp [Form.N]
  rw [Matrix.det_smul]
  exact mul_ne_zero (by simp [residueCard_place_eq_char_pow_resDeg, v.char_prime.ne_zero]) ((Matrix.isUnit_iff_isUnit_det _).1 ((Group.isUnit Φ).map V.ρ)).ne_zero

end ArtinSoluble.Z.Ind
