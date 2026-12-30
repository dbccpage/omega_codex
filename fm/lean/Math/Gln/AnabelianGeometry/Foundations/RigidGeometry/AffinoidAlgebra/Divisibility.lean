import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.AffinoidAlgebra.CharpolyWeierstrass
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem eval_mem_subring_of_coeff_mem₂ {K : Type} [CommRing K] (A : Subring K) (g : Polynomial K) (hg : ∀ i, g.coeff i ∈ A)
    (x : K) (hx : x ∈ A) : g.eval x ∈ A := by
  rw [Polynomial.eval_eq_sum_range]
  exact A.sum_mem (fun i _ => A.mul_mem (hg i) (A.pow_mem hx i))

theorem affinoidDivisibility_of (hFd : IsUnitOfNonzeroOnDiscs) (hNz : AffinoidNonzeroOnDiscs) (hCw : AffinoidCharpolyRelation) : AffinoidDivisibility := by
  intro l _ Ω κ F _ _ _ _ b M k r D K _ τ C X k' x hc hA h0
  obtain ⟨w, g, m, hw, -, -, hg, he⟩ := hCw l Ω κ F b M k r D K τ C X k' x hc hA
  have hu : IsUnit x := hFd l r K C.toLr k' x hc (hNz l Ω κ F b M k r D K τ C X k' x hc hA h0)
  have hz : X.ex w + x * g.eval x = 0 := (hu.pow m).mul_right_eq_zero.1 he
  refine ⟨-(g.eval x), C.A.neg_mem (eval_mem_subring_of_coeff_mem₂ C.A g hg x hA), w, hw, ?_⟩
  rw [mul_neg, neg_eq_iff_eq_neg, ← sub_eq_zero, sub_neg_eq_add, add_comm]
  exact hz
end PadicSections.G.LocalCurveModels
