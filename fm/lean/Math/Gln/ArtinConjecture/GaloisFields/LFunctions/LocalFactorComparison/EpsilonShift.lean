import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Statement
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.LocalFactorComparisonTwist
open LocalCorrespondence

variable {x : LF} {n : ℕ}

lemma q_ne_zero (x : LF) : (x.q : ℂ) ≠ 0 := by
  have h : x.q ≠ 0 := by
    unfold LF.q
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact x.v.ne_bot
  exact_mod_cast h

lemma nrm_mul (z s : ℂ) (w : x.W) : LF.nrm z w * LF.nrm s w = LF.nrm (z + s) w := by
  unfold LF.nrm
  rw [← Complex.cpow_add _ _ (q_ne_zero x)]
  ring_nf

lemma nrm_deg0 (z : ℂ) (w : x.W) (h : LF.deg w = 0) : LF.nrm z w = 1 := by
  unfold LF.nrm; simp [h]

lemma inv_eq (U V : WD x n) (f : x.W → ℂ) (hU : ∀ w, U.ρ w = f w • V.ρ w)
    (hf : ∀ w, LF.deg w = 0 → f w = 1) : U.inv = V.inv := by
  unfold WD.inv
  refine iInf_congr fun w => iInf_congr fun h => ?_
  rw [hU w, hf w h, one_smul]

lemma monodromyInvariants_eq_of_unramified_twist (U V : WD x n) (f : x.W → ℂ) (hU : ∀ w, U.ρ w = f w • V.ρ w)
    (hf : ∀ w, LF.deg w = 0 → f w = 1) (hN : U.N = V.N) : U.inertiaInvariantsKerMonodromy = V.inertiaInvariantsKerMonodromy := by
  unfold WD.inertiaInvariantsKerMonodromy; rw [inv_eq U V f hU hf, hN]

lemma inverseLFactor_normTwist (U V : WD x n) (z : ℂ) (hU : ∀ w, U.ρ w = LF.nrm (-z) w • V.ρ w) (hN : U.N = V.N)
    (Φ : x.W) (s : ℂ) : U.WeilDeligneLFactorInv Φ s = V.WeilDeligneLFactorInv Φ (s + z * LF.deg Φ) := by
  have hf : ∀ w : x.W, LF.deg w = 0 → LF.nrm (-z) w = 1 := fun w h => nrm_deg0 _ w h
  unfold WD.WeilDeligneLFactorInv
  rw [monodromyInvariants_eq_of_unramified_twist U V _ hU hf hN, hU Φ, smul_smul]
  congr 3
  unfold LF.nrm
  rw [← Complex.cpow_add _ _ (q_ne_zero x)]
  ring_nf

lemma tr_nrm (U V : WD x n) (z s : ℂ) (hU : ∀ w, U.ρ w = LF.nrm (-z) w • V.ρ w) :
    U.tr * LF.nrm s = V.tr * LF.nrm (s - z) := by
  funext w
  simp only [Pi.mul_apply, WD.tr, hU w, Matrix.trace_smul, smul_eq_mul]
  rw [mul_comm (LF.nrm (-z) w), mul_assoc, nrm_mul]; ring_nf

lemma eps_shift (ε : EpsilonFactorFunction) (U V : WD x n) (z : ℂ) (hU : ∀ w, U.ρ w = LF.nrm (-z) w • V.ρ w) (hN : U.N = V.N)
    (Φ : x.W) (hΦ : LF.deg Φ = -1) (ψ : AddChar x.K Circle) (s : ℂ) :
    U.eps ε Φ ψ s = V.eps ε Φ ψ (s - z) := by
  have hf : ∀ w : x.W, LF.deg w = 0 → LF.nrm (-z) w = 1 := fun w h => nrm_deg0 _ w h
  have hq : -(x.q : ℂ) ^ (-s) • U.ρ Φ = -(x.q : ℂ) ^ (-(s - z)) • V.ρ Φ := by
    rw [hU Φ, smul_smul]
    congr 2
    unfold LF.nrm
    rw [hΦ, neg_mul, ← Complex.cpow_add _ _ (q_ne_zero x)]
    push_cast; ring_nf
  unfold WD.eps
  rw [tr_nrm U V z s hU, hq, inv_eq U V _ hU hf, monodromyInvariants_eq_of_unramified_twist U V _ hU hf hN]

end ArtinGaloisProofs.LocalFactorComparisonTwist
