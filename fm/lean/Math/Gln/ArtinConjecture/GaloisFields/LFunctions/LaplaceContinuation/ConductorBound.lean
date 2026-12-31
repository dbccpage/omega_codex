import Gln.ArtinConjecture.GaloisFields.LFunctions.LaplaceContinuation.Assembly
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.a12_s3
open ArtinGalois.PW

theorem condGe_holds : ArtinGalois.AutomorphicHeckeAnalysis.CondGe := by
  intro k _ _ k' L K _ _ hS T π
  show 1 ≤ ArtinGalois.AutomorphicAnalyticInputs.cond π.out.1
  unfold ArtinGalois.AutomorphicAnalyticInputs.cond
  refine one_le_mul_of_one_le_of_one_le ?_ ?_
  · refine finprod_induction (fun x : ℝ => 1 ≤ x) le_rfl (fun x y hx hy => one_le_mul_of_one_le_of_one_le hx hy) fun v => ?_
    have hq : 1 ≤ RamanujanSelberg.q v := by
      unfold RamanujanSelberg.q
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot)
    exact one_le_pow₀ hq
  · refine Finset.prod_induction _ (fun x : ℝ => 1 ≤ x) (fun x y hx hy => one_le_mul_of_one_le_of_one_le hx hy) le_rfl
      fun τ _ => ?_
    refine Multiset.prod_induction (fun x : ℝ => 1 ≤ x) _ (fun x y hx hy => one_le_mul_of_one_le_of_one_le hx hy) le_rfl
      fun a ha => ?_
    obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 ha
    linarith [norm_nonneg z]

end ArtinGaloisProofs.a12_s3
