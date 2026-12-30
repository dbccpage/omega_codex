import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.KoszulLine.EulerOperator

namespace AbsoluteGrothendieck.OpenSubgroupModule.KoszulLine
open Polynomial
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

theorem k1_pow_comm (A : Module.End K V) (B : Module.End K W) (π : V →ₗ[K] W)
    (hc : ∀ x, π (A x) = B (π x)) (n : ℕ) (x : V) : π ((A ^ n) x) = (B ^ n) (π x) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Module.End.mul_apply, hc, ih, pow_succ', Module.End.mul_apply]

theorem k1_aeval_comm (A : Module.End K V) (B : Module.End K W) (π : V →ₗ[K] W)
    (hc : ∀ x, π (A x) = B (π x)) (P : K[X]) (x : V) : π (aeval A P x) = aeval B P (π x) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, LinearMap.add_apply, hP, hQ]
  | monomial n c =>
    simp only [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply, map_smul,
      k1_pow_comm A B π hc]

theorem k1_pow_eig (B : Module.End K W) (y : W) (w : K) (hy : B y = w • y) (n : ℕ) :
    (B ^ n) y = w ^ n • y := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hy, smul_smul, ← pow_succ]

theorem k1_aeval_eig (B : Module.End K W) (y : W) (w : K) (hy : B y = w • y) (P : K[X]) :
    aeval B P y = P.eval w • y := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, LinearMap.add_apply, hP, hQ, eval_add, add_smul]
  | monomial n c =>
    simp only [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply, k1_pow_eig B y w hy,
      smul_smul, eval_monomial]

theorem k1_eval_prod [DecidableEq K] (l : List K) (hl : l.Nodup) (w : K) :
    ((l.erase w).map (fun u => X - C u)).prod.eval w ≠ 0 := by
  rw [eval_list_prod, List.map_map]
  intro h0
  obtain ⟨u, hu, hu0⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp h0)
  simp only [Function.comp_apply, eval_sub, eval_X, eval_C, sub_eq_zero] at hu0
  exact ((List.Nodup.mem_erase_iff hl).mp hu).1 hu0.symm

theorem eval_prod_X_sub_C_ne_zero (l : List K) (w : K) (hw : w ∉ l) : (l.map (fun u => X - C u)).prod.eval w ≠ 0 := by
  rw [eval_list_prod, List.map_map]
  intro h0
  obtain ⟨u, hu, hu0⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp h0)
  simp only [Function.comp_apply, eval_sub, eval_X, eval_C, sub_eq_zero] at hu0
  exact hw (hu0 ▸ hu)

theorem k1_eig_lift (A : Module.End K V) (B : Module.End K W) (π : V →ₗ[K] W) (hπ : Function.Surjective π)
    (hc : ∀ x, π (A x) = B (π x)) (l : List K) (hl : l.Nodup)
    (hA : aeval A (l.map (fun u => X - C u)).prod = 0) (w : K) (y : W) (hy : B y = w • y) :
    ∃ x, A x = w • x ∧ π x = y := by
  classical
  obtain ⟨x0, rfl⟩ := hπ y
  by_cases hw : w ∈ l
  · have hPQ : (X - C w) * ((l.erase w).map (fun u => X - C u)).prod = (l.map (fun u => X - C u)).prod :=
      List.prod_map_erase _ hw
    set Q := ((l.erase w).map (fun u => X - C u)).prod
    refine ⟨(Q.eval w)⁻¹ • aeval A Q x0, ?_, ?_⟩
    · have h1 : aeval A ((X - C w) * Q) x0 = 0 := by rw [hPQ, hA]; rfl
      rw [map_mul, Module.End.mul_apply, map_sub, aeval_X, aeval_C, LinearMap.sub_apply, sub_eq_zero,
        Module.algebraMap_end_apply] at h1
      rw [map_smul, h1, smul_comm]
    · rw [map_smul, k1_aeval_comm A B π hc, k1_aeval_eig B _ w hy, smul_smul,
        inv_mul_cancel₀ (k1_eval_prod l hl w), one_smul]
  · refine ⟨0, by simp, ?_⟩
    have h1 := k1_aeval_comm A B π hc (l.map (fun u => X - C u)).prod x0
    rw [hA, LinearMap.zero_apply, map_zero, k1_aeval_eig B _ w hy] at h1
    rw [map_zero]
    exact ((smul_eq_zero.mp h1.symm).resolve_left (eval_prod_X_sub_C_ne_zero l w hw)).symm

end AbsoluteGrothendieck.OpenSubgroupModule.KoszulLine
