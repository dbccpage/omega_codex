import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.GradedFrames.Strictness
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.GradedFrames.ThreeWeights

noncomputable section
namespace ProPGrothendieck.SO.F
open PowerSeries Matrix ProPGrothendieck.SO.P
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (j : k⟦X⟧ →ₐ[k] Ω) {h r : ℕ} {Q : GeneratorValueData k h} {n : ℕ} {μ : Fin r → k} {p : Matrix (Fin h ⊕ Fin h) (Fin r) (PolynomialPowerSeries k⟦X⟧)} {q : Matrix (Fin r) (Fin h ⊕ Fin h) (PolynomialPowerSeries k⟦X⟧)} {B : Matrix (Fin r) (Fin r) (PolynomialPowerSeries k⟦X⟧)}
theorem map_C_eq_algebraMap (c : k) : j (C c) = algebraMap k Ω c := j.commutes c
theorem sq_q3 {S : Type} [CommRing S] (f : PolynomialPowerSeries k⟦X⟧ →+* S) (hf : f X = 0) (gq : Q.IsGradedCohomologyBasis 0 (n + 1) μ p q B) (y : Fin r → S) : q.map f *ᵥ (Q.B.map f *ᵥ (p.map f *ᵥ y)) = -(B.map f *ᵥ y) := by
  rw [← neg_mulVec, ← map_mul_map_mul_map_eq_neg_map f hf gq, ← mulVec_mulVec, ← mulVec_mulVec]
theorem lowest_part_kernel_image_mem_span_relation (ok : Q.IsCocycleOperatorPair 0 (n + 1)) (go : Q.IsGoodGeneratorPoint) (gq : Q.IsGradedCohomologyBasis 0 (n + 1) μ p q B) {u : Fin r → k} (e : B.map (sqe k) *ᵥ u = 0) :
    mu (sqe k ∘ Q.ξ) (p.map (sqe k) *ᵥ u) = 0 ∧ Q.B.map (sqe k) *ᵥ (p.map (sqe k) *ᵥ u) ∈ Submodule.span k {sqe k ∘ Q.ξ} := by
  have ey : sqe k ∘ (fun b => C (Polynomial.C (C (u b))) : Fin r → PolynomialPowerSeries k⟦X⟧) = u := funext fun b => by simp [sqe, e0]
  have z0 : mu Q.ξ (p *ᵥ fun b => C (Polynomial.C (C (u b)))) = 0 := mu_mulVec_eq_zero_of_columns (fun b => (gq.2.2.2.2.2 b).1) _
  obtain ⟨m0, hm⟩ := ok.2.2.2
  have z1 := congrArg (sqe k) (hm _ z0).2.1
  rw [sq_mu, map_comp_derivation_eq_neg_mulVec _ sq_x0.2, sq_mv, ey, map_zero] at z1
  obtain ⟨g, w⟩ := sq_k (sqe k) ok go.1 gq z1
  rw [mulVec_neg, sq_q3 _ sq_x0.2 gq, e, neg_zero, neg_zero, mulVec_zero, zero_add] at w
  have z2 := congrArg (sqe k) z0
  rw [sq_mu, sq_mv, ey, map_zero] at z2
  exact ⟨z2, Submodule.mem_span_singleton.2 ⟨-g, by rw [neg_smul, ← w, neg_neg]⟩⟩
theorem lowest_part_kernel_lifts (ok : Q.IsCocycleOperatorPair 0 (n + 1)) (go : Q.IsGoodGeneratorPoint) (gq : Q.IsGradedCohomologyBasis 0 (n + 1) μ p q B) (m : k) (u : Fin r → k) (hw : ∀ a, μ a ≠ m → u a = 0) (e : B.map (sqe k) *ᵥ u = 0) : algebraMap k Ω ∘ u ∈ sqV μ (B.map (j ∘ (e0 k⟦X⟧))) (m + 1) := by
  classical
  obtain ⟨z0, z1⟩ := lowest_part_kernel_image_mem_span_relation ok go gq e
  have G := go.2
  simp only [c0, sq_c0] at G
  obtain ⟨z, f, hz, d1, d2⟩ := (G _ z0).2 z1
  have x := sq_xi (e0 k⟦X⟧) ok gq sq_x0.1
  have v0 : ∀ t : PolynomialPowerSeries k⟦X⟧, X ∣ t → (e0 k⟦X⟧) t = 0 := fun t d => by
    have := map_dvd (e0 k⟦X⟧) d
    rwa [sq_x0.1, zero_dvd_iff] at this
  obtain ⟨g, w⟩ := sq_k (e0 k⟦X⟧) ok go.1 gq (z := (e0 k⟦X⟧) ∘ z) (by rw [← sq_mu, v0 _ d1])
  have bz : Q.B.map (e0 k⟦X⟧) *ᵥ ((e0 k⟦X⟧) ∘ z) = (e0 k⟦X⟧) f • ((e0 k⟦X⟧) ∘ Q.ξ) := by
    rw [← sq_mv]
    exact funext fun i => by simpa [sub_eq_zero] using v0 _ (d2 i)
  have by0 : B.map (e0 k⟦X⟧) *ᵥ (q.map (e0 k⟦X⟧) *ᵥ ((e0 k⟦X⟧) ∘ z)) = 0 := by
    have := congrArg (fun t => q.map (e0 k⟦X⟧) *ᵥ (Q.B.map (e0 k⟦X⟧) *ᵥ t)) w
    simp only [mulVec_add, mulVec_smul, x.1, x.2, bz, smul_zero, add_zero, sq_q3 (e0 k⟦X⟧) sq_x0.1 gq] at this
    exact neg_eq_zero.1 this.symm
  have y0 : constantCoeff ∘ (q.map (e0 k⟦X⟧) *ᵥ ((e0 k⟦X⟧) ∘ z)) = u := by
    rw [sq_mv, Matrix.map_map, ← Function.comp_assoc]
    show q.map (sqe k) *ᵥ (sqe k ∘ z) = u
    rw [hz, mulVec_mulVec, ← Matrix.map_mul, gq.2.1, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]
  have hp := sq_hp μ m (B.map (e0 k⟦X⟧)) (fun a b i nz => by
    rw [map_apply, coeff_eval_origin_eq_coeff] at nz
    have := gq.2.2.2.2.1 a b i 0 0 nz
    push_cast at this
    linear_combination this) _ by0
  have MY := sq_mv j (B.map (e0 k⟦X⟧)) (fun b => mk fun i : ℕ => if μ b = m + i then coeff i ((q.map (e0 k⟦X⟧) *ᵥ ((e0 k⟦X⟧) ∘ z)) b) else 0)
  rw [hp, Matrix.map_map] at MY
  refine ⟨algebraMap k Ω ∘ u - j ∘ (fun b => mk fun i : ℕ => if μ b = m + i then coeff i ((q.map (e0 k⟦X⟧) *ᵥ ((e0 k⟦X⟧) ∘ z)) b) else 0), fun b nz => by_contra fun c => nz ?_, by rw [mulVec_sub, ← MY, eq_comm, sub_eq_self]; exact funext fun _ => map_zero j⟩
  have : (mk fun i : ℕ => if μ b = m + i then coeff i ((q.map (e0 k⟦X⟧) *ᵥ ((e0 k⟦X⟧) ∘ z)) b) else 0) = C (u b) := PowerSeries.ext fun i => by
    rw [coeff_mk, coeff_C]
    cases i with
    | zero =>
      by_cases o : μ b = m
      · rw [if_pos (by simpa using o), if_pos rfl, ← congrFun y0 b]; simp
      · rw [if_neg (by simpa using o), if_pos rfl, hw b o]
    | succ i => rw [if_neg fun o => c ⟨i, by rw [o]; push_cast; ring⟩, if_neg i.succ_ne_zero]
  simp [this, map_C_eq_algebraMap]
theorem sq_of : StrictAtGoodPoint := fun k Ω _ _ _ _ j h r Q n μ p q B M ok go gq hM x => by
  subst hM
  refine sq_ab (B := B.map (sqe k)) ⟨fun a b nz => exists_weight_eq_add_succ_of_entry_ne_zero gq.2.2.2.2.1 fun o => nz (by simp [o]), fun a b o => ?_, fun a b nz => ⟨?_, sq_f3 ok go gq nz⟩, fun m u hw e => lowest_part_kernel_lifts j ok go gq m u hw e⟩ x
  · show j ((e0 k⟦X⟧) (B a b)) = algebraMap k Ω (sqe k (B a b))
    rw [← map_C_eq_algebraMap j]
    congr 1
    refine PowerSeries.ext fun i => ?_
    rw [coeff_eval_origin_eq_coeff, coeff_C]
    cases i with
    | zero => rw [if_pos rfl, sq_c0]
    | succ i =>
      rw [if_neg i.succ_ne_zero]
      by_contra nz
      have := gq.2.2.2.2.1 a b _ 0 0 nz
      push_cast at this
      exact Nat.cast_add_one_ne_zero (R := k) i (by linear_combination o - this)
  · have := gq.2.2.2.2.1 a b 0 0 0 (by rw [sq_c0]; exact nz)
    push_cast at this
    linear_combination this
end ProPGrothendieck.SO.F
