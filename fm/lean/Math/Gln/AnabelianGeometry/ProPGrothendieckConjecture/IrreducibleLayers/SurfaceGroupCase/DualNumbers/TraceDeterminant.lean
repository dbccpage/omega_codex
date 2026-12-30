import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FoxMatrixStatements

noncomputable section
namespace ProPGrothendieck.IR
open Filter Topology Matrix DualNumber TrivSqZeroExt
section
variable {K D : Type} [Field K] [AddCommGroup D] [Module K D] {r : ℕ}
theorem snd_eq_zero_of_mul_det_eq_trace_pow_matrix (A Z : Matrix (Fin r) (Fin r) K) (s : K) (d : A.det ≠ 0) (M : Matrix (Fin r) (Fin r) K[ε])
    (h : M = A.map (algebraMap K _) + (ε : K[ε]) • (A * Z - Z * A + s • A).map (algebraMap K _)) (γ : K[ε]) (e : γ * M.det = M.trace ^ r) : γ.snd = 0 := by
  let f := (algebraMap K K[ε]).mapMatrix (m := Fin r)
  have e1 : (1 + (ε : K[ε]) • f Z) * (1 - (ε : K[ε]) • f Z) = 1 := by simp [mul_sub, add_mul, smul_smul]
  have e2 : M = (1 + ε * algebraMap K K[ε] s) • ((1 - (ε : K[ε]) • f Z) * f A * (1 + (ε : K[ε]) • f Z)) := by
    have : f (s • A) = algebraMap K K[ε] s • f A := by ext i j : 1; exact map_mul (algebraMap K K[ε]) _ _
    have k : (1 + ε * algebraMap K K[ε] s) * ε = ε := by rw [add_mul, mul_right_comm, eps_mul_eps, zero_mul, one_mul, add_zero]
    rw [h]
    show f A + (ε : K[ε]) • f _ = _
    simp only [map_add, map_sub, map_mul, this, mul_add, sub_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, add_smul, one_smul, smul_smul, k, eps_mul_eps, zero_smul, smul_zero]
    abel
  have e3 : IsUnit (1 + ε * algebraMap K K[ε] s) := isUnit_iff_isUnit_fst.2 (by simp)
  rw [e2, det_smul, trace_smul, trace_mul_cycle, e1, one_mul, det_mul, det_mul, mul_comm _ (det (1 + _)), ← mul_assoc (det _), ← det_mul, e1, det_one, one_mul, smul_eq_mul, mul_pow,
    Fintype.card_fin, mul_left_comm, (e3.pow r).mul_right_inj, ← RingHom.map_det, show trace (f A) = algebraMap K K[ε] A.trace from (AddMonoidHom.map_trace (algebraMap K K[ε]) A).symm, ← map_pow] at e
  simpa [algebraMap_eq_inl, d] using congrArg snd e
theorem snd_eq_zero_of_mul_det_eq_trace_pow_linearMap {Z H : Type} [AddCommGroup Z] [Module K[ε] Z] [Module K Z] [IsScalarTower K K[ε] Z] [AddCommGroup H] [Module K[ε] H] (π : Z →ₗ[K[ε]] H) (o : Function.Surjective π)
    (b : Module.Basis (Fin r) K[ε] H) (A : Module.End K[ε] H) (F : Z →ₗ[K] D) (U : D →ₗ[K] D) (W : Submodule K D) [FiniteDimensional K W] (w : Module.finrank K W ≤ r) (s : K)
    (h0 : ∀ z, π z = 0 → F z = 0) (h1 : ∀ z, F ((ε : K[ε]) • z) = 0 → π ((ε : K[ε]) • z) = 0) (h2 : ∀ z, F z ∈ W)
    (h3 : ∀ z, ∃ z', A (π z) = π z' ∧ U (F z') = F z + s • F ((ε : K[ε]) • z)) (γ : K[ε]) (e : γ * LinearMap.det A = LinearMap.trace _ _ A ^ r) : γ.snd = 0 := by
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property π b.equivFun.symm.toLinearMap o
  have t : ∀ v, π (σ v) = b.equivFun.symm v := LinearMap.congr_fun hσ
  set M := LinearMap.toMatrix b b A
  let G := F ∘ₗ σ.restrictScalars K
  have g : ∀ v, U (G (M *ᵥ v)) = G v + s • G ((ε : K[ε]) • v) := fun v => by
    obtain ⟨z, a, c⟩ := h3 (σ v)
    have : G (M *ᵥ v) = F z := sub_eq_zero.1 ((map_sub F _ _).symm.trans (h0 _ (by
      rw [map_sub, ← a, t, sub_eq_zero]
      refine (t _).trans (b.equivFun.symm_apply_eq.2 (.trans ?_ (LinearMap.toMatrix_mulVec_repr b b A _)))
      exact congrArg _ (b.equivFun.apply_symm_apply v).symm)))
    rw [this, c, ← map_smul σ]; rfl
  let i : (Fin r → K) →ₗ[K] Fin r → K[ε] := (Algebra.linearMap K _).compLeft _
  let j : (Fin r → K) →ₗ[K] Fin r → K[ε] := (inrHom K K).compLeft _
  have ij : ∀ v, (ε : K[ε]) • i v = j v := fun v => by ext k <;> simp [i, j, algebraMap_eq_inl]
  have jj : ∀ v, (ε : K[ε]) • j v = 0 := fun v => by rw [← ij, smul_smul, eps_mul_eps, zero_smul]
  have mi : ∀ v, M *ᵥ i v = i (M.map fst *ᵥ v) + j (M.map snd *ᵥ v) := fun v => by
    ext k <;> simp [i, j, algebraMap_eq_inl, mulVec, dotProduct, fst_sum, snd_sum, mul_comm]
  have mj : ∀ v, M *ᵥ j v = j (M.map fst *ᵥ v) := fun v => by rw [← ij, mulVec_smul, mi, smul_add, jj, add_zero, ij]
  have inj : Function.Injective (G ∘ₗ j) := (injective_iff_map_eq_zero _).2 fun v a => by
    have := h1 (σ (i v)) (by rw [← map_smul, ij]; exact a)
    rw [← map_smul, t, ij, map_eq_zero_iff _ b.equivFun.symm.injective] at this
    exact funext fun k => congrArg snd (congrFun this k)
  have rg : (G ∘ₗ j).range = W := Submodule.eq_of_le_of_finrank_le (by rintro _ ⟨v, rfl⟩; exact h2 _) (by rwa [LinearMap.finrank_range_of_inj inj, Module.finrank_fin_fun])
  obtain ⟨Y, hY⟩ := Module.projective_lifting_property (G ∘ₗ j).rangeRestrict ((G ∘ₗ i).codRestrict _ fun v => rg ▸ h2 _) (LinearMap.surjective_rangeRestrict _)
  have y : ∀ v, G (j (LinearMap.toMatrix' Y *ᵥ v)) = G (i v) := fun v => by
    rw [LinearMap.toMatrix'_mulVec]; exact congrArg Subtype.val (LinearMap.congr_fun hY v)
  have u : ∀ v, U (G (j (M.map fst *ᵥ v))) = G (j v) := fun v => by rw [← mj, g, jj, map_zero, smul_zero, add_zero]
  have d : IsUnit (M.map fst) := mulVec_injective_iff_isUnit.1 fun v v' a => inj ((u v).symm.trans ((congrArg (fun x => U (G (j x))) a).trans (u v')))
  refine snd_eq_zero_of_mul_det_eq_trace_pow_matrix (M.map fst) (LinearMap.toMatrix' Y) s ((isUnit_iff_isUnit_det _).1 d).ne_zero M ?_ γ (by rwa [LinearMap.det_toMatrix, ← LinearMap.trace_eq_matrix_trace])
  suffices M.map fst * LinearMap.toMatrix' Y - LinearMap.toMatrix' Y * M.map fst + s • M.map fst = M.map snd by
    rw [this]; ext k l <;> simp [algebraMap_eq_inl]
  refine ext_iff_mulVec.2 fun v => ?_
  obtain ⟨v', a⟩ := mulVec_surjective_iff_isUnit.2 d (LinearMap.toMatrix' Y *ᵥ (M.map fst *ᵥ v) + M.map snd *ᵥ v)
  have c := g (i v)
  rw [mi, map_add, ← y, ← map_add, ← map_add, ← a, u, ij, ← y, ← map_smul, ← map_smul, ← map_add, ← map_add] at c
  rw [inj c, mulVec_add, mulVec_smul] at a
  rw [add_mulVec, sub_mulVec, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_add_eq_add_sub, a, add_sub_cancel_left]
end
end ProPGrothendieck.IR
