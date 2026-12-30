import Gln.AnabelianGeometry.ProPGrothendieckConjecture.BigImage.LieAlgebraStatements

noncomputable section
namespace ProPGrothendieck.BigImage₂
open Matrix Finset Module ProPGrothendieck.MonodromyTensorLemmas.K
open scoped Kronecker
theorem mem_conjugationLieAlgebra_iff {K m : Type} [Field K] [Fintype m] [DecidableEq m] {S} {X : Matrix m m K} : X ∈ conjugationLieAlgebra S ↔ X ⊗ₖ 1 - 1 ⊗ₖ Xᵀ ∈ Submodule.span K ((fun a => a ⊗ₖ a.adjugateᵀ) '' S) := .rfl
theorem scalarOrFullLieAlgebraSpecializes_holds : ScalarOrFullLieAlgebraSpecializes := by
  intro K m _ _ _ _ h3 R _ _ _ S
  obtain ⟨o⟩ : Nonempty m := Fintype.card_pos_iff.1 (by omega)
  have iι := IsFractionRing.injective R K
  have := iι.isDomain
  let D (s : m × m) : Matrix (m × m) (m × m) R := single s.1 s.2 1 ⊗ₖ 1 - 1 ⊗ₖ (single s.1 s.2 1)ᵀ
  have d1 {k : Type} [Field k] (e : R →+* k) (X : Matrix m m k) : X ⊗ₖ 1 - 1 ⊗ₖ Xᵀ = ∑ s : m × m, X s.1 s.2 • (D s).map e := Matrix.ext fun a b => by
    simp [D, Matrix.sum_apply, mul_sub, single_apply, one_apply, apply_ite e, Fintype.sum_prod_type, ite_and]
  have d3 r : (D r).map (algebraMap R K) = single r.1 r.2 1 ⊗ₖ 1 - 1 ⊗ₖ (single r.1 r.2 1)ᵀ := by rw [d1 (algebraMap R K), Fintype.sum_eq_single r fun x n => by rw [single_apply_of_ne _ _ _ _ _ fun z => n (Prod.ext z.1.symm z.2.symm), zero_smul]]; simp
  have d2 {k : Type} [Field k] (e : R →+* k) : (fun a => a ⊗ₖ a.adjugateᵀ) '' ((·.map e) '' S) = (·.map e) '' ((fun a => a ⊗ₖ a.adjugateᵀ) '' S) := by
    simp only [Set.image_image]; exact Set.image_congr fun a _ => Matrix.ext fun x y => ((map_mul e ..).trans (congrArg _ (congrFun₂ (e.map_adjugate a) _ _))).symm
  simp only [SetLike.ext_iff, mem_conjugationLieAlgebra_iff, d2, Submodule.mem_top, iff_true]
  generalize (fun a : Matrix m m R => a ⊗ₖ a.adjugateᵀ) '' S = T
  have a : ∀ s, ∃ f ≠ (0 : R), (D s).map (algebraMap R K) ∈ Submodule.span K ((·.map (algebraMap R K)) '' T) → f • D s ∈ Submodule.span R T := fun s => (em' _).elim (fun n => ⟨1, one_ne_zero, (n · |>.elim)⟩) fun h =>
    let ⟨x, p⟩ := multiple_mem_span_of_mem_localization_span (nonZeroDivisors R) K _ _ h
    ⟨x, nonZeroDivisors.coe_ne_zero x, fun _ => (Submodule.apply_mem_span_image_iff_mem_span (f := (Algebra.linearMap R K).mapMatrix) (map_injective iι)).1 (by rw [map_smul]; exact p)⟩
  have b : ∀ s : m × m, ∃ f ≠ (0 : R), (∀ X : Matrix m m K, X ⊗ₖ 1 - 1 ⊗ₖ Xᵀ ∈ Submodule.span K ((·.map (algebraMap R K)) '' T) ↔ X ∈ K ∙ 1) → ∃ w : _ → R, (∀ t ∈ T, ∑ x : _ × _, w x * t x.1 x.2 = 0) ∧
      ∀ r, ∑ x : _ × _, w x * D r x.1 x.2 = f * ((if r = s then 1 else 0) - if s.1 = s.2 ∧ r = (o, o) then 1 else 0) := fun s => (em' _).elim (fun n => ⟨1, one_ne_zero, (n · |>.elim)⟩) fun h => by
    obtain ⟨μ, e⟩ := (LinearMap.range_dualMap_eq_dualAnnihilator_ker ((Submodule.span K ((·.map (algebraMap R K)) '' T)).mkQ ∘ₗ ((kroneckerBilinear (R := K)).flip 1 - kroneckerBilinear (R := K) 1 ∘ₗ (transposeLinearEquiv m m K K).toLinearMap))).ge
      ((Submodule.mem_dualAnnihilator (entryLinearMap K K s.1 s.2 - (1 : Matrix m m K) s.1 s.2 • entryLinearMap K K o o)).2 fun X u => by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ((h X).1 ((Submodule.Quotient.mk_eq_zero _).1 u)); simp [mul_comm])
    obtain ⟨q, u⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) fun x : _ × _ => (μ ∘ₗ Submodule.mkQ _) (single x.1 x.2 1)
    choose w u using u
    have v (t : Matrix (m × m) (m × m) R) : algebraMap R K (∑ x : _ × _, w x * t x.1 x.2) = algebraMap R K q * (μ ∘ₗ Submodule.mkQ _) (t.map (algebraMap R K)) := by
      rw [matrix_eq_sum_single (t.map _), ← Fintype.sum_prod_type', map_sum, map_sum, mul_sum]
      exact sum_congr rfl fun x _ => by rw [map_mul, u, Algebra.smul_def, mul_assoc, mul_comm _ (algebraMap R K (t _ _)), ← smul_eq_mul (algebraMap R K (t _ _)), ← map_smul, smul_single, smul_eq_mul, mul_one, map_apply]
    refine ⟨q, nonZeroDivisors.coe_ne_zero q, fun _ => ⟨w, fun t n => iι ((v t).trans (by simp [(Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (R := K) (Set.mem_image_of_mem (·.map (algebraMap R K)) n))])), fun r => iι ((v _).trans ?_)⟩⟩
    rw [map_mul, d3]
    exact congrArg _ ((LinearMap.congr_fun e _).trans (by by_cases z : s.1 = s.2 <;> simp [single_apply, Prod.ext_iff, ite_and, apply_ite (algebraMap R K), z, one_apply]))
  choose f f0 a using a
  choose g g0 b using b
  refine ⟨∏ s, f s * g s, prod_ne_zero_iff.2 fun s _ => mul_ne_zero (f0 s) (g0 s), fun k _ e n => ?_⟩
  simp only [map_prod, prod_ne_zero_iff, mem_univ, map_mul, mul_ne_zero_iff, forall_true_left] at n
  refine ⟨fun h X => ⟨fun u => Submodule.mem_span_singleton.2 ⟨X o o, Matrix.ext fun i j => ?_⟩, fun u => ?_⟩, fun h X => d1 e X ▸ sum_mem fun s _ => Submodule.smul_mem _ _ ((Submodule.smul_mem_iff _ (n s).1).1 ?_)⟩
  · obtain ⟨w, w1, w2⟩ := b (i, j) h
    let μ : Matrix (m × m) (m × m) k →ₗ[k] k := ∑ x : _ × _, e (w x) • entryLinearMap k k x.1 x.2
    have v (t : Matrix (m × m) (m × m) R) : μ (t.map e) = e (∑ x : _ × _, w x * t x.1 x.2) := by simp [μ]
    have : μ _ = 0 := (Submodule.span_le (p := μ.ker)).2 (Set.forall_mem_image.2 fun t o => (v t).trans (w1 t o ▸ e.map_zero)) u
    simp only [d1 e, map_sum μ, map_smul, v, w2, map_mul, smul_eq_mul, mul_left_comm _ (e _), ← mul_sum, mul_eq_zero, (n _).2, false_or] at this
    by_cases z : i = j <;> simpa [apply_ite e, mul_sub, z, sub_eq_zero, eq_comm] using this
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 u
    simp [smul_kronecker, kronecker_smul]
  have := a s (d3 s ▸ h _)
  rw [show e (f s) • (D s).map e = (f s • D s).map e from Matrix.ext fun _ _ => (map_mul ..).symm]
  exact Submodule.span_induction (fun t o => Submodule.subset_span ⟨t, o, rfl⟩) (by simp) (fun x y _ _ u v => Matrix.map_add e e.map_add x y ▸ add_mem u v)
    (fun c x _ u => (show e c • x.map e = (c • x).map e from Matrix.ext fun _ _ => (map_mul ..).symm) ▸ Submodule.smul_mem _ _ u) this
end ProPGrothendieck.BigImage₂
