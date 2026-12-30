import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.Defectless.VanishingAtPoints
import Gln.AnabelianGeometry.Foundations.Valuations.Defectless.MonomialIndependence
noncomputable section
open Classical IntermediateField Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

theorem monomialSpan_orthonormalBasis_of_supremum (h0 : M0) (har : TensorSupNormAttained) (hb : SupNormIntegralityCriterion) : BoundedDegreeElementFamily := by
  intro l _ Ω κ F _ _ _ _ b M x P hX m
  rcases Nat.eq_zero_or_pos ((m + 1) * Module.finrank Ω⟮M.t⟯ F) with hN0 | hNpos
  · exact ⟨fun _ => 0, fun k => absurd k.2 (by omega), fun k => absurd k.2 (by omega),
      fun c _ ⟨k, _⟩ => absurd k.2 (by omega)⟩
  set n := Module.finrank Ω⟮M.t⟯ F with hn
  set N := (m + 1) * n with hN
  let eqv : Fin N ≃ Fin (m + 1) × Fin n := finProdFinEquiv.symm
  let G : Fin N → Polynomial (Polynomial Ω) := fun k => C (X ^ ((eqv k).1 : ℕ)) * X ^ ((eqv k).2 : ℕ)
  have hGev : ∀ k, EvalAtGenerators M x (G k) = M.t ^ ((eqv k).1 : ℕ) * x ^ ((eqv k).2 : ℕ) := by
    intro k; simp only [EvalAtGenerators, G, eval₂_mul, eval₂_C, eval₂_X_pow]; simp
  have hli : LinearIndependent Ω fun k => EvalAtGenerators M x (G k) := by
    have h := (linearIndependent_generator_monomials hX m).comp eqv eqv.injective
    convert h using 1; funext k; exact hGev k
  have hGW : ∀ k, EvalAtGenerators M x (G k) ∈ MonomialSpan₂ M x m := fun k =>
    Submodule.subset_span ⟨_, Nat.lt_succ_iff.1 (eqv k).1.2, _, (eqv k).2.2, hGev k⟩
  have hz : ∀ d : Fin N → Ω, (∀ p : Ω × Ω, IsIntegralPlanePoint b P p.1 p.2 →
      ∑ k, d k * EvalAtPoint (G k) p.1 p.2 = 0) → d = 0 := by
    intro d hd
    have h1 := evalAtGenerators_eq_zero_of_forall_point h0 hb M x P hX (∑ k, C (C (d k)) * G k) (fun c ξ hp => by
      rw [evalAtPoint_sum_C_mul]; exact hd (c, ξ) hp)
    rw [evalAtGenerators_sum_C_mul] at h1
    funext k
    exact Fintype.linearIndependent_iff.1 hli d (by simpa [Algebra.smul_def] using h1) k
  obtain ⟨p0, hp0, hdet0⟩ := exists_points_det_ne_zero (fun p : Ω × Ω => IsIntegralPlanePoint b P p.1 p.2)
    (fun p k => EvalAtPoint (G k) p.1 p.2) hz
  let j0 : Fin N := ⟨0, hNpos⟩
  let g : Equiv.Perm (Fin N) → Fin N → Polynomial (Polynomial Ω) := fun σ j =>
    if j = j0 then C (C ((Equiv.Perm.sign σ : ℤ) : Ω)) * G (σ j) else G (σ j)
  have hdet : ∀ c ξ : Fin N → Ω, ∑ σ, ∏ j, EvalAtPoint (g σ j) (c j) (ξ j) =
      (Matrix.of fun k j => EvalAtPoint (G k) (c j) (ξ j)).det := by
    intro c ξ
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have e1 : ∀ j, EvalAtPoint (g σ j) (c j) (ξ j) =
        (if j = j0 then ((Equiv.Perm.sign σ : ℤ) : Ω) else 1) * EvalAtPoint (G (σ j)) (c j) (ξ j) := by
      intro j; simp only [g]; split_ifs
      · rw [evalAtPoint_mul, evalAtPoint_C_C]
      · rw [one_mul]
    rw [Finset.prod_congr rfl fun j _ => e1 j, Finset.prod_mul_distrib]
    simp [Units.smul_def, zsmul_eq_mul]
  obtain ⟨cs, ξs, hpts, hmax⟩ := har l Ω κ F b M x P hX N (Equiv.Perm (Fin N)) g
  simp only [hdet] at hmax
  set A := Matrix.of fun k j => EvalAtPoint (G k) (cs j) (ξs j) with hA
  have hAdelicDetProperties : A.det ≠ 0 := by
    intro h
    have h1 := hmax (fun j => (p0 j).1) (fun j => (p0 j).2) hp0
    rw [h, map_zero, norm_zero] at h1
    exact hdet0 ((map_eq_zero b.j).1 (norm_le_zero_iff.1 h1))
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.2 hAdelicDetProperties
  let H : Fin N → Polynomial (Polynomial Ω) := fun i => ∑ k, C (C (A⁻¹ i k)) * G k
  have hZetaIntegrand_arch_mul_finite : ∀ i c ξ, EvalAtPoint (H i) c ξ = ∑ k, A⁻¹ i k * EvalAtPoint (G k) c ξ := fun i c ξ =>
    evalAtPoint_sum_C_mul c ξ _ _ _
  have hcr : ∀ (v : Fin N → Ω) i, ∑ k, A⁻¹ i k * v k = (A.det)⁻¹ * (A.updateCol i v).det := by
    intro v i
    have h1 : Matrix.mulVec A⁻¹ v i = ∑ k, A⁻¹ i k * v k := rfl
    rw [← h1, Matrix.inv_def, Matrix.smul_mulVec, ← Matrix.cramer_eq_adjugate_mulVec,
      Pi.smul_apply, Matrix.cramer_apply, smul_eq_mul, Ring.inverse_eq_inv']
  have hbound : ∀ i c ξ, IsIntegralPlanePoint b P c ξ → ‖b.j (EvalAtPoint (H i) c ξ)‖ ≤ 1 := by
    intro i c ξ hp
    rw [hZetaIntegrand_arch_mul_finite, hcr]
    have hupd : A.updateCol i (fun k => EvalAtPoint (G k) c ξ) =
        Matrix.of fun k j => EvalAtPoint (G k) (Function.update cs i c j) (Function.update ξs i ξ j) := by
      ext k j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj, Function.update_of_ne, hA]
    rw [hupd, map_mul, map_inv₀, norm_mul, norm_inv]
    have hpos : 0 < ‖b.j A.det‖ := norm_pos_iff.2 ((map_ne_zero b.j).2 hAdelicDetProperties)
    rw [inv_mul_le_one₀ hpos]
    apply hmax
    intro j
    by_cases hj : j = i
    · subst hj; simpa using hp
    · simpa [Function.update_of_ne hj] using hpts j
  have hδ : ∀ i j, EvalAtPoint (H i) (cs j) (ξs j) = (1 : Matrix (Fin N) (Fin N) Ω) i j := by
    intro i j
    rw [hZetaIntegrand_arch_mul_finite, ← Matrix.nonsing_inv_mul A hAu, Matrix.mul_apply]
    rfl
  refine ⟨fun i => EvalAtGenerators M x (H i), ?_, ?_, ?_⟩
  · intro i
    show EvalAtGenerators M x (∑ k, C (C (A⁻¹ i k)) * G k) ∈ _
    rw [evalAtGenerators_sum_C_mul]
    exact Submodule.sum_mem _ fun k _ => by
      rw [← Algebra.smul_def]; exact Submodule.smul_mem _ _ (hGW k)
  · intro i i'
    exact (hb l Ω κ F b M x P hX (H i)).1 (hbound i) i'
  · intro c hc ⟨k0, hk0⟩
    by_contra hno
    push Not at hno
    have hmemV : ∀ i, ∑ k, algebraMap Ω F (c k) * EvalAtGenerators M x (H k) ∈ M.V i := by
      intro i
      have hG : LiesOverGaussPoint₂ b M.t (M.V i) := (M.ff.2.2.2 _).2 ⟨i, rfl⟩
      exact sum_mem fun k _ => mul_mem ((hG.1 (c k)).2 ((b.ok.2.2.1 (c k)).2 (hc k)))
        ((hb l Ω κ F b M x P hX (H k)).1 (hbound k) i)
    have hlt : ∀ i, (M.V i).valuation (∑ k, algebraMap Ω F (c k) * EvalAtGenerators M x (H k)) < 1 :=
      fun i => lt_of_le_of_ne (((M.V i).valuation_le_one_iff _).2 (hmemV i)) (hno i)
    rw [← evalAtGenerators_sum_C_mul] at hlt
    have h2 := (hb l Ω κ F b M x P hX _).2 hlt (cs k0) (ξs k0) (hpts k0)
    rw [evalAtPoint_sum_C_mul] at h2
    simp only [hδ, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] at h2
    rw [hk0] at h2; exact lt_irrefl _ h2

end PadicSections.G.LocalCurveModels
