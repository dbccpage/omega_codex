import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactFormsSpecialization.DegreeZeroSection
import Gln.AnabelianGeometry.Foundations.Curves.ExactFormsSpecialization.Part01

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv Matrix

theorem riemannRochSpanningFamily_independent {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω}
    (hC : C.IsCurveModel) (Q : Fin C.g → C.CurvePlace₂) (l : Fin C.g × Fin (p - 1) → C.F)
    (hl : IsRiemannRochSpanningFamily C (k0 K k Ω) p Q l) (a : Ω) (c : Fin C.g × Fin (p - 1) → Ω)
    (h : algebraMap Ω C.F a + ∑ m, c m • l m = 0) : a = 0 ∧ c = 0 := by
  obtain ⟨Δ⟩ := PadicSections.G.Mv.derivationStatement_holds p K k Ω hp hU C hC
  set U := B.LSp (p • C.PlaceSumDivisor₂ Q) with hUdef
  have hdim := finrank_riemannRochSpace_prime_smul hp hU hC Δ Q
  have h1U : (1 : C.F) ∈ U := by
    rw [hUdef, mem_riemannRochSpace_iff₂]
    intro V t ht
    rw [map_one, ← zpow_zero (V.1.valuation t)]
    refine (valuation_unif_zpow_le_iff₄ ht _ _).2 ?_
    have := sumOfPoints_nonneg C Q V
    simp only [Finsupp.smul_apply, nsmul_eq_mul, Finsupp.coe_zero, Pi.zero_apply] at this ⊢
    nlinarith
  let v : Option (Fin C.g × Fin (p - 1)) → U := fun o => match o with
    | none => ⟨1, h1U⟩
    | some m => ⟨l m, (hl.1 m).2⟩
  have hvspan : ⊤ ≤ Submodule.span Ω (Set.range v) := by
    rintro ⟨f, hf⟩ -
    obtain ⟨c₀, c', hc⟩ := hl.2 f hf
    have : (⟨f, hf⟩ : U) = c₀ • v none + ∑ m, c' m • v (some m) := by
      apply Subtype.ext
      simp only [v, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sum, hc, Algebra.smul_def, mul_one]
    rw [this]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨none, rfl⟩))
      (Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨some m, rfl⟩))
  have hvli : LinearIndependent Ω v := by
    apply linearIndependent_of_top_le_span_of_card_eq_finrank hvspan
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hdim]
    ring
  have hrel := Fintype.linearIndependent_iff.mp hvli
    (fun o => match o with | none => a | some m => c m) (by
      rw [Fintype.sum_option]
      apply Subtype.ext
      simp only [v, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sum, Submodule.coe_zero]
      rw [Algebra.smul_def, mul_one]
      exact h)
  exact ⟨hrel none, funext fun m => hrel (some m)⟩

theorem adjugate_formula_map_ringHom {R Ω : Type} [CommRing R] [CommRing Ω] (f : R →+* Ω) {g q : ℕ}
    (μ : Matrix (Fin g × Fin q) (Fin g × Fin (q - 1)) R)
    (σ : Fin g × Fin (q - 1) → Fin g × Fin q) (T : Fin g → Fin g × Fin q) :
    ((μ.submatrix σ id).det • (Matrix.of fun r ρ => if ρ = T r then (1 : R) else 0) -
      (μ.submatrix T id) * (μ.submatrix σ id).adjugate *
        (Matrix.of fun k ρ => if ρ = σ k then (1 : R) else 0)).map f =
    ((μ.map f).submatrix σ id).det • (Matrix.of fun r ρ => if ρ = T r then (1 : Ω) else 0) -
      ((μ.map f).submatrix T id) * ((μ.map f).submatrix σ id).adjugate *
        (Matrix.of fun k ρ => if ρ = σ k then (1 : Ω) else 0) := by
  have hA : f.mapMatrix (μ.submatrix σ id) = (μ.map f).submatrix σ id := rfl
  have hdet : f (μ.submatrix σ id).det = ((μ.map f).submatrix σ id).det := by
    rw [RingHom.map_det, hA]
  have hadj : ∀ i j, f ((μ.submatrix σ id).adjugate i j) = ((μ.map f).submatrix σ id).adjugate i j := by
    intro i j
    rw [← hA, ← RingHom.map_adjugate]; rfl
  ext r ρ
  simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply,
    Matrix.submatrix_apply, id, map_sub, map_mul, map_sum, smul_eq_mul, hdet, hadj]
  congr 1
  · split_ifs <;> simp
  · refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp

end PadicSections.G
