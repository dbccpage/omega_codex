import Gln.Functoriality.SmallRank.TraceFormula.TwistedClasses.SimultaneousDiagonalisation
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.LocalMatching
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryGeometricSide.CoefficientContinuity
section
open scoped TensorProduct
open Matrix Polynomial NumberField
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.UnitaryGeometricSide
theorem charpoly_tmul_eq_minpoly_map {E K B : Type} [Field E] [Field K] [Algebra E K] [Ring B] [Algebra E B] [FiniteDimensional E B] {N : ℕ}
    (f : K ⊗[E] B →ₐ[K] Matrix (Fin N) (Fin N) K) (hf : Function.Injective f) (b : B)
    (hN : (minpoly E b).natDegree = N) :
    (f (1 ⊗ₜ b)).charpoly = (minpoly E b).map (algebraMap E K) := by
  set M := f (1 ⊗ₜ b)
  have hM : M = ((f.restrictScalars E).comp Algebra.TensorProduct.includeRight) b := rfl
  have hq : minpoly K M ∣ (minpoly E b).map (algebraMap E K) := minpoly.dvd _ _ (by
    rw [aeval_map_algebraMap, hM, aeval_algHom_apply, minpoly.aeval, map_zero])
  have hint : IsIntegral K M := Algebra.IsIntegral.isIntegral M
  have hmon := minpoly.monic hint
  have hind : LinearIndependent K (fun i : Fin N => M ^ (i : ℕ)) := by
    have := (UnitaryBaseChange.AdelicMatching.indep_tmul (K := K) b hN).map' f.toLinearMap (LinearMap.ker_eq_bot.2 hf)
    have e : (fun i : Fin N => M ^ (i : ℕ)) = ⇑f.toLinearMap ∘ fun i : Fin N => (1 : K) ⊗ₜ[E] (b ^ (i : ℕ)) := by
      funext i
      simp [M, ← map_pow, Algebra.TensorProduct.tmul_pow]
    rw [e]; exact this
  have hd : N ≤ (minpoly K M).natDegree := by
    by_contra H
    push Not at H
    have e := aeval_eq_sum_range' H M
    rw [minpoly.aeval, Finset.sum_range (fun i => (minpoly K M).coeff i • M ^ i)] at e
    have := Fintype.linearIndependent_iff.1 hind (fun i => (minpoly K M).coeff i) e.symm ⟨_, H⟩
    rw [hmon.coeff_natDegree] at this
    exact one_ne_zero this
  have e : M.charpoly = minpoly K M := eq_of_monic_of_dvd_of_natDegree_le hmon (Matrix.charpoly_monic M)
    (Matrix.minpoly_dvd_charpoly M) (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; exact hd)
  have hmb : ((minpoly E b).map (algebraMap E K)).Monic :=
    (minpoly.monic (Algebra.IsIntegral.isIntegral b)).map _
  rw [e]
  exact (eq_of_monic_of_dvd_of_natDegree_le hmon hmb hq (by rw [natDegree_map, hN]; exact hd)).symm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} (A : UnitaryBaseChange.Arc (E := E) 𝔅 N)
theorem charpoly_psi (hN : 0 < N) (i : A.I) (b : 𝔅) (hd : (minpoly E b).natDegree = N) :
    (A.ψ i b).charpoly = (minpoly E b).map (A.φ i) := by
  letI := (A.φ i).toAlgebra
  obtain ⟨Ψ, hΨ⟩ := UnitaryBaseChange.Ct.exPsi A hN i
  have := charpoly_tmul_eq_minpoly_map (Ψ : ℂ ⊗[E] 𝔅 →ₐ[ℂ] Matrix (Fin N) (Fin N) ℂ) Ψ.injective b hd
  rw [AlgEquiv.coe_algHom, hΨ] at this
  exact this
end UnitaryBaseChange.UnitaryGeometricSide
end
end
section
open Polynomial NumberField
open scoped TensorProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.UnitaryGeometricSide
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} (A : UnitaryBaseChange.Arc (E := E) 𝔅 N)
theorem exists_basis_lcp_archimedean_eq_map (hN : 0 < N) (i : A.I) {ι : Type} [Fintype ι] [DecidableEq ι] (bE : Module.Basis ι E 𝔅) :
    ∃ bM : Module.Basis ι ℂ (Matrix (Fin N) (Fin N) ℂ), ∀ b, lcp bM (A.ψ i b) = (lcp bE b).map (A.φ i) := by
  letI := (A.φ i).toAlgebra
  obtain ⟨Ψ, hΨ⟩ := UnitaryBaseChange.Ct.exPsi A hN i
  refine ⟨(Algebra.TensorProduct.basis ℂ bE).map Ψ.toLinearEquiv, fun b => ?_⟩
  rw [← hΨ b]
  have := lcp_map_algEquiv (Algebra.TensorProduct.basis ℂ bE) Ψ ((1 : ℂ) ⊗ₜ[E] b)
  rw [AlgEquiv.toLinearEquiv] at this ⊢
  rw [this, lcp_one_tmul]; rfl
theorem continuous_lcp_coeff {R B ι : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [Ring B] [Algebra R B]
    [TopologicalSpace B] [IsTopologicalRing B] [Fintype ι] [DecidableEq ι] (bs : Module.Basis ι R B)
    (hc : ∀ i, Continuous (bs.coord i)) (j : ℕ) : Continuous fun b : B => (lcp bs b).coeff j := by
  have : Continuous fun b : B => Algebra.leftMulMatrix bs b := by
    refine continuous_pi fun a => continuous_pi fun c => ?_
    simp only [Algebra.leftMulMatrix_eq_repr_mul]
    exact (hc a).comp (continuous_id.mul continuous_const)
  exact (continuous_matrix_charpoly_coeff j).comp this
end UnitaryBaseChange.UnitaryGeometricSide
end
end
