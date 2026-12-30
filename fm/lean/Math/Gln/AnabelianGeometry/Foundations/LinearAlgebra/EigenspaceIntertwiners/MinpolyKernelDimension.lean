import Mathlib
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.MinimalPolynomialKernel.DimensionBound
noncomputable section
open Polynomial IntermediateField Matrix

namespace PadicSections.G.MinpolyKernelDimension

variable {F L : Type} [Field F] [Field L] [Algebra F L] {n m : ℕ}

def nonzeroFunctional (K : IntermediateField F L) [FiniteDimensional F K] : K →ₗ[F] F :=
  (Module.finBasis F K).coord ⟨0, Module.finrank_pos⟩

theorem exists_nonzeroFunctional_ne_zero (K : IntermediateField F L) [FiniteDimensional F K] : ∃ x : K, nonzeroFunctional K x ≠ 0 :=
  ⟨Module.finBasis F K ⟨0, Module.finrank_pos⟩, by simp [nonzeroFunctional]⟩

def lv (K : IntermediateField F L) [FiniteDimensional F K] (n : ℕ) : (Fin n → K) →ₗ[F] (Fin n → F) :=
  LinearMap.pi fun j => nonzeroFunctional K ∘ₗ LinearMap.proj j

theorem functionalOnVector_apply (K : IntermediateField F L) [FiniteDimensional F K] (u : Fin n → K) (j : Fin n) :
    lv K n u j = nonzeroFunctional K (u j) := rfl

theorem lv_map_mulVec (K : IntermediateField F L) [FiniteDimensional F K] (Q : Matrix (Fin m) (Fin n) F)
    (u : Fin n → K) : lv K m (Q.map (algebraMap F K) *ᵥ u) = Q *ᵥ lv K n u := by
  funext i
  simp only [functionalOnVector_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]

theorem eq_zero_of_functional_mul_pow_eq_zero {θ : L} (hθ : IsIntegral F θ) (u : Fin n → F⟮θ⟯)
    (h : ∀ k : ℕ, (haveI := adjoin.finiteDimensional hθ; lv F⟮θ⟯ n (AdjoinSimple.gen F θ ^ k • u)) = 0) :
    u = 0 := by
  haveI := adjoin.finiteDimensional hθ
  by_contra hu
  obtain ⟨j, hj⟩ : ∃ j, u j ≠ 0 := by
    by_contra h'
    push Not at h'
    exact hu (funext h')
  have hall : ∀ x : F⟮θ⟯, nonzeroFunctional F⟮θ⟯ (x * u j) = 0 := by
    intro x
    set pb := adjoin.powerBasis hθ
    rw [← pb.basis.sum_repr x, Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [smul_mul_assoc, LinearMap.map_smul, pb.basis_eq_pow]
    have := congrFun (h i) j
    rw [functionalOnVector_apply] at this
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    rw [show pb.gen = AdjoinSimple.gen F θ from rfl, this, smul_zero]
  obtain ⟨y, hy⟩ := exists_nonzeroFunctional_ne_zero F⟮θ⟯
  apply hy
  have := hall (y * (u j)⁻¹)
  rwa [mul_assoc, inv_mul_cancel₀ hj, mul_one] at this

theorem finrank_ker_minpoly_le_mul_finrank_eigenspace (A : Matrix (Fin n) (Fin n) F) (K : IntermediateField F L) (μ : L) (hμ : μ ∈ K)
    (hi : IsIntegral F μ) (hK : Module.finrank F K = (minpoly F μ).natDegree) :
    Module.finrank F (LinearMap.ker (aeval (Matrix.toLin' A) (minpoly F μ))) ≤
      (minpoly F μ).natDegree * Module.finrank K (Module.End.eigenspace
        (Matrix.toLin' (A.map (algebraMap F K))) ⟨μ, hμ⟩) := by
  set g : K := ⟨μ, hμ⟩
  set P := minpoly F μ with hPdef
  set B := A.map (algebraMap F K)
  set E := Module.End.eigenspace (Matrix.toLin' B) g
  set V := LinearMap.ker (aeval (Matrix.toLin' A) P)
  have hd : 0 < P.natDegree := minpoly.natDegree_pos hi
  have hP : Irreducible P := minpoly.irreducible hi
  have : FiniteDimensional F K := Module.finite_of_finrank_pos (by omega)
  have hmg : minpoly F g = P := by
    rw [hPdef, ← minpoly.algebraMap_eq (algebraMap K L).injective g]
    rfl
  set PK := P.map (algebraMap F K) with hPK
  have hroot : PK.IsRoot g := by
    rw [IsRoot, hPK, eval_map, ← aeval_def, ← hmg]
    exact minpoly.aeval F g
  set Qp := PK /ₘ (X - C g)
  have hfac : (X - C g) * Qp = PK := mul_divByMonic_eq_iff_isRoot.mpr hroot
  have hQ0 : Qp ≠ 0 := by
    intro h
    rw [h, mul_zero] at hfac
    exact (Polynomial.map_ne_zero (minpoly.ne_zero hi)) hfac.symm
  have hQd : Qp.natDegree < P.natDegree := by
    rw [natDegree_divByMonic _ (monic_X_sub_C g), natDegree_X_sub_C, hPK, natDegree_map]
    omega
  have : Module.Finite F E := Module.Finite.trans K E
  have hPv : ∀ v : V, aeval (Matrix.toLin' B) PK (algebraMap F K ∘ (v : Fin n → F)) = 0 := by
    intro v
    rw [hPK, aeval_map_algebraMap, PadicSections.G.LtL_CNF.aeval_toLin_map_algebraMap_comp, v.2]
    funext i; simp
  have hmem : ∀ v : V, aeval (Matrix.toLin' B) Qp (algebraMap F K ∘ (v : Fin n → F)) ∈ E := by
    intro v
    have h := hPv v
    rw [← hfac, map_mul, Module.End.mul_apply, map_sub, aeval_X, aeval_C, LinearMap.sub_apply,
      Module.algebraMap_end_apply, sub_eq_zero] at h
    rw [Module.End.mem_eigenspace_iff]
    exact h
  let φ : V →ₗ[F] E :=
    { toFun := fun v => ⟨_, hmem v⟩
      map_add' := fun v w => by
        apply Subtype.ext
        simp only [Submodule.coe_add, Submodule.coe_add]
        rw [← map_add]
        congr 1
        funext i; simp
      map_smul' := fun c v => by
        apply Subtype.ext
        have hc : algebraMap F K ∘ (c • (v : Fin n → F)) =
            (algebraMap F K c) • (algebraMap F K ∘ (v : Fin n → F)) := by
          funext i; simp [Algebra.smul_def]
        simp only [RingHom.id_apply, SetLike.val_smul]
        rw [hc, LinearMap.map_smul, algebraMap_smul]
        rfl }
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    by_contra hv0
    have hv0' : (v : Fin n → F) ≠ 0 := fun h => hv0 (Subtype.ext h)
    have hz : aeval (Matrix.toLin' B) Qp (algebraMap F K ∘ (v : Fin n → F)) = 0 :=
      congrArg Subtype.val (LinearMap.mem_ker.mp hv)
    have hliK := (linearIndependent_algebraMap_comp_iff (S := K)).mpr
      (PadicSections.G.LtL_CNF.linearIndependent_pow_apply_of_irreducible A P hP v v.2 hv0')
    simp only [← PadicSections.G.LtL_CNF.toLin_map_pow_algebraMap_comp (L := K)] at hliK
    rw [aeval_eq_sum_range' hQd, LinearMap.sum_apply, Finset.sum_range] at hz
    simp only [LinearMap.smul_apply] at hz
    have hc := Fintype.linearIndependent_iff.mp hliK (fun i => Qp.coeff i) hz
    apply hQ0
    refine Polynomial.ext fun k => ?_
    by_cases hk : k < P.natDegree
    · simpa using hc ⟨k, hk⟩
    · rw [coeff_zero]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  calc Module.finrank F V ≤ Module.finrank F E := LinearMap.finrank_le_finrank_of_injective hinj
    _ = Module.finrank F K * Module.finrank K E := (Module.finrank_mul_finrank F K E).symm
    _ = P.natDegree * Module.finrank K E := by rw [hK]

end PadicSections.G.MinpolyKernelDimension
