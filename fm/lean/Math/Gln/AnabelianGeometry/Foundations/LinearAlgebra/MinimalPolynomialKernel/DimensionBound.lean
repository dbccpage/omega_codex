import Mathlib
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.MinimalPolynomialKernel.EigenspaceBaseChange
noncomputable section
open Polynomial IntermediateField

namespace PadicSections.G.LtL_CNF

variable {F L : Type} [Field F] [Field L] [Algebra F L] {n : ℕ}

theorem eq_zero_of_natDegree_lt_of_aeval_apply_eq_zero (A : Matrix (Fin n) (Fin n) F) (P : F[X]) (hP : Irreducible P) (v : Fin n → F)
    (hv : aeval (Matrix.toLin' A) P v = 0) (hv0 : v ≠ 0) (G : F[X]) (hG : G.natDegree < P.natDegree)
    (hGv : aeval (Matrix.toLin' A) G v = 0) : G = 0 := by
  by_contra hG0
  have hndvd : ¬ P ∣ G := fun h => by
    have := natDegree_le_of_dvd h hG0
    omega
  obtain ⟨a, b, hab⟩ := (hP.coprime_iff_not_dvd.2 hndvd)
  apply hv0
  have h1 := congrArg (fun q => aeval (Matrix.toLin' A) q v) hab
  simp only [map_add, map_mul, map_one, LinearMap.add_apply, Module.End.mul_apply, hv, hGv,
    map_zero, add_zero, Module.End.one_apply] at h1
  exact h1.symm

theorem linearIndependent_pow_apply_of_irreducible (A : Matrix (Fin n) (Fin n) F) (P : F[X]) (hP : Irreducible P) (v : Fin n → F)
    (hv : aeval (Matrix.toLin' A) P v = 0) (hv0 : v ≠ 0) :
    LinearIndependent F (fun i : Fin P.natDegree => (Matrix.toLin' A ^ (i : ℕ)) v) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  set G : F[X] := ∑ i : Fin P.natDegree, C (c i) * X ^ (i : ℕ) with hGdef
  have hGv : aeval (Matrix.toLin' A) G v = 0 := by
    rw [← hc, hGdef, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, aeval_C, map_pow, aeval_X, Module.End.mul_apply, Module.algebraMap_end_apply]
  have hG : G = 0 := by
    by_cases hG0 : G = 0
    · exact hG0
    · refine eq_zero_of_natDegree_lt_of_aeval_apply_eq_zero A P hP v hv hv0 G ?_ hGv
      rw [natDegree_lt_iff_degree_lt hG0]
      exact degree_sum_fin_lt c
  intro i
  have := congrArg (fun q => q.coeff (i : ℕ)) hG
  simpa [hGdef, finsetSum_coeff, coeff_C_mul, coeff_X_pow, Fin.val_inj] using this


theorem finrank_ker_aeval_minpoly_le (A : Matrix (Fin n) (Fin n) F) (θ : L) (hθ : IsIntegral F θ) :
    Module.finrank F (LinearMap.ker (aeval (Matrix.toLin' A) (minpoly F θ))) ≤
      (minpoly F θ).natDegree * Module.finrank F⟮θ⟯ (Module.End.eigenspace
        (Matrix.toLin' (A.map (algebraMap F F⟮θ⟯))) (AdjoinSimple.gen F θ)) := by
  set K := F⟮θ⟯
  set g := AdjoinSimple.gen F θ
  set P := minpoly F θ with hPdef
  set B := A.map (algebraMap F K)
  set E := Module.End.eigenspace (Matrix.toLin' B) g
  set V := LinearMap.ker (aeval (Matrix.toLin' A) P)
  have hd : 0 < P.natDegree := minpoly.natDegree_pos hθ
  have hP : Irreducible P := minpoly.irreducible hθ
  set PK := P.map (algebraMap F K) with hPK
  have hroot : PK.IsRoot g := by
    rw [IsRoot, hPK, eval_map, ← aeval_def, hPdef, ← IntermediateField.minpoly_gen]
    exact minpoly.aeval F g
  set Qp := PK /ₘ (X - C g)
  have hfac : (X - C g) * Qp = PK := mul_divByMonic_eq_iff_isRoot.mpr hroot
  have hQ0 : Qp ≠ 0 := by
    intro h
    rw [h, mul_zero] at hfac
    exact (Polynomial.map_ne_zero (minpoly.ne_zero hθ)) hfac.symm
  have hQd : Qp.natDegree < P.natDegree := by
    rw [natDegree_divByMonic _ (monic_X_sub_C g), natDegree_X_sub_C, hPK, natDegree_map]
    omega
  have : FiniteDimensional F K := IntermediateField.adjoin.finiteDimensional hθ
  have : Module.Finite F E := Module.Finite.trans K E
  have hPv : ∀ v : V, aeval (Matrix.toLin' B) PK (algebraMap F K ∘ (v : Fin n → F)) = 0 := by
    intro v
    rw [hPK, aeval_map_algebraMap, aeval_toLin_map_algebraMap_comp, v.2]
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
    have hliK := (linearIndependent_algebraMap_comp_iff (S := K)).mpr (linearIndependent_pow_apply_of_irreducible A P hP v v.2 hv0')
    simp only [← toLin_map_pow_algebraMap_comp (L := K)] at hliK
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
    _ = P.natDegree * Module.finrank K E := by rw [IntermediateField.adjoin.finrank hθ]

end PadicSections.G.LtL_CNF
