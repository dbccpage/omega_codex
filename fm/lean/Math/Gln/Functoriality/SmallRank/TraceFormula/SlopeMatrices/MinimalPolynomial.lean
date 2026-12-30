import Gln.Functoriality.SmallRank.TraceFormula.SlopeMatrices.UltrametricLinearAlgebra
import Gln.Functoriality.SmallRank.Algebra.CentralSimpleAlgebras.ReducedNormAbsoluteValue
section
open Polynomial Matrix
open scoped TensorProduct
noncomputable section
namespace UnitarySimilitudeShimura.SlopeMinimalPolynomial

theorem ev_root {E L : Type} [Field E] [Field L] [Algebra E L] {n : ℕ} (M : Matrix (Fin n) (Fin n) L)
    (f : E[X]) (hf : aeval M f = 0) (z : L) (x : Fin n → L) (hx : x ≠ 0) (hM : M *ᵥ x = z • x) :
    aeval z f = 0 := by
  have hv : Module.End.HasEigenvector (Matrix.toLin' M) z x :=
    ⟨Module.End.mem_eigenspace_iff.2 (by simpa using hM), hx⟩
  have h1 := Module.End.aeval_apply_of_hasEigenvector (p := f.map (algebraMap E L)) hv
  have h2 : aeval (Matrix.toLin' M) (f.map (algebraMap E L)) = 0 := by
    rw [aeval_map_algebraMap]
    have := Polynomial.aeval_algHom_apply
      ((Matrix.toLinAlgEquiv' (R := L) (n := Fin n)).toAlgHom.restrictScalars E) M f
    rw [hf, map_zero] at this
    exact this
  rw [h2, LinearMap.zero_apply, eq_comm, smul_eq_zero, eval_map_algebraMap] at h1
  exact h1.resolve_right hx

end UnitarySimilitudeShimura.SlopeMinimalPolynomial
end
end
section
open Polynomial Matrix
open scoped TensorProduct
noncomputable section
namespace UnitarySimilitudeShimura.SlopeMinimalPolynomial
variable {E B L Γ : Type} [Field E] [CharZero E] [DivisionRing B] [Algebra E B] [FiniteDimensional E B]
  [Field L] [Algebra E L] [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) {n : ℕ}

theorem exists_monic_map_eq_charpoly (ψ : L ⊗[E] B ≃ₐ[L] Matrix (Fin (n + 1)) (Fin (n + 1)) L) (γ : B) :
    ∃ q : E[X], q.Monic ∧ q.map (algebraMap E L) = (ψ (1 ⊗ₜ γ)).charpoly := by
  have hn : IsUnit ((n + 1 : ℕ) : E) := DefiniteUnitaryGroup.unit_n E E (Nat.succ_pos n)
  have hL : IsUnit ((n + 1 : ℕ) : L) := DefiniteUnitaryGroup.unit_n E L (Nat.succ_pos n)
  have h1 := DefiniteUnitaryGroup.charpoly_mulLeft_of_algEquiv_matrix ψ ((1 : L) ⊗ₜ[E] γ)
  rw [DefiniteUnitaryGroup.charpoly_mulLeft_one_tmul] at h1
  obtain ⟨q, hq, hq2⟩ := DefiniteUnitaryGroup.root_desc (algebraMap E L) (algebraMap E L).injective hn (charpoly_monic _) h1.symm
  refine ⟨q, hq, DefiniteUnitaryGroup.root_uniq hL (hq.map _) (charpoly_monic _) ?_⟩
  rw [← Polynomial.map_pow, hq2, h1]

theorem deg (ψ : L ⊗[E] B ≃ₐ[L] Matrix (Fin (n + 1)) (Fin (n + 1)) L) (γ : B)
    (y d : Matrix (Fin (n + 1)) (Fin (n + 1)) L) (hy : IsUnit y.det) (he : ψ (1 ⊗ₜ γ) * y = y * d)
    (h0 : ∀ i, i ≠ 0 → d i 0 = 0) (hs : ∀ i j, i ≠ 0 → j ≠ 0 → v (d i j) < v (d 0 0)) :
    (minpoly E γ).natDegree = n + 1 ∧ (minpoly E γ).map (algebraMap E L) = d.charpoly := by
  set M := ψ (1 ⊗ₜ γ) with hMdef
  have hMd : M.charpoly = d.charpoly := by
    obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det y).2 hy
    have : M = y * d * y⁻¹ := by rw [← he, mul_assoc, Matrix.mul_nonsing_inv _ hy, mul_one]
    rw [this, ← hu, Matrix.charpoly_units_conj]
  obtain ⟨q, hq, hqM⟩ := exists_monic_map_eq_charpoly ψ γ
  let φ : B →ₐ[E] Matrix (Fin (n + 1)) (Fin (n + 1)) L :=
    (ψ.toAlgHom.restrictScalars E).comp Algebra.TensorProduct.includeRight
  have hφ : Function.Injective φ :=
    ψ.injective.comp (Algebra.TensorProduct.includeRight_injective (algebraMap E L).injective)
  have hφγ : φ γ = M := rfl
  have hqγ : aeval γ q = 0 := by
    apply hφ
    rw [map_zero, ← aeval_algHom_apply, hφγ, ← aeval_map_algebraMap L, hqM, aeval_self_charpoly]
  have hint : IsIntegral E γ := Algebra.IsIntegral.isIntegral γ
  have hmq : minpoly E γ ∣ q := minpoly.dvd E γ hqγ
  have hmM : aeval M (minpoly E γ) = 0 := by rw [← hφγ, aeval_algHom_apply, minpoly.aeval, map_zero]
  have hroot : aeval (d 0 0) (minpoly E γ) = 0 := by
    refine ev_root M _ hmM (d 0 0) (y *ᵥ Pi.single 0 1) ?_ ?_
    · intro h
      have := congrArg (fun x => y⁻¹ *ᵥ x) h
      simp only [mulVec_mulVec, Matrix.nonsing_inv_mul _ hy, one_mulVec, mulVec_zero] at this
      simpa using congrFun this 0
    · rw [mulVec_mulVec, he, ← mulVec_mulVec, mulVec_single_one, ← mulVec_smul]
      congr 1; funext i
      by_cases hi : i = 0
      · subst hi; simp
      · simp [h0 i hi, hi]
  have hsimp := UltrametricSlopeMatrices.simple v d h0 hs
  obtain ⟨h, rfl⟩ := hmq
  have hqd : (minpoly E γ * h).map (algebraMap E L) = d.charpoly := hqM.trans hMd
  have hh : h = 1 := by
    by_contra hne
    have hhm : h.Monic := Monic.of_mul_monic_left (minpoly.monic hint) hq
    have hdeg : h.degree ≠ 0 := fun e => hne (eq_one_of_monic_natDegree_zero hhm
      (natDegree_eq_of_degree_eq_some e))
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure L) h hdeg
    let f := IsScalarTower.toAlgHom E L (AlgebraicClosure L)
    let M' := f.mapMatrix M
    have hM' : M'.charpoly = (d.charpoly).map (algebraMap L (AlgebraicClosure L)) := by
      rw [← hMd, ← Matrix.charpoly_map]; rfl
    have hzc : M'.charpoly.eval z = 0 := by
      rw [hM', ← hqd, Polynomial.map_map, ← IsScalarTower.algebraMap_eq, eval_map_algebraMap,
        map_mul, hz, mul_zero]
    rw [eval_charpoly] at hzc
    obtain ⟨x, hx0, hx⟩ := (exists_mulVec_eq_zero_iff).2 hzc
    have hx' : M' *ᵥ x = z • x := by
      rw [sub_mulVec, sub_eq_zero] at hx
      rw [← hx]; simp [scalar_apply]
    have hmM' : aeval M' (minpoly E γ) = 0 := by
      rw [aeval_algHom_apply, hmM, map_zero]
    have hmz := ev_root M' _ hmM' z x hx0 hx'
    have hmin : minpoly E z = minpoly E γ :=
      (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) hmz (minpoly.monic hint)).symm
    have hmh : minpoly E γ ∣ h := hmin ▸ minpoly.dvd E z hz
    have hd2 : (X - C (d 0 0)) ^ 2 ∣ d.charpoly := by
      rw [← hqd]
      obtain ⟨g, hg⟩ := hmh
      have hX : X - C (d 0 0) ∣ (minpoly E γ).map (algebraMap E L) := by
        rw [dvd_iff_isRoot, IsRoot, eval_map_algebraMap]; exact hroot
      rw [hg, pow_two, Polynomial.map_mul, Polynomial.map_mul, ← mul_assoc]
      exact Dvd.dvd.mul_right (mul_dvd_mul hX hX) _
    exact hsimp hd2
  subst hh
  rw [mul_one] at hqd
  refine ⟨?_, hqd⟩
  have := congrArg natDegree hqd
  rwa [natDegree_map_eq_of_injective (algebraMap E L).injective, charpoly_natDegree_eq_dim,
    Fintype.card_fin] at this
end UnitarySimilitudeShimura.SlopeMinimalPolynomial
end
end
