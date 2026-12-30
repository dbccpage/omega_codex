import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.Int.Basic
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.B3weyl

def intCastVectorLinearMap (ι : Type) : (ι → ℤ) →ₗ[ℤ] (ι → ℚ) where
  toFun y i := y i
  map_add' y y' := by ext i; simp
  map_smul' c y := by ext i; simp

theorem den_clear {ι : Type} [Fintype ι] [DecidableEq ι] (q : ι → ℚ) :
    ∃ (D : ℤ) (y : ι → ℤ), D ≠ 0 ∧ intCastVectorLinearMap ι y = (D : ℚ) • q := by
  refine ⟨∏ i, ((q i).den : ℤ), fun i => (∏ i' ∈ Finset.univ.erase i, ((q i').den : ℤ)) * (q i).num,
    Finset.prod_ne_zero_iff.2 fun i _ => by exact_mod_cast (q i).den_nz, ?_⟩
  ext i
  simp only [intCastVectorLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
  push_cast
  rw [← Finset.mul_prod_erase Finset.univ (fun i => ((q i).den : ℚ)) (Finset.mem_univ i)]
  have := Rat.mul_den_eq_num (q i)
  rw [← this]
  ring

theorem lattice {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ} (u : Fin d → ι → ℚ) :
    ∃ (r : ℕ) (b : Fin r → ι → ℤ) (Cm : Fin r → ι → ℤ),
      (∀ k l, ∑ i, Cm k i * b l i = if k = l then 1 else 0) ∧
      (∀ k, intCastVectorLinearMap ι (b k) ∈ Submodule.span ℚ (Set.range u)) ∧
      (∀ j, u j ∈ Submodule.span ℚ (Set.range fun k => intCastVectorLinearMap ι (b k))) := by
  let N : Submodule ℤ (ι → ℤ) := Submodule.comap (intCastVectorLinearMap ι) ((Submodule.span ℚ (Set.range u)).restrictScalars ℤ)
  obtain ⟨r, snf⟩ := Submodule.smithNormalForm (Pi.basisFun ℤ ι) N
  let b : Fin r → ι → ℤ := fun k => snf.bM (snf.f k)
  refine ⟨r, b, fun k i => snf.bM.repr (Pi.single i 1) (snf.f k), fun k l => ?_, fun k => ?_, fun j => ?_⟩
  · have hs : ∀ i : ι, (fun j => if i = j then (1 : ℤ) else 0) = Pi.single i 1 := fun i => by
      ext j; simp [Pi.single_apply, eq_comm]
    have e : ∑ i, snf.bM.repr (Pi.single i 1) (snf.f k) * b l i = snf.bM.repr (b l) (snf.f k) := by
      conv_rhs => rw [pi_eq_sum_univ (b l)]
      simp only [hs, map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply,
        smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [e]
    show snf.bM.repr (snf.bM (snf.f l)) (snf.f k) = _
    rw [Module.Basis.repr_self, Finsupp.single_apply]
    by_cases h : k = l
    · subst h; simp
    · rw [if_neg (fun e => h (snf.f.injective e).symm), if_neg h]
  · have h1 := (snf.bN k).2
    have hsnf := snf.snf k
    have ha : snf.a k ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hsnf
      exact snf.bN.ne_zero k (Subtype.ext hsnf)
    have h2 : intCastVectorLinearMap ι (snf.a k • b k) ∈ Submodule.span ℚ (Set.range u) := by
      rw [← hsnf]; exact h1
    rw [map_zsmul] at h2
    have h3 : intCastVectorLinearMap ι (b k) = ((snf.a k : ℚ))⁻¹ • ((snf.a k) • intCastVectorLinearMap ι (b k)) := by
      rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul, inv_mul_cancel₀ (by exact_mod_cast ha), one_smul]
    rw [h3]
    exact Submodule.smul_mem _ _ h2
  · obtain ⟨D, y, hD, hy⟩ := den_clear (u j)
    have hyN : y ∈ N := by
      show intCastVectorLinearMap ι y ∈ Submodule.span ℚ (Set.range u)
      rw [hy]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hsum := snf.bN.sum_repr ⟨y, hyN⟩
    have hy2 : y = ∑ k, (snf.bN.repr ⟨y, hyN⟩ k * snf.a k) • b k := by
      have := congrArg Subtype.val hsum
      simp only [Submodule.coe_sum, Submodule.coe_smul, snf.snf, smul_smul] at this
      exact this.symm
    have hc : intCastVectorLinearMap ι y ∈ Submodule.span ℚ (Set.range fun k => intCastVectorLinearMap ι (b k)) := by
      rw [hy2, map_sum]
      refine Submodule.sum_mem _ fun k _ => ?_
      rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℚ]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    rw [hy] at hc
    have : u j = ((D : ℚ))⁻¹ • ((D : ℚ) • u j) := by
      rw [smul_smul, inv_mul_cancel₀ (by exact_mod_cast hD), one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ hc

end ArtinGaloisProofs.B3weyl
