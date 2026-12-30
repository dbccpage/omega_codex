import Mathlib
import Gln.ArtinConjecture.GaloisFields.Algebra.PowerSeriesNormality.PolynomialApproximation

set_option autoImplicit false
noncomputable section

namespace ArtinGaloisProofs.TensorReducedCharP

open MvPowerSeries TensorProduct IsLocalRing

variable {O W : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]

theorem joint_inj (f : O →+* W) (hf : (maximalIdeal O).map f = maximalIdeal W)
    {d : ℕ} {T : Type} [CommRing T] [Algebra (MvPowerSeries (Fin d) O) T]
    [Module.Finite (MvPowerSeries (Fin d) O) T]
    [Algebra (MvPowerSeries (Fin d) O) (MvPowerSeries (Fin d) W)]
    (halg : algebraMap (MvPowerSeries (Fin d) O) (MvPowerSeries (Fin d) W) = MvPowerSeries.map f)
    (hker : (maximalIdeal O).map (MvPowerSeries.C : O →+* MvPowerSeries (Fin d) O) ≤
      RingHom.ker (algebraMap (MvPowerSeries (Fin d) O) T))
    [Algebra (ResidueField O) (ResidueField W)]
    (hι : ∀ x : O, algebraMap (ResidueField O) (ResidueField W) (residue O x) = residue W (f x))
    {ι : Type} (b : Module.Basis ι (ResidueField O) (ResidueField W))
    (x : MvPowerSeries (Fin d) W ⊗[MvPowerSeries (Fin d) O] T)
    (hx : ∀ i, Gam (MvPowerSeries.map (residue W)) (MvPowerSeries.map (residue O))
      (hcomp_of f halg hι) (psi hker) (psi_res hker) (b.coord i) x = 0) :
    x = 0 := by
  classical
  have := isLocalHom_of_map f hf
  let G : ι → (MvPowerSeries (Fin d) W ⊗[MvPowerSeries (Fin d) O] T →ₗ[MvPowerSeries (Fin d) O] T) :=
    fun i => Gam (MvPowerSeries.map (residue W)) (MvPowerSeries.map (residue O))
      (hcomp_of f halg hι) (psi hker) (psi_res hker) (b.coord i)
  let bt : ι → MvPowerSeries (Fin d) W := fun i => C (Function.surjInv (residue_surjective (R := W)) (b i))
  let ρ : Finset ι → MvPowerSeries (Fin d) W ⊗[MvPowerSeries (Fin d) O] T →
      MvPowerSeries (Fin d) W ⊗[MvPowerSeries (Fin d) O] T :=
    fun S y => ∑ i ∈ S, bt i ⊗ₜ G i y
  let N : ℕ → Submodule (MvPowerSeries (Fin d) O) (MvPowerSeries (Fin d) W ⊗[MvPowerSeries (Fin d) O] T) :=
    fun k => (maximalIdeal (MvPowerSeries (Fin d) O)) ^ k • ⊤
  have hpoly : ∀ (P : MvPolynomial (Fin d) W) (t : T) (S : Finset ι),
      (∀ m, (b.repr (residue W (P.coeff m))).support ⊆ S) →
      ρ S ((P : MvPowerSeries (Fin d) W) ⊗ₜ t) = (P : MvPowerSeries (Fin d) W) ⊗ₜ t := by
    intro P t S hS
    have e1 : ρ S ((P : MvPowerSeries (Fin d) W) ⊗ₜ t) = (∑ i ∈ S, residueSeriesLift (coeffwiseAddMap (b.coord i).toAddMonoidHom
        (MvPowerSeries.map (residue W) (P : MvPowerSeries (Fin d) W))) • bt i) ⊗ₜ t := by
      simp only [ρ, G, Gam_tmul, psi_apply, ← Algebra.smul_def, ← smul_tmul, sum_tmul]
    rw [e1]
    apply tmul_eq_of_res f hf halg hker
    have hrw : ∀ i, MvPowerSeries.map (residue W) (residueSeriesLift (coeffwiseAddMap (b.coord i).toAddMonoidHom
        (MvPowerSeries.map (residue W) (P : MvPowerSeries (Fin d) W))) • bt i) =
        MvPowerSeries.map (algebraMap _ _) (coeffwiseAddMap (b.coord i).toAddMonoidHom
          (MvPowerSeries.map (residue W) (P : MvPowerSeries (Fin d) W))) * C (b i) := by
      intro i
      rw [Algebra.smul_def, map_mul, hcomp_of f halg hι, map_residue_lser]
      simp only [bt, MvPowerSeries.map_C, Function.surjInv_eq]
    rw [map_sum]
    simp_rw [hrw]
    ext m
    rw [map_sum, coeff_map, MvPolynomial.coeff_coe]
    simp only [coeff_mul_C, coeff_map, coeff_cmap_eq_map_coeff, MvPolynomial.coeff_coe,
      LinearMap.toAddMonoidHom_coe]
    simp_rw [← Algebra.smul_def, Module.Basis.coord_apply]
    conv_rhs => rw [← b.linearCombination_repr (residue W (P.coeff m)), Finsupp.linearCombination_apply]
    exact (Finsupp.sum_of_support_subset _ (hS m) (fun i (a : ResidueField O) => a • b i)
      (fun i _ => zero_smul (ResidueField O) (b i))).symm
  have hsmall : ∀ k (Q : MvPowerSeries (Fin d) W) (t : T) (S : Finset ι),
      Q ∈ ((maximalIdeal (MvPowerSeries (Fin d) O)) ^ k • ⊤ :
        Submodule (MvPowerSeries (Fin d) O) (MvPowerSeries (Fin d) W)) →
      Q ⊗ₜ t - ρ S (Q ⊗ₜ t) ∈ N k := by
    intro k Q t S hQ
    have h1 : Q ⊗ₜ[MvPowerSeries (Fin d) O] t ∈ N k :=
      map_mem_smul_top ((TensorProduct.mk _ _ T).flip t) _ hQ
    refine sub_mem h1 (Submodule.sum_mem _ fun i _ => ?_)
    exact map_mem_smul_top (TensorProduct.mk _ _ T (bt i)) _ (map_mem_smul_top (G i) _ h1)
  have key : ∀ k y, ∃ S0 : Finset ι, ∀ S, S0 ⊆ S → y - ρ S y ∈ N k := by
    intro k y
    induction y using TensorProduct.induction_on with
    | zero => exact ⟨∅, fun S _ => by simp [ρ]⟩
    | tmul g t =>
      obtain ⟨P, hP⟩ := exists_poly_approx f halg k g
      refine ⟨P.support.biUnion (fun m => (b.repr (residue W (P.coeff m))).support), fun S hS => ?_⟩
      have hsupp : ∀ m, (b.repr (residue W (P.coeff m))).support ⊆ S := by
        intro m
        by_cases hm : m ∈ P.support
        · exact (Finset.subset_biUnion_of_mem
            (fun m => (b.repr (residue W (P.coeff m))).support) hm).trans hS
        · rw [MvPolynomial.notMem_support_iff.mp hm, map_zero, map_zero, Finsupp.support_zero]
          exact Finset.empty_subset _
      have e : g ⊗ₜ t - ρ S (g ⊗ₜ t) =
          ((g - P) ⊗ₜ t - ρ S ((g - P) ⊗ₜ t)) +
          ((P : MvPowerSeries (Fin d) W) ⊗ₜ t - ρ S ((P : MvPowerSeries (Fin d) W) ⊗ₜ t)) := by
        simp only [ρ, sub_tmul, map_sub, tmul_sub, Finset.sum_sub_distrib]; abel
      rw [e, hpoly P t S hsupp, sub_self, add_zero]
      exact hsmall k _ t S hP
    | add y z hy hz =>
      obtain ⟨S1, h1⟩ := hy
      obtain ⟨S2, h2⟩ := hz
      refine ⟨S1 ∪ S2, fun S hS => ?_⟩
      have e : y + z - ρ S (y + z) = (y - ρ S y) + (z - ρ S z) := by
        simp only [ρ, map_add, tmul_add, Finset.sum_add_distrib]; abel
      rw [e]
      exact add_mem (h1 S (Finset.union_subset_left hS)) (h2 S (Finset.union_subset_right hS))
  have hloc : ∀ a : MvPowerSeries (Fin d) O, a ∈ maximalIdeal _ →
      algebraMap _ (MvPowerSeries (Fin d) W) a ∈ maximalIdeal _ := by
    intro a ha
    rw [mem_maximalIdeal, mem_nonunits_iff] at ha ⊢
    intro hu; apply ha
    rw [halg, MvPowerSeries.isUnit_iff_constantCoeff, MvPowerSeries.constantCoeff_map] at hu
    rw [MvPowerSeries.isUnit_iff_constantCoeff]
    exact isUnit_of_map_unit f _ hu
  have hN : ∀ k, ∀ y ∈ N k, y ∈ ((maximalIdeal (MvPowerSeries (Fin d) W)) ^ k • ⊤ :
      Submodule (MvPowerSeries (Fin d) W) (MvPowerSeries (Fin d) W ⊗[MvPowerSeries (Fin d) O] T)) := by
    intro k
    have hle : N k ≤ (((maximalIdeal (MvPowerSeries (Fin d) W)) ^ k • ⊤ :
        Submodule (MvPowerSeries (Fin d) W) (MvPowerSeries (Fin d) W ⊗[MvPowerSeries (Fin d) O] T))).restrictScalars
          (MvPowerSeries (Fin d) O) := by
      rw [Submodule.smul_le]
      intro a ha z _
      rw [Submodule.restrictScalars_mem, ← algebraMap_smul (MvPowerSeries (Fin d) W) a z]
      refine Submodule.smul_mem_smul ?_ Submodule.mem_top
      have hm : Ideal.map (algebraMap _ (MvPowerSeries (Fin d) W)) (maximalIdeal (MvPowerSeries (Fin d) O)) ≤
          maximalIdeal _ := by
        rw [Ideal.map_le_iff_le_comap]; intro a ha; exact hloc a ha
      have := Ideal.mem_map_of_mem (algebraMap _ (MvPowerSeries (Fin d) W)) ha
      rw [Ideal.map_pow] at this
      exact Ideal.pow_right_mono hm k this
    exact fun y hy => hle hy
  have hK := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (R := MvPowerSeries (Fin d) W)
    (M := MvPowerSeries (Fin d) W ⊗[MvPowerSeries (Fin d) O] T) (I := maximalIdeal _)
    (maximalIdeal.isMaximal _).ne_top
  have hmem : x ∈ (⨅ k : ℕ, (maximalIdeal (MvPowerSeries (Fin d) W)) ^ k • ⊤ :
      Submodule (MvPowerSeries (Fin d) W) (MvPowerSeries (Fin d) W ⊗[MvPowerSeries (Fin d) O] T)) := by
    rw [Submodule.mem_iInf]
    intro k
    obtain ⟨S0, hS0⟩ := key k x
    have h1 := hS0 S0 (subset_refl _)
    have h2 : ρ S0 x = 0 := by simp [ρ, G, hx]
    rw [h2, sub_zero] at h1
    exact hN k x h1
  rw [hK] at hmem
  exact (Submodule.mem_bot _).mp hmem

end ArtinGaloisProofs.TensorReducedCharP
