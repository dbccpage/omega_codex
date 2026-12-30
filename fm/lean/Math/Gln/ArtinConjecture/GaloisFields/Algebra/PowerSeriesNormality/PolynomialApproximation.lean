import Mathlib
import Gln.ArtinConjecture.GaloisFields.Algebra.PowerSeriesNormality.CoefficientwiseMap

set_option autoImplicit false
noncomputable section

namespace ArtinGaloisProofs.TensorReducedCharP

open MvPowerSeries TensorProduct IsLocalRing

variable {O W : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]

theorem isLocalHom_of_map (f : O →+* W) (hf : (maximalIdeal O).map f = maximalIdeal W) :
    IsLocalHom f := by
  constructor
  intro a ha
  by_contra h
  have h1 : a ∈ maximalIdeal O := (mem_maximalIdeal a).mpr (mem_nonunits_iff.mpr h)
  have : f a ∈ maximalIdeal W := hf ▸ Ideal.mem_map_of_mem f h1
  exact (mem_nonunits_iff.mp ((mem_maximalIdeal _).mp this)) ha

theorem exists_gen : ∃ ϖ : O, maximalIdeal O = Ideal.span {ϖ} :=
  (IsPrincipalIdealRing.principal (maximalIdeal O)).principal

theorem alg_eq_zero_of_coeff {d : ℕ} {T : Type} [CommRing T] [Algebra (MvPowerSeries (Fin d) O) T]
    (hker : (maximalIdeal O).map (MvPowerSeries.C : O →+* MvPowerSeries (Fin d) O) ≤
      RingHom.ker (algebraMap (MvPowerSeries (Fin d) O) T))
    (u : MvPowerSeries (Fin d) O) (hu : ∀ m, coeff m u ∈ maximalIdeal O) :
    algebraMap _ T u = 0 := by
  obtain ⟨ϖ, hϖ⟩ := exists_gen (O := O)
  have hq : ∀ m, ∃ q, q * ϖ = coeff m u := fun m => by
    have := hu m
    rw [hϖ] at this
    exact Ideal.mem_span_singleton'.mp this
  choose q hq using hq
  have e : u = C ϖ * (show MvPowerSeries (Fin d) O from fun m => q m) := by
    ext m; rw [coeff_C_mul, ← hq m, mul_comm]; rfl
  have h0 : ϖ ∈ maximalIdeal O := by rw [hϖ]; exact Ideal.mem_span_singleton_self ϖ
  rw [e, map_mul, RingHom.mem_ker.mp (hker (Ideal.mem_map_of_mem _ h0)), zero_mul]

theorem alg_eq_of_res {d : ℕ} {T : Type} [CommRing T] [Algebra (MvPowerSeries (Fin d) O) T]
    (hker : (maximalIdeal O).map (MvPowerSeries.C : O →+* MvPowerSeries (Fin d) O) ≤
      RingHom.ker (algebraMap (MvPowerSeries (Fin d) O) T))
    (u v : MvPowerSeries (Fin d) O)
    (h : MvPowerSeries.map (residue O) u = MvPowerSeries.map (residue O) v) :
    algebraMap _ T u = algebraMap _ T v := by
  rw [← sub_eq_zero, ← map_sub]
  apply alg_eq_zero_of_coeff hker
  intro m
  rw [← residue_eq_zero_iff, map_sub, map_sub, ← coeff_map, ← coeff_map, h, sub_self]

theorem tmul_eq_zero_of_coeff (f : O →+* W) (hf : (maximalIdeal O).map f = maximalIdeal W)
    {d : ℕ} {T : Type} [CommRing T] [Algebra (MvPowerSeries (Fin d) O) T]
    [Algebra (MvPowerSeries (Fin d) O) (MvPowerSeries (Fin d) W)]
    (halg : algebraMap (MvPowerSeries (Fin d) O) (MvPowerSeries (Fin d) W) = MvPowerSeries.map f)
    (hker : (maximalIdeal O).map (MvPowerSeries.C : O →+* MvPowerSeries (Fin d) O) ≤
      RingHom.ker (algebraMap (MvPowerSeries (Fin d) O) T))
    (g : MvPowerSeries (Fin d) W) (hg : ∀ m, coeff m g ∈ maximalIdeal W) (t : T) :
    (g ⊗ₜ[MvPowerSeries (Fin d) O] t : MvPowerSeries (Fin d) W ⊗[MvPowerSeries (Fin d) O] T) = 0 := by
  obtain ⟨ϖ, hϖ⟩ := exists_gen (O := O)
  have hW : maximalIdeal W = Ideal.span {f ϖ} := by
    rw [← hf, hϖ, Ideal.map_span, Set.image_singleton]
  have hq : ∀ m, ∃ q, q * f ϖ = coeff m g := fun m => by
    have := hg m
    rw [hW] at this
    exact Ideal.mem_span_singleton'.mp this
  choose q hq using hq
  have e : g = (C ϖ : MvPowerSeries (Fin d) O) • (show MvPowerSeries (Fin d) W from fun m => q m) := by
    rw [Algebra.smul_def, halg, MvPowerSeries.map_C]
    ext m; rw [coeff_C_mul, ← hq m, mul_comm]; rfl
  have h0 : ϖ ∈ maximalIdeal O := by rw [hϖ]; exact Ideal.mem_span_singleton_self ϖ
  rw [e, smul_tmul, Algebra.smul_def, RingHom.mem_ker.mp (hker (Ideal.mem_map_of_mem _ h0)),
    zero_mul, tmul_zero]

theorem tmul_eq_of_res (f : O →+* W) (hf : (maximalIdeal O).map f = maximalIdeal W)
    {d : ℕ} {T : Type} [CommRing T] [Algebra (MvPowerSeries (Fin d) O) T]
    [Algebra (MvPowerSeries (Fin d) O) (MvPowerSeries (Fin d) W)]
    (halg : algebraMap (MvPowerSeries (Fin d) O) (MvPowerSeries (Fin d) W) = MvPowerSeries.map f)
    (hker : (maximalIdeal O).map (MvPowerSeries.C : O →+* MvPowerSeries (Fin d) O) ≤
      RingHom.ker (algebraMap (MvPowerSeries (Fin d) O) T))
    (g g' : MvPowerSeries (Fin d) W)
    (h : MvPowerSeries.map (residue W) g = MvPowerSeries.map (residue W) g') (t : T) :
    (g ⊗ₜ[MvPowerSeries (Fin d) O] t : MvPowerSeries (Fin d) W ⊗[MvPowerSeries (Fin d) O] T) =
      g' ⊗ₜ t := by
  rw [← sub_eq_zero, ← sub_tmul]
  apply tmul_eq_zero_of_coeff f hf halg hker
  intro m
  rw [← residue_eq_zero_iff, map_sub, map_sub, ← coeff_map, ← coeff_map, h, sub_self]

def residueSeriesLift {d : ℕ} (a : MvPowerSeries (Fin d) (ResidueField O)) : MvPowerSeries (Fin d) O :=
  fun m => Function.surjInv (residue_surjective (R := O)) (coeff m a)

theorem map_residue_lser {d : ℕ} (a : MvPowerSeries (Fin d) (ResidueField O)) :
    MvPowerSeries.map (residue O) (residueSeriesLift a) = a := by
  ext m; rw [coeff_map]; exact Function.surjInv_eq _ _

def psi {d : ℕ} {T : Type} [CommRing T] [Algebra (MvPowerSeries (Fin d) O) T]
    (hker : (maximalIdeal O).map (MvPowerSeries.C : O →+* MvPowerSeries (Fin d) O) ≤
      RingHom.ker (algebraMap (MvPowerSeries (Fin d) O) T)) :
    MvPowerSeries (Fin d) (ResidueField O) →+* T where
  toFun a := algebraMap _ T (residueSeriesLift a)
  map_one' := by
    rw [← map_one (algebraMap (MvPowerSeries (Fin d) O) T)]
    exact alg_eq_of_res hker _ _ (by rw [map_residue_lser, map_one])
  map_mul' a b := by
    show algebraMap _ T (residueSeriesLift (a * b)) = algebraMap _ T (residueSeriesLift a) * algebraMap _ T (residueSeriesLift b)
    rw [← map_mul]
    exact alg_eq_of_res hker _ _ (by rw [map_mul, map_residue_lser, map_residue_lser, map_residue_lser])
  map_zero' := by
    rw [← map_zero (algebraMap (MvPowerSeries (Fin d) O) T)]
    exact alg_eq_of_res hker _ _ (by rw [map_residue_lser, map_zero])
  map_add' a b := by
    show algebraMap _ T (residueSeriesLift (a + b)) = algebraMap _ T (residueSeriesLift a) + algebraMap _ T (residueSeriesLift b)
    rw [← map_add]
    exact alg_eq_of_res hker _ _ (by rw [map_add, map_residue_lser, map_residue_lser, map_residue_lser])

theorem psi_apply {d : ℕ} {T : Type} [CommRing T] [Algebra (MvPowerSeries (Fin d) O) T]
    (hker : (maximalIdeal O).map (MvPowerSeries.C : O →+* MvPowerSeries (Fin d) O) ≤
      RingHom.ker (algebraMap (MvPowerSeries (Fin d) O) T)) (a : MvPowerSeries (Fin d) (ResidueField O)) :
    psi hker a = algebraMap _ T (residueSeriesLift a) := rfl

theorem psi_res {d : ℕ} {T : Type} [CommRing T] [Algebra (MvPowerSeries (Fin d) O) T]
    (hker : (maximalIdeal O).map (MvPowerSeries.C : O →+* MvPowerSeries (Fin d) O) ≤
      RingHom.ker (algebraMap (MvPowerSeries (Fin d) O) T)) (a : MvPowerSeries (Fin d) O) :
    psi hker (MvPowerSeries.map (residue O) a) = algebraMap _ T a :=
  alg_eq_of_res hker _ _ (map_residue_lser _)

theorem hcomp_of (f : O →+* W) {d : ℕ}
    [Algebra (MvPowerSeries (Fin d) O) (MvPowerSeries (Fin d) W)]
    (halg : algebraMap (MvPowerSeries (Fin d) O) (MvPowerSeries (Fin d) W) = MvPowerSeries.map f)
    [Algebra (ResidueField O) (ResidueField W)]
    (hι : ∀ x : O, algebraMap (ResidueField O) (ResidueField W) (residue O x) = residue W (f x))
    (a : MvPowerSeries (Fin d) O) :
    MvPowerSeries.map (residue W) (algebraMap _ (MvPowerSeries (Fin d) W) a) =
      MvPowerSeries.map (algebraMap (ResidueField O) (ResidueField W)) (MvPowerSeries.map (residue O) a) := by
  ext m; simp [halg, coeff_map, hι]

theorem X_mem_max {d : ℕ} (i : Fin d) : (X i : MvPowerSeries (Fin d) O) ∈ maximalIdeal _ := by
  rw [mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
    MvPowerSeries.constantCoeff_X]
  exact not_isUnit_zero

theorem exists_poly_approx (f : O →+* W) {d : ℕ}
    [Algebra (MvPowerSeries (Fin d) O) (MvPowerSeries (Fin d) W)]
    (halg : algebraMap (MvPowerSeries (Fin d) O) (MvPowerSeries (Fin d) W) = MvPowerSeries.map f)
    (k : ℕ) (g : MvPowerSeries (Fin d) W) :
    ∃ P : MvPolynomial (Fin d) W, g - (P : MvPowerSeries (Fin d) W) ∈
      ((maximalIdeal (MvPowerSeries (Fin d) O)) ^ k • ⊤ : Submodule (MvPowerSeries (Fin d) O) (MvPowerSeries (Fin d) W)) := by
  induction k generalizing g with
  | zero => exact ⟨0, by rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]; exact Submodule.mem_top⟩
  | succ k ih =>
    obtain ⟨gs, hgs⟩ := exists_X_decomp g
    generalize constantCoeff g = c at hgs
    subst hgs
    choose Ps hPs using fun i => ih (gs i)
    refine ⟨MvPolynomial.C c + ∑ i, MvPolynomial.X i * Ps i, ?_⟩
    have hc : ((MvPolynomial.C c + ∑ i, MvPolynomial.X i * Ps i : MvPolynomial (Fin d) W) :
        MvPowerSeries (Fin d) W) = C c + ∑ i, X i * (Ps i : MvPowerSeries (Fin d) W) := by
      have := map_sum (MvPolynomial.coeToMvPowerSeries.ringHom (σ := Fin d) (R := W))
        (fun i => MvPolynomial.X i * Ps i) Finset.univ
      simp only [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_mul,
        MvPolynomial.coe_X] at this
      rw [MvPolynomial.coe_add, MvPolynomial.coe_C, this]
    have e : C c + ∑ i, X i * gs i - (C c + ∑ i, X i * (Ps i : MvPowerSeries (Fin d) W)) =
        ∑ i, (X i : MvPowerSeries (Fin d) O) • (gs i - (Ps i : MvPowerSeries (Fin d) W)) := by
      simp only [Algebra.smul_def, halg, MvPowerSeries.map_X, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [hc, e]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [pow_succ', Submodule.mul_smul]
    exact Submodule.smul_mem_smul (X_mem_max i) (hPs i)

end ArtinGaloisProofs.TensorReducedCharP
