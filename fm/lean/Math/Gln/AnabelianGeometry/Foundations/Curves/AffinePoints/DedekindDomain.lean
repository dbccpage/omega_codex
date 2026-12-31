import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.IntegralClosure

noncomputable section

namespace PadicSections
namespace G
namespace DedekindCoordinateRing

open KummerReductionSourceData

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem frac (y th : K) (Fs : Finset k) (htop : IntermediateField.adjoin k {y, th} = ⊤) :
    IsFractionRing (Algebra.adjoin k {y, (LinearFactorProduct₃ y Fs)⁻¹, th}) K := by
  refine IsFractionRing.of_field _ K fun z => ?_
  have hz : z ∈ IntermediateField.adjoin k {y, th} := htop ▸ IntermediateField.mem_top
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
  have hsub : Algebra.adjoin k ({y, th} : Set K) ≤ Algebra.adjoin k {y, (LinearFactorProduct₃ y Fs)⁻¹, th} :=
    Algebra.adjoin_mono (by intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto)
  exact ⟨⟨r, hsub hr⟩, ⟨s, hsub hs⟩, rfl⟩

theorem localisingElement_mem_adjoin (y : K) (Fs : Finset k) : LinearFactorProduct₃ y Fs ∈ Algebra.adjoin k ({y} : Set K) := by
  unfold LinearFactorProduct₃
  refine Subalgebra.mul_mem _ (Algebra.subset_adjoin rfl) (Subalgebra.prod_mem _ fun a _ => ?_)
  exact Subalgebra.sub_mem _ (Algebra.subset_adjoin rfl) (Subalgebra.algebraMap_mem _ a)

theorem localisingElement_ne_zero (y : K) (Fs : Finset k) (hT : Transcendental k y) : LinearFactorProduct₃ y Fs ≠ 0 := by
  unfold LinearFactorProduct₃
  refine mul_ne_zero (fun h => hT ?_) (Finset.prod_ne_zero_iff.mpr fun a _ h => hT ?_)
  · rw [h]; exact isAlgebraic_zero
  · have : y = algebraMap k K a := sub_eq_zero.mp h
    rw [this]; exact isAlgebraic_algebraMap a

instance dimY (y : K) : Ring.DimensionLEOne (Algebra.adjoin k ({y} : Set K)) := by
  have hs : Function.Surjective (Polynomial.aeval (R := k)
      (⟨y, Algebra.subset_adjoin rfl⟩ : Algebra.adjoin k ({y} : Set K))) := by
    intro z
    obtain ⟨q, hq⟩ : (z : K) ∈ (Polynomial.aeval (R := k) y).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact z.2
    refine ⟨q, Subtype.ext ?_⟩
    rw [← hq, ← Subalgebra.coe_val, ← Polynomial.aeval_algHom_apply]; rfl
  have : IsPrincipalIdealRing (Algebra.adjoin k ({y} : Set K)) :=
    IsPrincipalIdealRing.of_surjective (Polynomial.aeval _).toRingHom hs
  infer_instance

theorem isDedekindDomain_adjoin_affine (y th : K) (Fs : Finset k) (hT : Transcendental k y)
    (htop : IntermediateField.adjoin k {y, th} = ⊤)
    (hIC : ((Algebra.adjoin k {y, (LinearFactorProduct₃ y Fs)⁻¹, th} : Subalgebra k K) : Set K) =
      {z | ∃ o ∈ integralClosure (Algebra.adjoin k {y}) K, ∃ m : ℕ, z = (o : K) / LinearFactorProduct₃ y Fs ^ m}) :
    IsDedekindDomain (Algebra.adjoin k ({y, (LinearFactorProduct₃ y Fs)⁻¹, th} : Set K)) := by
  classical
  set A := Algebra.adjoin k ({y, (LinearFactorProduct₃ y Fs)⁻¹, th} : Set K) with hA
  set R := Algebra.adjoin k ({y} : Set K) with hR
  set OO := integralClosure R K with hOO
  have := frac (k := k) y th Fs htop
  have hmem : ∀ z : K, z ∈ A ↔ ∃ o ∈ OO, ∃ m : ℕ, z = (o : K) / LinearFactorProduct₃ y Fs ^ m := fun z => by
    rw [← SetLike.mem_coe, hIC]; rfl
  have hE : LinearFactorProduct₃ y Fs ≠ 0 := localisingElement_ne_zero y Fs hT
  have hEO : LinearFactorProduct₃ y Fs ∈ OO :=
    (isIntegral_algebraMap (R := R) (A := K) (x := ⟨_, localisingElement_mem_adjoin y Fs⟩) :)
  have hEi : (LinearFactorProduct₃ y Fs)⁻¹ ∈ A := Algebra.subset_adjoin (by simp)
  let f : OO →+* A :=
    { toFun := fun o => ⟨o, (hmem o).mpr ⟨o, o.2, 0, by simp⟩⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let _ : Algebra OO A := f.toAlgebra
  have : IsScalarTower OO A K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let Eo : OO := ⟨LinearFactorProduct₃ y Fs, hEO⟩
  have hEo : Eo ≠ 0 := fun h => hE (congrArg Subtype.val h)
  have hM : Submonoid.powers Eo ≤ nonZeroDivisors OO := powers_le_nonZeroDivisors_of_noZeroDivisors hEo
  have : IsLocalization (Submonoid.powers Eo) A := by
    refine (_root_.isLocalization_iff (M := Submonoid.powers Eo) (S := A)).mpr ⟨?_, ?_, ?_⟩
    · rintro ⟨_, n, rfl⟩
      refine IsUnit.of_mul_eq_one (⟨(LinearFactorProduct₃ y Fs)⁻¹, hEi⟩ ^ n) (Subtype.ext ?_)
      show (LinearFactorProduct₃ y Fs) ^ n * ((LinearFactorProduct₃ y Fs)⁻¹) ^ n = 1
      rw [← mul_pow, mul_inv_cancel₀ hE, one_pow]
    · intro z
      obtain ⟨o, ho, m, hz⟩ := (hmem z).mp z.2
      refine ⟨(⟨o, ho⟩, ⟨Eo ^ m, m, rfl⟩), Subtype.ext ?_⟩
      show (z : K) * (LinearFactorProduct₃ y Fs) ^ m = o
      rw [hz, div_mul_cancel₀ _ (pow_ne_zero _ hE)]
    · intro a b h
      exact ⟨1, by rw [OneMemClass.coe_one, one_mul, one_mul]; exact Subtype.ext (show (a : K) = b from congrArg (fun z : A => (z : K)) h)⟩
  have hic : ∀ {x : K}, IsIntegral A x → ∃ z : A, algebraMap A K z = x := by
    intro x hx
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
      (Submonoid.powers Eo) x hx
    have h2 : IsIntegral R ((Eo ^ n : OO) • x) := isIntegral_trans _ hn
    have h3 : ((Eo ^ n : OO) • x) ∈ OO := h2
    have h4 : ((Eo ^ n : OO) • x) = (LinearFactorProduct₃ y Fs) ^ n * x := rfl
    refine ⟨⟨x, (hmem x).mpr ⟨_, h3, n, ?_⟩⟩, rfl⟩
    rw [h4, mul_div_cancel_left₀ _ (pow_ne_zero _ hE)]
  have : Ring.DimensionLEOne A := Ring.DimensionLEOne.localization A hM
  have : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).mp
    ⟨{y, (LinearFactorProduct₃ y Fs)⁻¹, th}, by rw [hA]; push_cast; rfl⟩
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  exact (isDedekindDomain_iff A K).mpr ⟨inferInstance, inferInstance, inferInstance, hic⟩

end DedekindCoordinateRing
end G
end PadicSections
