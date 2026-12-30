import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.Points

noncomputable section

namespace PadicSections
namespace G
namespace AffinePointKernelMaximal

open KummerReductionSourceData

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem val_one (v : ValuationSubring K) (z : K) (hz : z ∈ v) (hzi : z⁻¹ ∈ v) (h0 : z ≠ 0) :
    v.valuation z = 1 := by
  have hu : IsUnit (⟨z, hz⟩ : v) :=
    IsUnit.of_mul_eq_one (⟨z⁻¹, hzi⟩ : v) (Subtype.ext (mul_inv_cancel₀ h0))
  exact (v.valuation_eq_one_iff _).mp hu

theorem y_ne (y : K) (hT : Transcendental k y) : y ≠ 0 := fun h => hT (h ▸ isAlgebraic_zero)

theorem sub_algebraMap_ne_zero_of_transcendental₄ (y : K) (hT : Transcendental k y) (a : k) : y - algebraMap k K a ≠ 0 := fun h =>
  hT (sub_eq_zero.mp h ▸ isAlgebraic_algebraMap a)

theorem y_mem (y th : K) (Fs : Finset k) : y ∈ Algebra.adjoin k ({y, (LinearFactorProduct₃ y Fs)⁻¹, th} : Set K) :=
  Algebra.subset_adjoin (by simp)

theorem inv_Ey_mem_adjoin (y th : K) (Fs : Finset k) :
    (LinearFactorProduct₃ y Fs)⁻¹ ∈ Algebra.adjoin k ({y, (LinearFactorProduct₃ y Fs)⁻¹, th} : Set K) :=
  Algebra.subset_adjoin (by simp)

theorem inv_y_mem (y th : K) (Fs : Finset k) (hT : Transcendental k y) :
    y⁻¹ ∈ Algebra.adjoin k ({y, (LinearFactorProduct₃ y Fs)⁻¹, th} : Set K) := by
  have hP : ∏ a ∈ Fs, (y - algebraMap k K a) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a _ => sub_algebraMap_ne_zero_of_transcendental₄ y hT a
  have : y⁻¹ = (LinearFactorProduct₃ y Fs)⁻¹ * ∏ a ∈ Fs, (y - algebraMap k K a) := by
    rw [LinearFactorProduct₃, mul_inv, mul_assoc, inv_mul_cancel₀ hP, mul_one]
  rw [this]
  refine Subalgebra.mul_mem _ (inv_Ey_mem_adjoin y th Fs) (Subalgebra.prod_mem _ fun a _ => ?_)
  exact Subalgebra.sub_mem _ (y_mem y th Fs) (Subalgebra.algebraMap_mem _ a)

theorem inv_sub_algebraMap_mem_adjoin (y th : K) (Fs : Finset k) (hT : Transcendental k y) (a : k) (ha : a ∈ Fs) :
    (y - algebraMap k K a)⁻¹ ∈ Algebra.adjoin k ({y, (LinearFactorProduct₃ y Fs)⁻¹, th} : Set K) := by
  classical
  have hQ : ∏ b ∈ Fs.erase a, (y - algebraMap k K b) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun b _ => sub_algebraMap_ne_zero_of_transcendental₄ y hT b
  have hy := y_ne y hT
  have : (y - algebraMap k K a)⁻¹ = (LinearFactorProduct₃ y Fs)⁻¹ * (y * ∏ b ∈ Fs.erase a, (y - algebraMap k K b)) := by
    rw [LinearFactorProduct₃, ← Finset.mul_prod_erase Fs _ ha]
    field_simp
  rw [this]
  refine Subalgebra.mul_mem _ (inv_Ey_mem_adjoin y th Fs)
    (Subalgebra.mul_mem _ (y_mem y th Fs) (Subalgebra.prod_mem _ fun b _ => ?_))
  exact Subalgebra.sub_mem _ (y_mem y th Fs) (Subalgebra.algebraMap_mem _ b)

theorem th_int (y th : K) (Fb : Polynomial (Polynomial k)) (hmon : Fb.Monic)
    (hev : (Fb.map (Polynomial.aeval y).toRingHom).eval th = 0) :
    IsIntegral (Algebra.adjoin k ({y} : Set K)) th := by
  let g : Polynomial k →ₐ[k] Algebra.adjoin k ({y} : Set K) :=
    Polynomial.aeval ⟨y, Algebra.subset_adjoin rfl⟩
  refine ⟨Fb.map g.toRingHom, hmon.map _, ?_⟩
  have hg : (algebraMap (Algebra.adjoin k ({y} : Set K)) K).comp g.toRingHom =
      (Polynomial.aeval y).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro c; simp [g]
    · simp [g]
  rw [Polynomial.eval₂_map, hg, ← Polynomial.eval_map]
  exact hev


theorem le_v (y th : K) (Fs : Finset k) (Fb : Polynomial (Polynomial k)) (hmon : Fb.Monic)
    (hev : (Fb.map (Polynomial.aeval y).toRingHom).eval th = 0) (v : ValuationSubring K)
    (hv : v ∈ PlacesOverSubfield (K := K) k) (hvS : v ∉ NonUnitPlacesOfTranslates k y Fs) :
    ∀ z ∈ Algebra.adjoin k ({y, (LinearFactorProduct₃ y Fs)⁻¹, th} : Set K), z ∈ v := by
  have hk : ∀ c : k, algebraMap k K c ∈ v := hv.2
  have hval : v.valuation y = 1 ∧ ∀ a ∈ Fs, v.valuation (y - algebraMap k K a) = 1 := by
    simp only [NonUnitPlacesOfTranslates, Set.mem_ofPred_eq, not_and, not_or, not_exists, ne_eq, not_not] at hvS
    exact hvS hv
  let V : Subalgebra k K := { v.toSubring.toSubsemiring with algebraMap_mem' := hk }
  have hy : y ∈ v := v.mem_of_valuation_le_one _ hval.1.le
  have hE : v.valuation (LinearFactorProduct₃ y Fs) = 1 := by
    unfold LinearFactorProduct₃
    rw [map_mul, map_prod, hval.1, one_mul]
    exact Finset.prod_eq_one fun a ha => hval.2 a ha
  have hEi : (LinearFactorProduct₃ y Fs)⁻¹ ∈ v := v.mem_of_valuation_le_one _ (by rw [map_inv₀, hE, inv_one])
  have hR : Algebra.adjoin k ({y} : Set K) ≤ V := Algebra.adjoin_le (Set.singleton_subset_iff.mpr hy)
  let f : Algebra.adjoin k ({y} : Set K) →+* v :=
    { toFun := fun r => ⟨r, hR r.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  let _ : Algebra (Algebra.adjoin k ({y} : Set K)) v := f.toAlgebra
  have : IsScalarTower (Algebra.adjoin k ({y} : Set K)) v K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hthv : IsIntegral v th := (th_int y th Fb hmon hev).tower_top
  obtain ⟨t, ht⟩ := (IsIntegrallyClosed.isIntegral_iff).mp hthv
  have hth : th ∈ v := ht ▸ t.2
  have hAV : Algebra.adjoin k ({y, (LinearFactorProduct₃ y Fs)⁻¹, th} : Set K) ≤ V := Algebra.adjoin_le (by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    exacts [hy, hEi, hth])
  exact fun z hz => hAV hz

theorem ker_max (y th : K) (Fs : Finset k) (hT : Transcendental k y)
    [IsDedekindDomain (Algebra.adjoin k ({y, (LinearFactorProduct₃ y Fs)⁻¹, th} : Set K))]
    (φ : Algebra.adjoin k ({y, (LinearFactorProduct₃ y Fs)⁻¹, th} : Set K) →ₐ[k] AlgebraicClosure k) :
    (RingHom.ker φ).IsMaximal ∧ RingHom.ker φ ≠ ⊥ := by
  have hne : RingHom.ker φ ≠ ⊥ := by
    intro h
    have hinj : Function.Injective φ := (RingHom.injective_iff_ker_eq_bot φ).mpr h
    let yA : Algebra.adjoin k ({y, (LinearFactorProduct₃ y Fs)⁻¹, th} : Set K) := ⟨y, y_mem y th Fs⟩
    have h1 : IsAlgebraic k (φ yA) := Algebra.IsAlgebraic.isAlgebraic _
    have h2 : IsAlgebraic k yA := (isAlgebraic_algHom_iff φ hinj).mp h1
    have h3 : IsAlgebraic k y :=
      (isAlgebraic_algHom_iff (Algebra.adjoin k ({y, (LinearFactorProduct₃ y Fs)⁻¹, th} : Set K)).val
        Subtype.val_injective).mpr h2
    exact hT h3
  have hp : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime _
  exact ⟨Ring.DimensionLEOne.maximalOfPrime hne hp, hne⟩

end AffinePointKernelMaximal
end G
end PadicSections
