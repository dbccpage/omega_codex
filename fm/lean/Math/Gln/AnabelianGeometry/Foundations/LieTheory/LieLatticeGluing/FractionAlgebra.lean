import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

theorem padicInt_algebraMap_injective_of_free (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] [IsDomain R] [Algebra ℤ_[p] R]
    [Module.Free ℤ_[p] R] : Function.Injective (algebraMap ℤ_[p] R) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  rw [Algebra.algebraMap_eq_smul_one] at hc
  rcases smul_eq_zero.1 hc with h | h
  · exact h
  · exact absurd h one_ne_zero

theorem padicInt_algebraMap_fractionRing_injective (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] [IsDomain R] [Algebra ℤ_[p] R]
    [Module.Free ℤ_[p] R] : Function.Injective (algebraMap ℤ_[p] (FractionRing R)) := by
  rw [IsScalarTower.algebraMap_eq ℤ_[p] R (FractionRing R), RingHom.coe_comp]
  exact (IsFractionRing.injective R (FractionRing R)).comp (padicInt_algebraMap_injective_of_free p R)

abbrev FractionRingPadicAlgebra (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] [IsDomain R] [Algebra ℤ_[p] R]
    [Module.Free ℤ_[p] R] : Algebra ℚ_[p] (FractionRing R) :=
  RingHom.toAlgebra (IsFractionRing.lift (K := ℚ_[p]) (padicInt_algebraMap_fractionRing_injective p R))

theorem fractionRing_algebraMap_padic_coe (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] [IsDomain R] [Algebra ℤ_[p] R]
    [Module.Free ℤ_[p] R] (c : ℤ_[p]) :
    letI := FractionRingPadicAlgebra p R
    algebraMap ℚ_[p] (FractionRing R) (algebraMap ℤ_[p] ℚ_[p] c) = algebraMap ℤ_[p] (FractionRing R) c := by
  letI := FractionRingPadicAlgebra p R
  exact IsFractionRing.lift_algebraMap (padicInt_algebraMap_fractionRing_injective p R) c

theorem isScalarTower_padic_fractionRing (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] [IsDomain R] [Algebra ℤ_[p] R]
    [Module.Free ℤ_[p] R] :
    letI := FractionRingPadicAlgebra p R
    IsScalarTower ℤ_[p] ℚ_[p] (FractionRing R) := by
  letI := FractionRingPadicAlgebra p R
  exact IsScalarTower.of_algebraMap_eq fun c => (fractionRing_algebraMap_padic_coe p R c).symm

theorem isLocalization_fractionRing_padicInt (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] [IsDomain R] [Algebra ℤ_[p] R]
    [Module.Free ℤ_[p] R] [Module.Finite ℤ_[p] R] :
    IsLocalization (Algebra.algebraMapSubmonoid R (nonZeroDivisors ℤ_[p])) (FractionRing R) := by
  refine ⟨?_, fun z => ?_, fun {x y} h => ⟨1, ?_⟩⟩
  · rintro ⟨_, x, hx, rfl⟩
    rw [isUnit_iff_ne_zero]
    intro h0
    have : algebraMap ℤ_[p] (FractionRing R) x = 0 := by
      rw [IsScalarTower.algebraMap_apply ℤ_[p] R (FractionRing R)]; exact h0
    exact mem_nonZeroDivisors_iff_ne_zero.mp hx ((map_eq_zero_iff _ (padicInt_algebraMap_fractionRing_injective p R)).1 this)
  · obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective R z
    have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
    have hne := Ideal.comap_ne_bot_of_integral_mem (R := ℤ_[p]) hb0
      (Ideal.mem_span_singleton_self b) (Algebra.IsIntegral.isIntegral b)
    obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    rw [Ideal.mem_comap, Ideal.mem_span_singleton'] at hc
    obtain ⟨r, hr⟩ := hc
    refine ⟨⟨a * r, ⟨algebraMap ℤ_[p] R c, c, mem_nonZeroDivisors_of_ne_zero hc0, rfl⟩⟩, ?_⟩
    have hbF : algebraMap R (FractionRing R) b ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).2 hb0
    simp only
    rw [← hr, map_mul, map_mul]
    field_simp
  · have := IsFractionRing.injective R (FractionRing R) h
    simp [this]

theorem finite_padic_fractionRing (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] [IsDomain R] [Algebra ℤ_[p] R]
    [Module.Free ℤ_[p] R] [Module.Finite ℤ_[p] R] :
    letI := FractionRingPadicAlgebra p R
    FiniteDimensional ℚ_[p] (FractionRing R) := by
  letI := FractionRingPadicAlgebra p R
  haveI := isScalarTower_padic_fractionRing p R
  haveI := isLocalization_fractionRing_padicInt p R
  exact Module.Finite.of_isLocalization ℤ_[p] R (nonZeroDivisors ℤ_[p])

end Hzk
end G
end PadicSections
