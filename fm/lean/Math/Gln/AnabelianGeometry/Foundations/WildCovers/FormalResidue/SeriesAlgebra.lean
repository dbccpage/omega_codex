import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.NonTorsion.GeometricStages

universe u

namespace PadicSections
namespace Y

private def IsIntegralLaurentRepresentation {K' : Type u} [Field K'] {q : ℕ} [Fact q.Prime] (ι : K' →+* ℂ_[q])
    (x : LaurentSeries K') (N : ℕ) (s : PowerSeries (PadicComplexInt q)) : Prop :=
  ∃ P : PowerSeries K', x = HahnSeries.single (-(N : ℤ)) (1 : K') * (P : LaurentSeries K') ∧
    ∀ n : ℕ, ι (PowerSeries.coeff n P) = ((PowerSeries.coeff n s : PadicComplexInt q) : ℂ_[q])

private theorem isIntegralLaurentRepresentation_of_expansion {K' F : Type u} [Field K'] [Field F] [Algebra K' F] {q : ℕ}
    [Fact q.Prime] (ι : K' →+* ℂ_[q]) (φ : F →ₐ[K'] LaurentSeries K') (g : F) (N : ℕ)
    (s : PowerSeries (PadicComplexInt q)) (h : IsExpansionWithPoleBound ι φ g N s) :
    IsIntegralLaurentRepresentation ι (φ g) N s := by
  refine ⟨PowerSeries.mk fun n => (φ g).coeff ((n : ℤ) - N), ?_, ?_⟩
  · ext i
    rw [HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add, PowerSeries.coeff_coe]
    split_ifs with h1
    · have h2 := h i
      rw [if_neg (by omega)] at h2
      exact (map_eq_zero ι).mp h2
    · rw [PowerSeries.coeff_mk]
      congr 1
      omega
  · intro n
    rw [PowerSeries.coeff_mk, h, if_pos (by omega)]
    congr 3
    omega

private theorem expansion_of_isIntegralLaurentRepresentation {K' F : Type u} [Field K'] [Field F] [Algebra K' F] {q : ℕ}
    [Fact q.Prime] (ι : K' →+* ℂ_[q]) (φ : F →ₐ[K'] LaurentSeries K') (g : F) (N : ℕ)
    (s : PowerSeries (PadicComplexInt q)) (h : IsIntegralLaurentRepresentation ι (φ g) N s) :
    IsExpansionWithPoleBound ι φ g N s := by
  obtain ⟨P, hP, hc⟩ := h
  intro i
  rw [hP, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add, PowerSeries.coeff_coe]
  split_ifs with h1 h2 h2
  · omega
  · exact map_zero ι
  · rw [hc]
    congr 3
    omega
  · omega

private theorem integralLaurent_mul {K' : Type u} [Field K'] {q : ℕ} [Fact q.Prime]
    (ι : K' →+* ℂ_[q]) (x y : LaurentSeries K') (N N' : ℕ)
    (s s' : PowerSeries (PadicComplexInt q)) (hx : IsIntegralLaurentRepresentation ι x N s)
    (hy : IsIntegralLaurentRepresentation ι y N' s') : IsIntegralLaurentRepresentation ι (x * y) (N + N') (s * s') := by
  obtain ⟨P, rfl, hP⟩ := hx
  obtain ⟨P', rfl, hP'⟩ := hy
  refine ⟨P * P', ?_, ?_⟩
  · have hs : HahnSeries.single (-((N + N' : ℕ) : ℤ)) (1 : K') =
        HahnSeries.single (-(N : ℤ)) 1 * HahnSeries.single (-(N' : ℤ)) 1 := by
      rw [HahnSeries.single_mul_single, one_mul]
      congr 1
      push_cast
      ring_nf
    rw [PowerSeries.coe_mul, hs]
    exact mul_mul_mul_comm _ _ _ _
  · intro n
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, map_sum]
    change _ = (PadicComplexInt q).subtype _
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_mul, map_mul, hP, hP']
    rfl

private theorem integralLaurent_sub_one {K' : Type u} [Field K'] {q : ℕ} [Fact q.Prime]
    (ι : K' →+* ℂ_[q]) (x : LaurentSeries K') (N : ℕ)
    (s : PowerSeries (PadicComplexInt q)) (hx : IsIntegralLaurentRepresentation ι x N s) :
    IsIntegralLaurentRepresentation ι (x - 1) N (s - PowerSeries.X ^ N) := by
  obtain ⟨P, rfl, hP⟩ := hx
  refine ⟨P - PowerSeries.X ^ N, ?_, ?_⟩
  · have hX : ((PowerSeries.X ^ N : PowerSeries K') : LaurentSeries K') =
        HahnSeries.single (N : ℤ) 1 := HahnSeries.ofPowerSeries_X_pow N
    have h1 : HahnSeries.single (-(N : ℤ)) (1 : K') * HahnSeries.single (N : ℤ) 1 = 1 := by
      rw [HahnSeries.single_mul_single, one_mul, neg_add_cancel]
      rfl
    rw [PowerSeries.coe_sub, mul_sub, hX, h1]
  · intro n
    have hcs : ∀ z : PadicComplexInt q, (z : ℂ_[q]) = (PadicComplexInt q).subtype z := fun _ => rfl
    rw [hcs, map_sub, map_sub, map_sub, hP, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
    split_ifs <;> simp

private theorem integralLaurentRepresentation_one {K' : Type u} [Field K'] {q : ℕ} [Fact q.Prime]
    (ι : K' →+* ℂ_[q]) : IsIntegralLaurentRepresentation ι (1 : LaurentSeries K') 0 1 := by
  refine ⟨1, ?_, ?_⟩
  · rw [PowerSeries.coe_one, mul_one]
    simp
  · intro n
    rw [PowerSeries.coeff_one, PowerSeries.coeff_one]
    split_ifs <;> simp

private theorem integralLaurent_pow {K' : Type u} [Field K'] {q : ℕ} [Fact q.Prime]
    (ι : K' →+* ℂ_[q]) (x : LaurentSeries K') (N : ℕ)
    (s : PowerSeries (PadicComplexInt q)) (hx : IsIntegralLaurentRepresentation ι x N s) :
    ∀ a : ℕ, IsIntegralLaurentRepresentation ι (x ^ a) (a * N) (s ^ a)
  | 0 => by simpa using integralLaurentRepresentation_one ι
  | a + 1 => by
    rw [pow_succ, pow_succ, Nat.succ_mul]
    exact integralLaurent_mul ι _ _ _ _ _ _ (integralLaurent_pow ι x N s hx a) hx

theorem expansionPowerProduct_holds : PadicSections.Y.ExpansionPowerProduct := by
  intro K' F _ _ _ q _ ι φ g g' N a K th hg hg'
  apply expansion_of_isIntegralLaurentRepresentation
  have h1 : IsIntegralLaurentRepresentation ι (φ (g - 1)) N (K - PowerSeries.X ^ N) := by
    rw [map_sub, map_one]
    exact integralLaurent_sub_one ι _ _ _ (isIntegralLaurentRepresentation_of_expansion ι φ g N K hg)
  have h2 := integralLaurent_mul ι _ _ _ _ _ _ (integralLaurent_pow ι _ _ _ h1 a)
    (isIntegralLaurentRepresentation_of_expansion ι φ g' 0 th hg')
  rw [map_mul, map_pow]
  simpa using h2

end Y
end PadicSections
