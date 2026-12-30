import Mathlib
import Gln.AnabelianGeometry.Foundations.Parts.Part09
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.LowerCentralSeries.CharacterSeparation
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.LowerCentralSeries.ConjugationPower

noncomputable section

namespace PadicSections
namespace G
namespace AutFiltrationInduction

open NrLE GenusZeroNumberField

theorem pw : TowerAuxiliaryStatement₂ := by
  intro l _ D _ _ _ _ _ I _ _ x i0 ch hne hD j hj de be Q g hQ hbe hde he
  obtain ⟨hsep, _hfin, hG, hCe, _hSep, hA2, hTf, hord⟩ := hD
  obtain ⟨f, hf⟩ := hde
  obtain ⟨h, hh⟩ := he
  have hhj : ConjugatorsAgreeModCentralTerm x i0 j ((be.symm.trans (de.trans be)).trans de.symm) h :=
    ⟨hh.1, fun i => closedLowerCentralSeries_antitone (by omega) (hh.2 i)⟩
  have hcomp := conjugatorFamily_trans hf hhj
  have heq : ((be.symm.trans (de.trans be)).trans de.symm).trans de = be.symm.trans (de.trans be) := by
    ext y; simp
  rw [heq] at hcomp
  obtain ⟨f', hf', hcl⟩ := conjugatorClassUnderConjugation_holds D I x i0 hG be Q g hbe j hj _ _ hcomp
  have heq2 : (be.trans (be.symm.trans (de.trans be))).trans be.symm = de := by
    ext y; simp
  rw [heq2] at hf'
  have hk := fun i => conjugatorClass_mul_mem_lowerCentral_succ hG hj hf hhj i
  rcases Nat.lt_or_ge j 2 with hj1 | hj2
  · obtain rfl : j = 1 := by omega
    refine (padicCharactersFirstFiltrationStep_holds l D I x i0 ch hA2 hne hsep).2.1 de f hf ?_
    intro i m m' hm hm'
    let A : D → ℤ_[l] := fun y => Multiplicative.toAdd (ch i y)
    have hmul : ∀ a b, A (a * b) = A a + A b := by intro a b; simp [A]
    have hinv : ∀ a, A a⁻¹ = - A a := by intro a; simp [A]
    have hpow : ∀ a (n : ℕ), A (a ^ n) = (n : ℤ_[l]) * A a := by
      intro a n; simp [A, nsmul_eq_mul]
    have h0 : ∀ y ∈ ClosedLowerCentralTerm D (1 + 1), A y = 0 := fun y hy => by
      simp [A, (hA2.2.2 y).mp hy i]
    have hz : ∀ k, k ≠ i → A (f' k)⁻¹ + A (f k) = 0 := fun k hki => by
      rw [← hmul]
      have := dualCharacter_eq_one_of_mem_zpowersClosure_ne hA2 (Ne.symm hki) (hCe k (inv_mul_mem_centralizer_of_conj_eq ((hf'.1 k).symm.trans (hf.1 k))))
      simp [A, this]
    have c1 := h0 _ (hcl m)
    have c1' := h0 _ (hcl m')
    have c2 := h0 _ (hk m)
    have c2' := h0 _ (hk m')
    have c3 := h0 _ (hh.2 m)
    have c3' := h0 _ (hh.2 m')
    have z1 := hz m hm
    have z1' := hz m' hm'
    simp only [hmul, hinv, hpow, pow_one, mul_inv_rev] at c1 c1' c2 c2' c3 c3' z1 z1'
    have key : ((Q : ℤ_[l]) - 1) * (A (f m) - A (f m')) = 0 := by
      linear_combination (c2 - c2') - (c1 - c1') + (Q : ℤ_[l]) * z1 - (Q : ℤ_[l]) * z1' + (c3 - c3')
    have hQ1 : ((Q : ℤ_[l]) - 1) ≠ 0 := by
      intro e
      have : ((Q - 1 : ℕ) : ℤ_[l]) = 0 := by rw [Nat.cast_sub (by omega)]; simpa using e
      have := Nat.cast_eq_zero.mp this
      omega
    have := (mul_eq_zero.mp key).resolve_left hQ1
    exact Multiplicative.toAdd.injective (sub_eq_zero.mp this)
  · have hff : f = f' := conjugatorFamily_unique hCe (padicCharactersFirstFiltrationStep_holds l D I x i0 ch hA2 hne hsep |>.1 hord) hne hj2 hf hf'
    subst hff
    refine ⟨f, hf.1, fun i => ?_⟩
    have := closedLowerCentralSeries_normal (G := D) (j + 1)
    let π := QuotientGroup.mk' (ClosedLowerCentralTerm D (j + 1))
    have e1 : π ((f i * (f i0)⁻¹) ^ (Q ^ j)) = π ((de (h i) * f i) * (de (h i0) * f i0)⁻¹) :=
      QuotientGroup.eq.mpr (hcl i)
    have e2 : π ((h i * (h i0)⁻¹) * (f i * (f i0)⁻¹)) =
        π ((de (h i) * f i) * (de (h i0) * f i0)⁻¹) :=
      QuotientGroup.eq.mpr (hk i)
    have e3 : π (h i * (h i0)⁻¹) = 1 := (QuotientGroup.eq_one_iff _).mpr (hh.2 i)
    have e4 : π (f i * (f i0)⁻¹) ^ (Q ^ j) = π (f i * (f i0)⁻¹) := by
      rw [← map_pow, e1, ← e2, map_mul, e3, one_mul]
    have hQj : Q ≤ Q ^ j := Nat.le_self_pow (by omega) Q
    have e5 : π ((f i * (f i0)⁻¹) ^ (Q ^ j - 1)) = 1 := by
      rw [map_pow]
      calc π (f i * (f i0)⁻¹) ^ (Q ^ j - 1)
          = π (f i * (f i0)⁻¹) ^ (Q ^ j - 1) * π (f i * (f i0)⁻¹) * (π (f i * (f i0)⁻¹))⁻¹ := by
            group
        _ = π (f i * (f i0)⁻¹) * (π (f i * (f i0)⁻¹))⁻¹ := by
            rw [← pow_succ, Nat.sub_add_cancel (by omega), e4]
        _ = 1 := mul_inv_cancel _
    exact hTf j hj _ (hf.2 i) (Q ^ j - 1) (by omega) ((QuotientGroup.eq_one_iff _).mp e5)

end AutFiltrationInduction
end G
end PadicSections
