import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Families.FrobeniusRoots.PrincipalRoots
import Gln.ArtinConjecture.GaloisFields.Families.ArithmeticPoints.SquareRoots

set_option autoImplicit false

open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FrobeniusEigenvalueRoots₂

def smallIdeal {p : ℕ} [Fact p.Prime] {T1 : Type} [CommRing T1] (φ : T1 →+* AutomorphyLiftingStatement.Ql p) (hφ : ∀ x, ‖φ x‖ ≤ 1) :
    Ideal T1 where
  carrier := {x | ‖φ x‖ < 1}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, map_add] at *
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' r x hx := by
    simp only [Set.mem_setOf_eq, smul_eq_mul, map_mul, norm_mul] at *
    calc ‖φ r‖ * ‖φ x‖ ≤ 1 * ‖φ x‖ := mul_le_mul_of_nonneg_right (hφ r) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hx

theorem locRed : LocRed := by
  intro p _ T1 Sr _ _ _ sT hfin y c hyc hyI hcI
  letI := sT.toAlgebra
  have : Algebra.IsIntegral Sr T1 := Algebra.IsIntegral.of_finite Sr T1
  have key : ∀ (φ : T1 →+* AutomorphyLiftingStatement.Ql p) (hφI : ∀ x, ‖φ x‖ ≤ 1), φ.comp sT = y.comp sT →
      smallIdeal φ hφI = IsLocalRing.maximalIdeal T1 := by
    intro φ hφI hφ
    set I := smallIdeal φ hφI
    have hIp : I.IsPrime := by
      refine ⟨fun h => ?_, fun {a b} hab => ?_⟩
      · have : (1 : T1) ∈ I := h ▸ Submodule.mem_top
        simp [I, smallIdeal] at this
      · by_contra h
        push Not at h
        have ha : ‖φ a‖ = 1 := le_antisymm (hφI a) (not_lt.1 h.1)
        have hb : ‖φ b‖ = 1 := le_antisymm (hφI b) (not_lt.1 h.2)
        have : ‖φ (a * b)‖ < 1 := hab
        rw [map_mul, norm_mul, ha, hb, one_mul] at this
        exact lt_irrefl _ this
    have hJ : (I.comap (algebraMap Sr T1)).IsMaximal := by
      rw [Ideal.isMaximal_iff]
      refine ⟨fun h => ?_, fun J x hle hx hxJ => ?_⟩
      · have : ‖φ (algebraMap Sr T1 1)‖ < 1 := h
        simp at this
      · have hw : ‖φ (algebraMap Sr T1 x)‖ = 1 := le_antisymm (hφI _) (not_lt.1 hx)
        obtain ⟨m, hm, hlt⟩ := ArtinGaloisProofs.DeterminantAtArithmeticPoints.pow_sub_one_small hw
        have h1 : x ^ m - 1 ∈ J := hle (show ‖φ (algebraMap Sr T1 (x ^ m - 1))‖ < 1 by
          rw [map_sub, map_pow, map_one, map_sub, map_pow, map_one]; exact hlt)
        have h2 : x ^ m ∈ J := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
          rw [pow_succ]; exact J.mul_mem_left _ hxJ
        have := J.sub_mem h2 h1
        simpa using this
    have hImax : I.IsMaximal := CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap I hJ
    exact IsLocalRing.eq_maximalIdeal hImax
  intro x hx
  have e1 := key y hyI rfl
  have e2 := key c hcI hyc.symm
  have hxm : x ∈ IsLocalRing.maximalIdeal T1 := e1 ▸ hx
  have : x ∈ smallIdeal c hcI := e2 ▸ hxm
  exact this

end ArtinGaloisProofs.FrobeniusEigenvalueRoots₂
