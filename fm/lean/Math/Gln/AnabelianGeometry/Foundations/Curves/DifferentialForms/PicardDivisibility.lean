import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DifferentialForms.Statements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.Main

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.V

theorem pic0_divisible_by_prime (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hk : IsAlgebraicOverFiniteField k) (hF : IsFunField k F) (l : ℕ) (hl : l.Prime) (y : PicardZero k F) :
    ∃ z : PicardZero k F, l • z = y := by
  obtain ⟨g, hg⟩ := PadicSections.K.exists_isGenus_of_isFunField k F hF
  obtain ⟨p, hp, hc, τ, P0, Q, -, ax⟩ := PadicSections.K.exists_abstractFrobeniusSetting_places PadicSections.K.existsFiniteFieldModel_holds PadicSections.K.modelPlacePermProperties_holds
    (PadicSections.K.invariantEffectiveCountLargeDegree_of_lines PadicSections.K.invariantEffectiveDivisorsAsLines_holds) (PadicSections.K.invariantEffectiveCountCanonical_of_lines PadicSections.K.invariantEffectiveDivisorsAsLines_holds) k F hk hF g hg
  exact PadicSections.K.picZero_divisible_by_prime_of_abstract PadicSections.K.picZeroIsoAbstractPicZero_holds (PadicSections.K.abstractPicZeroPrimeDivisible_of_invariant PadicSections.Z.classesInvariantUnderSomePower_holds) k F hk hF
    ax l hl y

theorem picZero_divisible (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hk : IsAlgebraicOverFiniteField k) (hF : IsFunField k F) :
    ∀ N : ℕ, 1 ≤ N → ∀ y : PicardZero k F, ∃ z : PicardZero k F, N • z = y := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN y
    by_cases h1 : N = 1
    · exact ⟨y, by simp [h1]⟩
    · have hm : (Nat.minFac N).Prime := Nat.minFac_prime h1
      obtain ⟨M, hM⟩ := Nat.minFac_dvd N
      have hMpos : 1 ≤ M := by
        rcases Nat.eq_zero_or_pos M with h | h
        · subst h; omega
        · exact h
      have hMlt : M < N := by
        have h2 := hm.two_le
        rw [hM]; nlinarith
      obtain ⟨z, hz⟩ := pic0_divisible_by_prime k F hk hF _ hm y
      obtain ⟨w, hw⟩ := ih M hMlt hMpos z
      refine ⟨w, ?_⟩
      rw [hM, mul_comm, mul_nsmul, hw, hz]

theorem degreeZeroDivisorsDivisible_holds : DegreeZeroDivisorsDivisible := by
  intro k F _ _ _ _ hk hF N hN D hD
  have hD0 : D ∈ DegreeZeroDivisors k F := hD
  obtain ⟨y, hy⟩ := picZero_divisible k F hk hF N hN (QuotientAddGroup.mk ⟨D, hD0⟩)
  obtain ⟨⟨D', hD'⟩, rfl⟩ := QuotientAddGroup.mk_surjective y
  refine ⟨D', hD', ?_⟩
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at hy
  have h2 := (Prin k F).neg_mem hy
  convert h2 using 1
  simp [sub_eq_add_neg, add_comm]

end G
end PadicSections
end
