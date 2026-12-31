import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FunctionsOfBoundedDegree.UnitsFiniteness
import Gln.AnabelianGeometry.Foundations.Curves.FunctionsOfBoundedDegree.PrincipalMultiple

noncomputable section

namespace PadicSections
namespace G

open B Classical

namespace FiniteFunctionPairsProof

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem no_simple (hk : IsAlgClosed k) (hF : IsFunField k F) {g : ℕ} (hg : IsGenus k F (g : ℤ))
    (hg1 : 1 ≤ g) {A B : HPlace k F} (hAB : A ≠ B) {h : F}
    (hh : IsDivOf k F h (Finsupp.single A 1 - Finsupp.single B 1)) : False := by
  have := hk
  obtain ⟨-, hu, -, -, -, -, -⟩ := V.CBaseT_base k F hF
  have hm := SimplePoleMembership.mem_simple hu hAB hh
  have hpole : HR.PoleEx B 1 h := by
    refine ⟨by simpa using SimplePoleDegree.mem_single hu hAB hh, fun hm0 => ?_⟩
    have e : (((1 : ℕ) : ℤ) - 1) • (Finsupp.single B (1:ℤ)) = (0 : ℤ) • Finsupp.single B (1:ℤ) := by
      norm_num
    rw [e] at hm0
    obtain ⟨t, ht⟩ := hu B
    have hv := ((OnePlaceRiemannRochSpace.mem_L_iff (K := k) B 0 h).1 hm0).2 t ht
    rw [neg_zero, zpow_zero] at hv
    exact ((hm B).1.1 ((B.1.valuation_le_one_iff h).1 hv)) rfl
  have hall : ∀ j : ℕ, ∃ f : F, HR.PoleEx B j f := fun j =>
    ⟨h ^ j, by simpa using HR.exactPole_pow hF hpole j⟩
  have hc := WeierstrassGapCount.gapCount hF hg B
  rw [Finset.filter_false_of_mem (fun j _ => not_not.2 (hall j)), Finset.card_empty] at hc
  omega

theorem part1 (hk : IsAlgClosed k) (hch : (ringChar k).Prime) (hF : IsFunField k F) (g : ℕ)
    (hg : IsGenus k F (g : ℤ)) (hg1 : 1 ≤ g) (P₀ : HPlace k F) (N : ℕ) :
    {P | ∃ f, MultiplicityOne₂.HasOnlyZeroAndOnlyPole P P₀ f ∧ UltralimitFunctionField.functionDegree₂ k F f ≤ N}.Finite := by
  have := hk
  have : CharP k (ringChar k) := ringChar.charP k
  have hPic := picHyp_of_isFunField (ringChar k) hch hF
  have hD0 : ∀ P : HPlace k F, (Finsupp.single P (1:ℤ) - Finsupp.single P₀ 1 : HDiv k F) ∈ DegreeZeroDivisors k F :=
    fun P => AddMonoidHom.mem_ker.2 (SimplePoleDegree.deg_simple hk hF P P₀)
  let x : HPlace k F → PicardZero k F := fun P => QuotientAddGroup.mk ⟨_, hD0 P⟩
  have hfinT : Finite (Pic0Tors k F N.factorial) := hPic.fin _ (Nat.factorial_pos N)
  have himg : (x '' {P | ∃ f, MultiplicityOne₂.HasOnlyZeroAndOnlyPole P P₀ f ∧ UltralimitFunctionField.functionDegree₂ k F f ≤ N}) ⊆
      (Pic0Tors k F N.factorial : Set (PicardZero k F)) := by
    rintro _ ⟨P, ⟨f, hZ, hN⟩, rfl⟩
    obtain ⟨a, ha0, hab, hmem⟩ := ZeroPoleDistinct.key1 hk hF hZ
    have hdvd : a ∣ (N.factorial : ℤ) := by
      rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
      refine Nat.dvd_factorial (Int.natAbs_pos.2 ha0) ?_
      have : (a.natAbs : ℤ) ≤ N := by rw [Int.natCast_natAbs]; omega
      omega
    obtain ⟨c, hc⟩ := hdvd
    show N.factorial • x P = 0
    simp only [x]
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    have e : ((N.factorial • (⟨_, hD0 P⟩ : DegreeZeroDivisors k F) : DegreeZeroDivisors k F) : HDiv k F) =
        c • (a • (Finsupp.single P (1:ℤ) - Finsupp.single P₀ 1 : HDiv k F)) := by
      rw [AddSubgroup.coe_nsmul, ← natCast_zsmul, hc, smul_smul, mul_comm]
    rw [e]
    exact AddSubgroup.zsmul_mem _ hmem c
  have hinj : Set.InjOn x {P | ∃ f, MultiplicityOne₂.HasOnlyZeroAndOnlyPole P P₀ f ∧ UltralimitFunctionField.functionDegree₂ k F f ≤ N} := by
    intro P _ Q _ hPQ
    by_contra hne
    simp only [x] at hPQ
    rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at hPQ
    have e : ((-(⟨_, hD0 P⟩ : DegreeZeroDivisors k F) + ⟨_, hD0 Q⟩ : DegreeZeroDivisors k F) : HDiv k F) =
        Finsupp.single Q 1 - Finsupp.single P 1 := by
      simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg]
      abel
    rw [e] at hPQ
    obtain ⟨h, -, hh⟩ := hPQ
    exact no_simple hk hF hg hg1 (Ne.symm hne) hh
  exact Set.Finite.of_finite_image ((Set.toFinite _).subset himg) hinj

end FiniteFunctionPairsProof

theorem finiteFunctionPairs_holds : FiniteFunctionPairs := by
  intro k L _ _ _ hk hch _ hF
  refine ⟨fun g hg hg1 P₀ N => FiniteFunctionPairsProof.part1 hk hch hF g hg hg1 P₀ N,
    fun Y hY P hP N a => ConstantOfValuation.part2 hk hF Y hY P hP N a,
    fun hg P P₀ hne => SimplePoleDegree.part3 hk hF hg P P₀ hne⟩

end G
end PadicSections
