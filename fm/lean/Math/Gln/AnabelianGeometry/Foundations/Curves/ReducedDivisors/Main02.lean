import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.Existence

noncomputable section

namespace PadicSections
namespace G
namespace PrincipalDegreeZero

open B V ReducedDivisorUniqueness ReducedDivisorExistence

theorem mem_Div0_of_mem_Prin {k N : Type} [Field k] [Field N] [Algebra k N] [IsAlgClosed k]
    (hF : IsFunField k N) {P : HDiv k N} (hP : P ∈ Prin k N) : P ∈ DegreeZeroDivisors k N :=
  AddMonoidHom.mem_ker.2 (principal_degree_zero_of_riemannRoch CBaseT_base K.riemannRoch_by_repartitions k N hF P hP)

end PrincipalDegreeZero

open B V ReducedDivisorUniqueness ReducedDivisorExistence

theorem reducedDivisorsPicTorsionBijection_holds : MarkedCurveModel.ReducedDivisorsPicTorsionBijection := by
  intro k N _ _ _ hk hF gN hg x hx M hM
  have := hk
  refine ⟨fun c hc => ?_, fun E hE => ?_⟩
  · obtain ⟨⟨D, hD⟩, rfl⟩ := QuotientAddGroup.mk_surjective c
    have hD0 : D.deg = 0 := AddMonoidHom.mem_ker.1 hD
    obtain ⟨E, hE0, hEL, hEP⟩ := ReducedDivisorExistence.exist hF hg hx D hD0
    have hsh : MarkedCurveModel.divisorShiftAt x E ∈ DegreeZeroDivisors k N := by
      have e : MarkedCurveModel.divisorShiftAt x E = (MarkedCurveModel.divisorShiftAt x E - D) + D := by abel
      rw [e]
      exact add_mem (PrincipalDegreeZero.mem_Div0_of_mem_Prin hF hEP) hD
    have hcls : (QuotientAddGroup.mk ⟨_, hsh⟩ : PicardZero k N) = QuotientAddGroup.mk ⟨D, hD⟩ := by
      rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
      have := neg_mem hEP
      convert this using 1
      simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg]
      abel
    have htors : (M : ℤ) • MarkedCurveModel.divisorShiftAt x E ∈ Prin k N := by
      have h1 : M • (QuotientAddGroup.mk ⟨_, hsh⟩ : PicardZero k N) = 0 := by rw [hcls]; exact hc
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
        AddSubgroup.mem_addSubgroupOf] at h1
      rw [natCast_zsmul]
      simpa using h1
    refine ⟨E, ⟨⟨hE0, hEL, htors⟩, hsh, hcls⟩, ?_⟩
    rintro E' ⟨⟨hE'0, hE'L, -⟩, hsh', hcls'⟩
    have h2 : (QuotientAddGroup.mk ⟨_, hsh'⟩ : PicardZero k N) = QuotientAddGroup.mk ⟨_, hsh⟩ :=
      hcls'.trans hcls.symm
    rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at h2
    have h3 : MarkedCurveModel.divisorShiftAt x E' - MarkedCurveModel.divisorShiftAt x E ∈ Prin k N := by
      have := neg_mem h2
      convert this using 1
      simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg]
      abel
    exact ReducedDivisorUniqueness.uniq hF hg hE'0 hE'L hE0 hEL h3
  · obtain ⟨-, hEL, -⟩ := hE
    have h1 := (hg.1 (E - Finsupp.single x 1)).2
    rw [hEL, finrank_bot, RiemannRochInterpolation.deg_sub, deg_single_one hx] at h1
    push_cast at h1
    omega

end G
end PadicSections
