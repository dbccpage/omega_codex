import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChebotarevClassCount.InvariantDivisors
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusEigenvectors.PicardTorsion
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.AutomorphismsPreserveDegree

namespace PadicSections
namespace G

open AbsoluteGrothendieck.ClassGroupPTorsion PadicSections.B PadicSections.O

theorem push_eq_self_of_invariant {k F : Type} [Field k] [Field F] [Algebra k F] (s0 : ConstantPreservingAut₃ k F)
    (E : HDiv k F) (h : Inv (K.PlacePermOfAut s0) E) : HDiv.push s0 E = E := by
  ext W
  rw [← HPlace.push_inv s0 W, HDiv.push_apply]
  exact (h _).symm

noncomputable def PicZeroToClassGroup (k F : Type) [Field k] [Field F] [Algebra k F] :
    PicardZero k F →+ HDiv k F ⧸ Prin k F :=
  QuotientAddGroup.lift _ ((QuotientAddGroup.mk' (Prin k F)).comp (DegreeZeroDivisors k F).subtype) fun x hx => by
    rw [AddSubgroup.mem_addSubgroupOf] at hx
    simp only [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, AddSubgroup.coe_subtype,
      QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    exact hx

theorem finite_invariant_classes₂ {k F : Type} [Field k] [Field F] [Algebra k F] (hk : IsAlgClosed k)
    (hF : IsFunField k F) (q : ℕ) (s0 : ConstantPreservingAut₃ k F) (hq : ∃ d : ℕ, 1 ≤ d ∧ q = ringChar k ^ d)
    (hs : ∀ c : k, s0.σ (algebraMap k F c) = algebraMap k F c ^ q)
    (ho : ∀ x : F, {y | ∃ m : ℕ, (⇑s0.σ)^[m] x = y}.Finite) :
    Finite (InvariantDegreeZeroClasses (K.PlacePermOfAut s0) (Prin k F)) := by
  have : IsAlgClosed k := hk
  obtain ⟨hA, -⟩ := picZero_frobenius_eigenvector_bound k F hk hF placeDegreeAutInvariant_holds q s0 hq hs ho
  obtain ⟨-, -, -, -, -, hdeg, -⟩ := PadicSections.V.CBaseT_base k F hF
  have hsub : (InvariantDegreeZeroClasses (K.PlacePermOfAut s0) (Prin k F) : Set (HDiv k F ⧸ Prin k F)) ⊆
      PicZeroToClassGroup k F '' {y : PicardZero k F | PicardZero.push placeDegreeAutInvariant_holds s0 y = y} := by
    intro c hc
    obtain ⟨E, hE, rfl⟩ := AddSubgroup.mem_map.1 hc
    have hE0 : E ∈ DegreeZeroDivisors k F := by
      show HDiv.deg E = 0
      rw [← dg_eq_deg_of_places_deg_one hdeg E]; exact hE.2
    refine ⟨QuotientAddGroup.mk ⟨E, hE0⟩, ?_, rfl⟩
    show QuotientAddGroup.mk (DegreeZeroDivisors.push placeDegreeAutInvariant_holds s0 ⟨E, hE0⟩) = _
    congr 1
    exact Subtype.ext (push_eq_self_of_invariant s0 E hE.1)
  exact ((hA.image _).subset hsub).to_subtype

end G
end PadicSections
