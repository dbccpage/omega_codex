import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerRelation.DivisorRepresentatives

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

section
variable {k F k' F' : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Field k']
  [IsAlgClosed k'] [Field F'] [Algebra k' F']
variable {n : ℕ} {β : HPlace k F ≃ HPlace k' F'} {S : F → F' → Prop}

theorem deg_eq_zero_of_deg_add_zsmul_eq_zero (hn : 0 < n) {X Y : HDiv k F} (hX : X.deg = 0)
    (h : (X + (n : ℤ) • Y).deg = 0) : Y.deg = 0 := by
  rw [divisor_deg_add₁₀, divisor_deg_zsmul₆, hX, zero_add] at h
  exact (mul_eq_zero.1 h).resolve_left (by exact_mod_cast hn.ne')

def ChosenAttachedDivisor (hF' : IsFunField k' F') (hS : IsKummerRelation n β S) (x : WGa k F n) : HDiv k' F' :=
  Classical.choose (exists_isAttachedDivisor hF' hS x.2.2)

theorem chosenAttachedDivisor_spec (hF' : IsFunField k' F') (hS : IsKummerRelation n β S) (x : WGa k F n) :
    IsAttachedDivisor n β S x.1.1 x.1.2 (ChosenAttachedDivisor hF' hS x) :=
  Classical.choose_spec (exists_isAttachedDivisor hF' hS x.2.2)

theorem mk_chosenAttachedDivisor_eq_iff (hF : IsFunField k F) (hF' : IsFunField k' F') (hn : 0 < n)
    (hS : IsKummerRelation n β S) (x : WGa k F n) (D' : HDiv k' F') :
    (QuotientAddGroup.mk (ChosenAttachedDivisor hF' hS x) : Pic k' F') = QuotientAddGroup.mk D' ↔
      IsAttachedDivisor n β S x.1.1 x.1.2 D' := by
  rw [QuotientAddGroup.eq, neg_add_eq_sub]
  exact ⟨fun h => isAttachedDivisor_of_sub_mem_prin hS (chosenAttachedDivisor_spec hF' hS x) h,
    fun h => isAttachedDivisor_sub_mem_prin hF hF' hn hS h (chosenAttachedDivisor_spec hF' hS x)⟩

def AttachedPicHom (hF : IsFunField k F) (hF' : IsFunField k' F') (hn : 0 < n) (hS : IsKummerRelation n β S) :
    WGa k F n →+ Pic k' F' where
  toFun x := QuotientAddGroup.mk (ChosenAttachedDivisor hF' hS x)
  map_zero' := by
    show _ = (QuotientAddGroup.mk (0 : HDiv k' F') : Pic k' F')
    exact (mk_chosenAttachedDivisor_eq_iff hF hF' hn hS 0 0).2 (isAttachedDivisor_zero hn hS (Prin k F).zero_mem)
  map_add' x y := by
    show _ = (QuotientAddGroup.mk (ChosenAttachedDivisor hF' hS x + ChosenAttachedDivisor hF' hS y) : Pic k' F')
    exact (mk_chosenAttachedDivisor_eq_iff hF hF' hn hS (x + y) _).2
      (isAttachedDivisor_add hS (chosenAttachedDivisor_spec hF' hS x) (chosenAttachedDivisor_spec hF' hS y))

theorem attachedPicHom_eq_mk_iff (hF : IsFunField k F) (hF' : IsFunField k' F') (hn : 0 < n)
    (hS : IsKummerRelation n β S) (x : WGa k F n) (D' : HDiv k' F') :
    AttachedPicHom hF hF' hn hS x = QuotientAddGroup.mk D' ↔ IsAttachedDivisor n β S x.1.1 x.1.2 D' :=
  mk_chosenAttachedDivisor_eq_iff hF hF' hn hS x D'

theorem attachedPicHom_tin (p l : ℕ) (hF : IsFunField k F) (hF' : IsFunField k' F') (hn : 0 < n)
    (hS : IsKummerRelation n β S) (hdeg : ∀ X : HDiv k F, (divisorEquivOfPlaceEquiv β X).deg = X.deg)
    (hG : ∀ (A B D : HDiv k F) (D' : HDiv k' F') (f : F) (f' : F'), IsReducedPair A B →
      IsDivOf k F f (A - B + (n : ℤ) • D) → S f f' →
      IsDivOf k' F' f' (divisorEquivOfPlaceEquiv β A - divisorEquivOfPlaceEquiv β B + (n : ℤ) • D') →
        (NoExactFormTriple p l n A B D ↔ NoExactFormTriple p l n (divisorEquivOfPlaceEquiv β A) (divisorEquivOfPlaceEquiv β B) D')) :
    TIn p l n β (AttachedPicHom hF hF' hn hS) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro E' D' hE'
    obtain ⟨hD'0, f', hf0, hf'⟩ := (mem_divisorRootPairs_iff n E' D').1 hE'
    obtain ⟨f, hff'⟩ := hS.tot' f' hf0
    obtain ⟨Df, hDf⟩ := nonzeroFunctionHasDivisor_holds k F hF f (hS.ne f f' hff').1
    obtain ⟨N, hN⟩ := hS.div f f' Df _ hff' hDf hf'
    have hc : Df = (divisorEquivOfPlaceEquiv β).symm E' + (n : ℤ) • (divisorEquivOfPlaceEquiv β).symm (D' - N) := by
      apply (divisorEquivOfPlaceEquiv β).injective
      rw [map_add, map_zsmul, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply,
        eq_sub_of_add_eq hN.symm, smul_sub]
      abel
    have hE0 : E'.deg = 0 := by
      have h := principalDivisorDegreeZeroAlgClosed_holds k' F' hF' _ ⟨f', hf0, hf'⟩
      rwa [divisor_deg_add₁₀, divisor_deg_zsmul₆, hD'0, mul_zero, add_zero] at h
    have hsE0 : ((divisorEquivOfPlaceEquiv β).symm E').deg = 0 := by
      rw [← hdeg, AddEquiv.apply_symm_apply, hE0]
    have hDf0 := principalDivisorDegreeZeroAlgClosed_holds k F hF Df ⟨f, (hS.ne f f' hff').1, hDf⟩
    rw [hc] at hDf hDf0
    refine ⟨(divisorEquivOfPlaceEquiv β).symm (D' - N), ⟨deg_eq_zero_of_deg_add_zsmul_eq_zero hn hsE0 hDf0, f, (hS.ne f f' hff').1, hDf⟩, ?_⟩
    refine (attachedPicHom_eq_mk_iff hF hF' hn hS _ D').2 ⟨f, f', hDf, hff', ?_⟩
    show IsDivOf k' F' f' (divisorEquivOfPlaceEquiv β ((divisorEquivOfPlaceEquiv β).symm E') + (n : ℤ) • D')
    rw [AddEquiv.apply_symm_apply]
    exact hf'
  · intro x D' h
    obtain ⟨f, f', hd, hs, hd'⟩ := (attachedPicHom_eq_mk_iff hF hF' hn hS x D').1 h
    have hx0 : x.1.2.deg = 0 := x.2.1
    have hE : x.1.1.deg = 0 := by
      have h1 := principalDivisorDegreeZeroAlgClosed_holds k F hF _ ⟨f, (hS.ne f f' hs).1, hd⟩
      rwa [divisor_deg_add₁₀, divisor_deg_zsmul₆, hx0, mul_zero, add_zero] at h1
    have hbE : (divisorEquivOfPlaceEquiv β x.1.1).deg = 0 := by rw [hdeg, hE]
    have h2 := principalDivisorDegreeZeroAlgClosed_holds k' F' hF' _ ⟨f', (hS.ne f f' hs).2, hd'⟩
    exact ⟨deg_eq_zero_of_deg_add_zsmul_eq_zero hn hbE h2, f', (hS.ne f f' hs).2, hd'⟩
  · intro D h hD
    show _ = (QuotientAddGroup.mk (0 : HDiv k' F') : Pic k' F')
    exact (attachedPicHom_eq_mk_iff hF hF' hn hS _ 0).2 (isAttachedDivisor_zero hn hS hD)
  · intro A B D h D' hRP hmp
    obtain ⟨f, f', hd, hs, hd'⟩ := (attachedPicHom_eq_mk_iff hF hF' hn hS _ D').1 hmp
    refine hG A B D D' f f' hRP hd hs ?_
    have hd'' : IsDivOf k' F' f' (divisorEquivOfPlaceEquiv β (A - B) + (n : ℤ) • D') := hd'
    rwa [map_sub] at hd''
end

end G
end PadicSections

end
