import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Chebotarev.ClassCountStatements
import Gln.AnabelianGeometry.Foundations.Curves.ChebotarevClassCount.AbstractCount
import Gln.AnabelianGeometry.Foundations.Curves.ChebotarevClassCount.FiniteInvariantClasses
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PrincipalDegreeZero

namespace PadicSections
namespace G
namespace FunctionFieldChebotarev

open AbsoluteGrothendieck.ClassGroupPTorsion PadicSections.B PadicSections.O

theorem charP_of_common_extension {ka k L : Type} [Field ka] [Field k] [Field L] (f : ka →+* L) (f' : k →+* L)
    (p : ℕ) [CharP ka p] : CharP k p := by
  have : CharP L p := (f.charP_iff_charP p).1 inferInstance
  exact (f'.charP_iff_charP p).2 this

theorem placePermOfAut_pow {k F : Type} [Field k] [Field F] [Algebra k F] (s0 : ConstantPreservingAut₃ k F) (r : ℕ) :
    K.PlacePermOfAut s0 ^ r = K.PlacePermOfAut (ConstantPreservingAutPowers.pow s0 r) := by
  ext V
  rw [K.placePermOfAut_pow_eq_push_pow]
  rfl

theorem finite_orbit_pow {k F : Type} [Field k] [Field F] [Algebra k F] (s0 : ConstantPreservingAut₃ k F)
    (ho : ∀ x : F, {y : F | ∃ m : ℕ, (⇑s0.σ)^[m] x = y}.Finite) (r : ℕ) :
    ∀ x : F, {y : F | ∃ m : ℕ, (⇑(ConstantPreservingAutPowers.pow s0 r).σ)^[m] x = y}.Finite := by
  intro x
  refine (ho x).subset ?_
  rintro y ⟨m, rfl⟩
  refine ⟨r * m, ?_⟩
  have e : (⇑(ConstantPreservingAutPowers.pow s0 r).σ) = (⇑s0.σ)^[r] := funext fun z => constantPreservingAut_pow_apply₂ s0 r z
  rw [e, ← Function.iterate_mul]

theorem twisted_frobenius_class_count_holds : TwistClassCountsInvariantDegree := by
  intro ka E E₁ _ _ _ _ _ _ hF hfd hG σ T
  have hk : IsAlgClosed T.k := T.ac
  have hFL : IsFunField T.k T.L := T.fun_field
  obtain ⟨⟨g, hg⟩, -, -, -, -, hdeg, -⟩ := PadicSections.V.CBaseT_base T.k T.L hFL
  have : Fintype ka := Fintype.ofFinite ka
  set p := ringChar ka with hp
  have : CharP ka p := ringChar.charP ka
  obtain ⟨n, hpp, hcard⟩ := FiniteField.card ka p
  have : CharP T.k p := charP_of_common_extension
    ((algebraMap E₁ T.L).comp ((algebraMap E E₁).comp (algebraMap ka E))) (algebraMap T.k T.L) p
  have hrk : ringChar T.k = p := ringChar.eq T.k p
  set e := (n : ℕ) * T.a with he
  have he0 : 0 < e := Nat.mul_pos n.pos T.a_pos
  have hQ : Nat.card ka ^ T.a = p ^ e := by
    rw [Nat.card_eq_fintype_card, hcard, ← pow_mul]
  have hc : ∀ c : T.k, T.ps.σ (algebraMap T.k T.L c) = algebraMap T.k T.L (c ^ (p ^ e)) := by
    intro c; rw [T.frob, hQ]
  have hQ2 : 2 ≤ p ^ e := le_trans hpp.two_le (Nat.le_self_pow he0.ne' p)
  have hfin : ∀ r : ℕ, 1 ≤ r → Finite (InvariantDegreeZeroClasses (K.PlacePermOfAut T.ps ^ r) (Prin T.k T.L)) := by
    intro r hr
    rw [placePermOfAut_pow]
    refine finite_invariant_classes₂ hk hFL ((p ^ e) ^ r) (ConstantPreservingAutPowers.pow T.ps r)
      ⟨e * r, Nat.mul_pos he0 hr, by rw [hrk]; exact (pow_mul p e r).symm⟩ (fun c => ?_) (finite_orbit_pow T.ps T.orb r)
    rw [pow_algebraMap_const_frobenius T.ps (p ^ e) hc r c, map_pow]
  refine ⟨g, fun r => Nat.card (InvariantDegreeZeroClasses (K.PlacePermOfAut T.ps ^ r) (Prin T.k T.L)), fun r hr => ⟨?_, ?_⟩⟩
  · have := hfin r hr
    exact Nat.card_pos
  · intro m hm ⟨D0, hD0, hd0⟩
    have hcnt := count_invariant_class_large_degree hFL p hpp T.ps e he0 hc g hg r hr
    have hpr : ∀ D ∈ Prin T.k T.L, dg D = 0 := by
      intro D hD
      rw [dg_eq_deg_of_places_deg_one hdeg D]
      exact PadicSections.V.principal_degree_zero_of_riemannRoch PadicSections.V.CBaseT_base PadicSections.K.riemannRoch_algClosed T.k T.L hFL D hD
    have h := ncard_effective_mul_eq_card_classes (K.PlacePermOfAut T.ps ^ r) (Prin T.k T.L) ((p ^ e) ^ r) g
      (le_trans hQ2 (Nat.le_self_pow (by omega) _)) hpr (hfin r hr) hcnt m hm D0 hD0 hd0
    rw [hQ]
    push_cast at h ⊢
    exact h

end FunctionFieldChebotarev
end G
end PadicSections
