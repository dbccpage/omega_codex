import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.DivisorNorm.Statement

namespace PadicSections
namespace H

open PadicSections.B

section

variable {K F' F : Type} [Field K] [Field F'] [Field F] [Algebra K F'] [Algebra K F]
  [Algebra F' F] [IsScalarTower K F' F]

theorem LNormA_comap_ne_top [Algebra.IsIntegral F' F] (Q : ValuationSubring F) (hQ : Q ≠ ⊤) :
    Q.comap (algebraMap F' F) ≠ ⊤ := by
  intro h
  apply hQ
  refine eq_top_iff.2 fun x _ => ?_
  have hsub : ∀ a : F', algebraMap F' F a ∈ Q := fun a => by
    have : a ∈ Q.comap (algebraMap F' F) := by rw [h]; exact ValuationSubring.mem_top a
    exact ValuationSubring.mem_comap.1 this
  obtain ⟨p, hm, hp⟩ := Algebra.IsIntegral.isIntegral (R := F') x
  let φ : F' →+* Q := (algebraMap F' F).codRestrict Q hsub
  have hc : (algebraMap Q F).comp φ = algebraMap F' F := by ext a; rfl
  have hx : IsIntegral Q x := ⟨p.map φ, hm.map φ, by rw [Polynomial.eval₂_map, hc]; exact hp⟩
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hx
  exact y.2

def LNormA_res [Algebra.IsIntegral F' F] (Q : HPlace K F) : HPlace K F' :=
  ⟨Q.1.comap (algebraMap F' F), fun c => by
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]; exact Q.2.1 c,
    LNormA_comap_ne_top Q.1 Q.2.2⟩

theorem LNormA_mem_res [Algebra.IsIntegral F' F] (Q : HPlace K F) (a : F') :
    a ∈ (LNormA_res Q).1 ↔ algebraMap F' F a ∈ Q.1 := ValuationSubring.mem_comap

theorem LNormA_res_eq [Algebra.IsIntegral F' F] (Q : HPlace K F) (P : HPlace K F')
    (h : ∀ a : F', a ∈ P.1 ↔ algebraMap F' F a ∈ Q.1) : LNormA_res Q = P :=
  Subtype.ext (ValuationSubring.ext _ _ fun a => (LNormA_mem_res Q a).trans (h a).symm)

noncomputable def DivisorRestrictionPushforward [Algebra.IsIntegral F' F] : HDiv K F →+ HDiv K F' :=
  Finsupp.mapDomain.addMonoidHom LNormA_res

theorem divisorRestrictionPushforward_single [Algebra.IsIntegral F' F] (Q : HPlace K F) (n : ℤ) :
    DivisorRestrictionPushforward (F' := F') (Finsupp.single Q n) = Finsupp.single (LNormA_res (F' := F') Q) n := by
  simp [DivisorRestrictionPushforward, Finsupp.mapDomain_single]

end


section

variable {K F' F : Type} [Field K] [Field F'] [Field F] [Algebra K F'] [Algebra K F]
  [Algebra F' F] [IsScalarTower K F' F] [Algebra.IsIntegral F' F]

theorem LNormA_res_push (s : ConstantPreservingAut₃ K F) (s' : ConstantPreservingAut₃ K F')
    (hs : ∀ a : F', s.σ (algebraMap F' F a) = algebraMap F' F (s'.σ a)) (Q : HPlace K F) :
    LNormA_res (F' := F') (HPlace.push s Q) = HPlace.push s' (LNormA_res Q) := by
  apply Subtype.ext
  refine ValuationSubring.ext _ _ fun a => ?_
  have e : s.σ.symm (algebraMap F' F a) = algebraMap F' F (s'.σ.symm a) := by
    apply s.σ.injective
    rw [RingEquiv.apply_symm_apply, hs, RingEquiv.apply_symm_apply]
  change a ∈ (LNormA_res (HPlace.push s Q)).1 ↔ a ∈ (LNormA_res Q).1.comap s'.σ.symm.toRingHom
  rw [LNormA_mem_res, ValuationSubring.mem_comap, LNormA_mem_res]
  change s.σ.symm.toRingHom (algebraMap F' F a) ∈ Q.1 ↔ _
  change s.σ.symm (algebraMap F' F a) ∈ Q.1 ↔ _
  rw [e]; rfl

theorem divisorRestrictionPushforward_push (s : ConstantPreservingAut₃ K F) (s' : ConstantPreservingAut₃ K F')
    (hs : ∀ a : F', s.σ (algebraMap F' F a) = algebraMap F' F (s'.σ a)) (D : HDiv K F) :
    DivisorRestrictionPushforward (F' := F') (HDiv.push s D) = HDiv.push s' (DivisorRestrictionPushforward D) := by
  simp only [DivisorRestrictionPushforward, HDiv.push, Finsupp.mapDomain.addMonoidHom_apply]
  rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  congr 1
  funext Q
  exact LNormA_res_push s s' hs Q

theorem LNormA_exists_above (P : HPlace K F') : ∃ Q : HPlace K F, LNormA_res Q = P := by
  obtain ⟨B, hB, hloc⟩ := IsLocalRing.exists_factor_valuationRing
    ((algebraMap F' F).comp (algebraMap P.1 F'))
  have hB' : ∀ a : F', a ∈ P.1 → algebraMap F' F a ∈ B := fun a ha => hB ⟨a, ha⟩
  have key : ∀ a : F', algebraMap F' F a ∈ B → a ∈ P.1 := by
    intro a ha
    by_contra hna
    have ha0 : a ≠ 0 := fun h => hna (h ▸ P.1.zero_mem)
    have hi : a⁻¹ ∈ P.1 := (P.1.mem_or_inv_mem a).resolve_left hna
    set g := ((algebraMap F' F).comp (algebraMap P.1 F')).codRestrict B.toSubring hB
    have hu : IsUnit (g ⟨a⁻¹, hi⟩) := by
      refine isUnit_iff_exists_inv.2 ⟨⟨algebraMap F' F a, ha⟩, ?_⟩
      apply Subtype.ext
      change algebraMap F' F a⁻¹ * algebraMap F' F a = 1
      rw [← map_mul, inv_mul_cancel₀ ha0, map_one]
    have hu' : IsUnit (⟨a⁻¹, hi⟩ : P.1) := isUnit_of_map_unit g _ hu
    obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.1 hu'
    have hw' : a⁻¹ * (w : F') = 1 := congrArg Subtype.val hw
    have : (w : F') = a := by
      rw [← inv_mul_cancel_left₀ (inv_ne_zero ha0) (w : F'), hw', mul_one, inv_inv]
    exact hna (this ▸ w.2)
  have hne : B ≠ ⊤ := by
    intro h
    apply P.2.2
    refine eq_top_iff.2 fun a _ => key a ?_
    rw [h]; exact ValuationSubring.mem_top _
  refine ⟨⟨B, fun c => ?_, hne⟩, ?_⟩
  · rw [IsScalarTower.algebraMap_apply K F' F]; exact hB' _ (P.2.1 c)
  · exact LNormA_res_eq _ P fun a => ⟨hB' a, key a⟩

end

end H
end PadicSections
