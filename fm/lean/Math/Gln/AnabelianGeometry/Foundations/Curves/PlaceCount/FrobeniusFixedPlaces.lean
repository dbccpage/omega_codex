import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PointsFromCrossedMaps.LevelStatement
import Gln.AnabelianGeometry.Foundations.Curves.WeilBound.Main
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.PlaceFibres
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.PlaceStabilisers
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.GeometricTower.FrobeniusLift
import Gln.AnabelianGeometry.Foundations.Curves.WeightPushforward.FrobeniusOnConstants
import Gln.AnabelianGeometry.Foundations.Curves.WeightPushforward.IteratedTransport
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.FunctionField
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.Constants
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusFixedPlaceCount

open B HR GeometricTowerFields

variable {p : ℕ} {K : Type} [Field K]

private theorem isFun_tr (ka : Type) [Field ka] [Finite ka] [Algebra ka K]
    (k₁ : Subfield (AlgebraicClosure K)) (L₁ : IntermediateField K (AlgebraicClosure K))
    (hk : k₁ = closureConstantSubfield ka K) (hL : L₁ = ConstantFieldCompositum₃ ka K) [i₁ : Algebra k₁ L₁]
    (h₁ : ∀ x : k₁, ((algebraMap k₁ L₁ x : L₁) : AlgebraicClosure K) = x)
    (hK : IsFunField ka K) : IsFunField k₁ L₁ := by
  subst hk hL
  have : i₁ = constantExtensionAlgebra ka K :=
    Algebra.algebra_ext _ _ (fun x => Subtype.ext ((h₁ x).trans rfl))
  subst this
  exact constantExtension_isFunField ka K hK

theorem isFun (hp : p.Prime) (ka : Type) [Field ka] [Finite ka] [CharP ka p] [Algebra ka K]
    (hK : IsFunField ka K) : IsFunField (kk p K) (LL p K) :=
  isFun_tr ka _ _ (GeometricTowerConstants.constantsClosure_eq p ka K hp) (GeometricTowerConstants.constantExtension_eq p ka K hp) (fun _ => rfl) hK

theorem genus (hp : p.Prime) (ka : Type) [Field ka] [Finite ka] [CharP ka p] [Algebra ka K]
    (hK : IsFunField ka K) : ∃ g : ℕ, IsGenus (kk p K) (LL p K) g := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  haveI : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  haveI : IsAlgClosed (kk p K) := CcHypTwoB.isAlgClosed_closureConstants (K := K) p
  exact (PadicSections.V.CBaseT_base (kk p K) (LL p K) (isFun hp ka hK)).1


section Frob

variable (ph0 : HE.GK K) (q : ℕ) (hq : 0 < q)
  (hph : ∀ c : kk p K, ph0 (c : HE.Cl K) = (c : HE.Cl K) ^ q)

def sA [IsAlgClosed (kk p K)] : ConstantPreservingAut₃ (kk p K) (LL p K) where
  σ := (FrobeniusPlaceStabilizer.RestrictAutConstantExtension ph0 (FrobeniusPlaceStabilizer.aut_apply_mem_compositum ph0 q hph)).toRingEquiv
  keep c := ⟨c ^ q, Subtype.ext (by
      show ph0 (c : HE.Cl K) = ((c ^ q : kk p K) : HE.Cl K)
      rw [hph]; simp)⟩
  keep_symm c := by
    obtain ⟨c', hc'⟩ := IsAlgClosed.exists_pow_nat_eq c hq
    refine ⟨c', ?_⟩
    rw [RingEquiv.symm_apply_eq]
    apply Subtype.ext
    show (c : HE.Cl K) = ph0 (c' : HE.Cl K)
    rw [hph, ← hc']; simp

variable [IsAlgClosed (kk p K)]

theorem sA_frob (c : kk p K) :
    (sA ph0 q hq hph).σ (algebraMap (kk p K) (LL p K) c) = algebraMap (kk p K) (LL p K) (c ^ q) :=
  Subtype.ext (by
    show ph0 (c : HE.Cl K) = ((c ^ q : kk p K) : HE.Cl K)
    rw [hph]; simp)

theorem sA_iter (m : ℕ) (a : LL p K) :
    (((⇑(sA ph0 q hq hph).σ)^[m] a : LL p K) : HE.Cl K) = (ph0 ^ m) (a : HE.Cl K) := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', pow_succ', AlgEquiv.mul_apply, ← ih]
    rfl

theorem sA_orb (x : LL p K) : {y | ∃ m : ℕ, (⇑(sA ph0 q hq hph).σ)^[m] x = y}.Finite := by
  have hint : IsIntegral K (x : HE.Cl K) := Algebra.IsIntegral.isIntegral _
  have hne : minpoly K (x : HE.Cl K) ≠ 0 := minpoly.ne_zero hint
  refine ((minpoly K (x : HE.Cl K)).rootSet_finite (HE.Cl K)).preimage
    Subtype.val_injective.injOn |>.subset ?_
  rintro y ⟨m, rfl⟩
  show ((((⇑(sA ph0 q hq hph).σ)^[m] x : LL p K)) : HE.Cl K) ∈ (minpoly K (x : HE.Cl K)).rootSet (HE.Cl K)
  rw [sA_iter, Polynomial.mem_rootSet]
  refine ⟨hne, ?_⟩
  have := Polynomial.aeval_algHom_apply ((ph0 ^ m : HE.GK K) : HE.Cl K →ₐ[K] HE.Cl K)
    (x : HE.Cl K) (minpoly K (x : HE.Cl K))
  rw [minpoly.aeval, map_zero] at this
  exact this

theorem sA_fix (j : ℕ) (V : HPlace (kk p K) (LL p K)) :
    (HPlace.push (sA ph0 q hq hph))^[j] V = V ↔
      ∀ a b : LL p K, (ph0 ^ j) (a : HE.Cl K) = (b : HE.Cl K) → (a ∈ V.1 ↔ b ∈ V.1) := by
  let te := FrobeniusPlaceStabilizer.RestrictAutConstantExtension ph0 (FrobeniusPlaceStabilizer.aut_apply_mem_compositum ph0 q hph)
  let th : LL p K ≃+* LL p K := (te ^ j).toRingEquiv
  have hthc : ∀ y : LL p K, ((th y : LL p K) : HE.Cl K) = (ph0 ^ j) (y : HE.Cl K) :=
    fun y => FrobeniusPlaceStabilizer.restrictAutConstantExtension_pow ph0 _ j y
  have hth : ∀ y, th y = (⇑(sA ph0 q hq hph).σ)^[j] y := fun y =>
    Subtype.ext (by rw [hthc, sA_iter])
  rw [CcGEightM.push_fix_iff _ j th hth V]
  constructor
  · intro h a b hab
    have hb : b = th a := Subtype.ext (by rw [hthc]; exact hab.symm)
    subst hb
    have h2 : a ∈ V.1.comap th.toRingHom ↔ a ∈ V.1 := by rw [h]
    rw [ValuationSubring.mem_comap] at h2
    exact h2.symm
  · intro h
    ext a
    rw [ValuationSubring.mem_comap]
    exact (h a (th a) (hthc a).symm).symm

end Frob

theorem cnt (hp : p.Prime) (ka : Type) [Field ka] [Finite ka] [CharP ka p] [Algebra ka K]
    (hK : IsFunField ka K) : ∃ (g : ℕ) (P : Polynomial ℤ), P.natDegree = 2 * g ∧
      (∀ α ∈ (P.map (Int.castRingHom ℂ)).roots, ‖α‖ ^ 2 = (Nat.card ka : ℝ)) ∧
      ∀ j : ℕ, 1 ≤ j →
        {x : HPlace (kk p K) (LL p K) | EigenvalueRatioUnit.placeDegreeLog (Nat.card ka) (piK p K x) ∣ j}.Finite ∧
        (({x : HPlace (kk p K) (LL p K) | EigenvalueRatioUnit.placeDegreeLog (Nat.card ka) (piK p K x) ∣ j}.ncard : ℂ) =
          (Nat.card ka : ℂ) ^ j + 1 - ((P.map (Int.castRingHom ℂ)).roots.map (· ^ j)).sum) := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  haveI : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  haveI : IsAlgClosed (kk p K) := CcHypTwoB.isAlgClosed_closureConstants (K := K) p
  haveI : CharP (kk p K) p := CcGEightL.charP_kF
  letI := Fintype.ofFinite ka
  obtain ⟨d, -, hd⟩ := FiniteField.card ka p
  have hq : Nat.card ka = p ^ (d : ℕ) := by rw [Nat.card_eq_fintype_card, hd]
  obtain ⟨g, hg⟩ := genus hp ka hK
  obtain ⟨ph0, hph⟩ := existsFrobeniusLift_holds p hp ka K hK
  have hq0 : 0 < Nat.card ka := Nat.card_pos
  obtain ⟨P, -, hdeg, hR, hcnt, -⟩ := w1_holds p hp (kk p K) (LL p K)
    (fun x => by
      obtain ⟨m, hm, h⟩ := (CcHypTwoB.mem_closureConstants p).1 x.2
      exact ⟨m, hm, Subtype.ext (by rw [SubmonoidClass.coe_pow]; exact h)⟩)
    (isFun hp ka hK) g hg d d.2 (sA ph0 (Nat.card ka) hq0 hph)
    (fun c => by rw [sA_frob, hq]) (sA_orb ph0 _ hq0 hph)
  have hSt := FrobeniusPlaceStabilizer.holds_of_fib PlaceFiberCount.placeFibreCardEqDegree_holds p hp ka K hK
  refine ⟨g, P, hdeg, fun α hα => by rw [hR α hα, hq], fun j hj => ?_⟩
  have hset : {V : HPlace (kk p K) (LL p K) | (HPlace.push (sA ph0 (Nat.card ka) hq0 hph))^[j] V = V} =
      {x : HPlace (kk p K) (LL p K) | EigenvalueRatioUnit.placeDegreeLog (Nat.card ka) (piK p K x) ∣ j} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    rw [sA_fix]
    exact hSt ph0 hph j hj x
  obtain ⟨h1, h2, -⟩ := hcnt j hj
  rw [hset] at h1 h2
  refine ⟨h1, ?_⟩
  rw [h2, hq]

end FrobeniusFixedPlaceCount
end G
end PadicSections
