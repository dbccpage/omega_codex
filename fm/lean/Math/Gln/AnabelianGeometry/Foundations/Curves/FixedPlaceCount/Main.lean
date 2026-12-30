import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FixedPlaceCount.FiberFiniteness
import Gln.AnabelianGeometry.Foundations.Curves.FixedPlaceCount.GeometricAction
import Gln.AnabelianGeometry.Foundations.Curves.SClassGroup.PlacesBoundedDegree

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open B CurveTraceFormula GeometricTowerFields GeometricPlaceAction PlaceRestrictionFrobenius PlaceBelowConstantExt

theorem fixedPlacePairCount_holds : FixedPlacePairCount := by
  intro l p _ hp hlp ka K _ _ _ _ _ hK pi hpi E _ _ _ _ _ j W hG hDg s hs1 hs2 hs3 f ch et hf3 hH hGal
    L' _ SL O _ ι ρ act Ψ U Γ _ _ lift σΓ ph0 hS m hm
  obtain ⟨hDat, hk1, hk2, hph, hkeep⟩ := towerSetupConsequences_holds l p hp hlp ka K hK pi hpi E j W hG hDg
    s hs1 hs2 hs3 f ch et hf3 hH hGal L' SL O ι ρ act Ψ U Γ lift σΓ ph0 hS m hm
  obtain ⟨h1, hSL, -, -, -, -, -, -, -, -, -, -, -, hact, -, -, -, -, -, -, hUfix, -,
    -, -, hls, -, -, -, -⟩ := hS
  have hU : ∀ u ∈ U, ∀ a ∈ L', u a = a := fun u hu a ha => hUfix u hu ⟨a, ha⟩
  have hRes := placeRestrictsToPlace_holds p K L' h1
  let bel : HPlace (kk p K) L' → B.HPlace ka K := fun x =>
    ⟨x.1.comap (algebraMap K L'), fun c => (hRes x).2.2 ka c, (hRes x).2.1⟩
  have hfix : ∀ γ (x : HPlace (kk p K) L'), phFix (act (lift γ * ph0 ^ m)) x ↔
      x.1.comap (restrictAutToStableSubfield L' (lift γ * ph0 ^ m) (hkeep γ)) = x.1 := by
    intro γ x
    rw [← phFix_iff L' _ (hkeep γ) x.1]
    unfold phFix
    refine forall_congr' fun a => forall_congr' fun b => ?_
    have e : act (lift γ * ph0 ^ m) (algebraMap L' (twT (kk p K) L' (HE.Cl K) l SL) a) =
        algebraMap L' (twT (kk p K) L' (HE.Cl K) l SL) b ↔
        (lift γ * ph0 ^ m) (a : HE.Cl K) = (b : HE.Cl K) := by
      rw [Subtype.ext_iff, hact]; rfl
    rw [e]
  have hSt := FrobeniusPlaceStabilizer.holds_of_fib PlaceFiberCount.placeFibreCardEqDegree_holds p hp ka K hK
    ph0 hph m hm
  have hmaps : ∀ γ x, x ∉ SL → phFix (act (lift γ * ph0 ^ m)) x → bel x ∉ f ∧ (bel x).deg ∣ m := by
    intro γ x hxS hx
    refine ⟨fun hbf => hxS (by rw [hSL]; exact ⟨bel x, hbf, rfl⟩), ?_⟩
    have hx' := (phFix_iff L' _ (hkeep γ) x.1).2 ((hfix γ x).1 hx)
    have hy : ∀ a b : LL p K, (ph0 ^ m) (a : HE.Cl K) = b →
        (a ∈ (yP L' h1 x).1 ↔ b ∈ (yP L' h1 x).1) := by
      intro a b hab
      refine hx' (IntermediateField.inclusion (GeometricFixesConstants.constantExtension_le_of_algebraMap_coe L' h1) a)
        (IntermediateField.inclusion (GeometricFixesConstants.constantExtension_le_of_algebraMap_coe L' h1) b) ?_
      show (lift γ * ph0 ^ m) (a : HE.Cl K) = (b : HE.Cl K)
      rw [AlgEquiv.mul_apply, hab]
      exact GeometricFixesConstants.geometric_apply_of_mem_constantExtension _ (hDat.2.2.2 γ) _ b.2
    have hd := (hSt (yP L' h1 x)).1 hy
    rw [piK_yP_eq_comap] at hd
    have hdeg1 : 1 ≤ (bel x).deg := place_deg_pos_of_isFunField hp hK (bel x)
    have hdF := PlaceFiberCount.residueDegree_eq_place_deg ka K (bel x) hdeg1
    have : EigenvalueRatioUnit.placeDegreeLog (Nat.card ka) (x.1.comap (algebraMap K L')) = (bel x).deg := hdF
    rw [this] at hd; exact hd
  refine ⟨bel, fun x => rfl, ?_, ?_, hmaps, ?_⟩
  · refine (finite_places_deg_le hK m).subset fun v hv => ?_
    exact Nat.le_of_dvd hm hv.2
  · intro γ
    have hV : {v : B.HPlace ka K | v ∉ f ∧ v.deg ∣ m}.Finite :=
      (finite_places_deg_le hK m).subset fun v hv => Nat.le_of_dvd hm hv.2
    refine (hV.biUnion fun v _ => PlaceFiberFinite.fib_fin L' h1 hp ka hK hDat U hU hls v).subset ?_
    intro x hx
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨bel x, hmaps γ x hx.1 hx.2, rfl⟩
  · intro v hvf hvd
    rw [← FixedPlaceCountPart07.cnt_v L' h1 hp ka hK hDat U hU hls ph0 m hm hk1 hk2 hph hkeep v hvd]
    refine Finset.sum_congr rfl fun γ _ => ?_
    congr 1
    ext x
    simp only [Set.mem_ofPred_eq]
    rw [hfix γ x]
    constructor
    · rintro ⟨-, h2, h3⟩; exact ⟨congrArg Subtype.val h3, h2⟩
    · rintro ⟨h2, h3⟩
      have hb : bel x = v := Subtype.ext h2
      refine ⟨fun hxS => ?_, h3, hb⟩
      rw [hSL] at hxS
      obtain ⟨y, hyf, hy⟩ := hxS
      have : y = v := Subtype.ext (hy.symm.trans h2)
      exact hvf (this ▸ hyf)

end FunctionFieldLFunctionRoots
end G
end PadicSections
