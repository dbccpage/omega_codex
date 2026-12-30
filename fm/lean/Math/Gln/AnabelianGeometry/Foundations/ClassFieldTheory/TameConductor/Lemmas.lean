import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.WithLevel.InertiaAverages
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.FrobeniusElements.WellDefinedValue
import Gln.AnabelianGeometry.Foundations.LFunctions.EulerProducts.CompleteHomogeneousSums
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.Reciprocity.PrincipalDivisorDegree
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.AutomorphismGroupCompact
import Gln.AnabelianGeometry.Foundations.Valuations.FunctionFieldPlaces.ConstantsInValuationRing
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.PlaceDegree

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

open FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem exists_pow_eq_one_of_isOpen_ker {G : Type} [Group G] (et : HE.GK K →* G)
    (ho : IsOpen ((et.ker : Subgroup (HE.GK K)) : Set (HE.GK K))) :
    ∃ n : ℕ, 0 < n ∧ ∀ g, et g ^ n = 1 := by
  have : CompactSpace (HE.GK K) := absoluteGaloisCompact_holds K
  have : Finite (HE.GK K ⧸ et.ker) := Subgroup.quotient_finite_of_isOpen _ ho
  refine ⟨Nat.card (HE.GK K ⧸ et.ker), Nat.card_pos, fun g => ?_⟩
  have h1 : (QuotientGroup.mk g : HE.GK K ⧸ et.ker) ^ Nat.card (HE.GK K ⧸ et.ker) = 1 :=
    pow_card_eq_one'
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, MonoidHom.mem_ker] at h1
  rw [← map_pow, h1]

theorem frobeniusDivisorProd_eq_prod_of_isDivOf {G : Type} [CommGroup G] (pi : B.HPlace ka K → Kˣ)
    (hpi : ∀ V, B.IsUnif V (pi V : K)) (M : Finset (B.HPlace ka K)) (et : HE.GK K →* G)
    {a : K} {D : B.HDiv ka K} (hD : B.IsDivOf ka K a D) (hM : ∀ v ∈ M, v.1.valuation (a - 1) < 1) :
    frobeniusDivisorProd M et D = ∏ x ∈ D.support, et (frX x) ^ D x := by
  unfold frobeniusDivisorProd Finsupp.prod
  refine Finset.prod_congr rfl fun x hx => ?_
  dsimp only
  split_ifs with hxM
  · exact absurd (divisor_apply_eq_zero_of_sub_one_lt_one pi hpi hD (hM x hxM)) (Finsupp.mem_support_iff.1 hx)
  · rfl

theorem frobeniusDivisorProd_eq_prod_of_eq_zero {G : Type} [CommGroup G] (M : Finset (B.HPlace ka K)) (et : HE.GK K →* G)
    {D : B.HDiv ka K} (hD : ∀ v ∈ M, D v = 0) :
    frobeniusDivisorProd M et D = ∏ x ∈ D.support, et (frX x) ^ D x := by
  unfold frobeniusDivisorProd Finsupp.prod
  refine Finset.prod_congr rfl fun x hx => ?_
  dsimp only
  split_ifs with hxM
  · exact absurd (hD x hxM) (Finsupp.mem_support_iff.1 hx)
  · rfl

theorem hecke_char_uniformizerIdele_eq {l : ℕ} [Fact l.Prime] {p : ℕ} (hp : p.Prime) [Finite ka] [CharP ka p]
    (hK : B.IsFunField ka K) (pi : B.HPlace ka K → Kˣ) (M : Finset (B.HPlace ka K))
    (ch : Ide ka K →* (PadicAlgCl l)ˣ) (et : HE.GK K →* (PadicAlgCl l)ˣ) (hG : GalOf pi M ch et)
    {D : B.HDiv ka K} (hD : ∀ v ∈ M, D v = 0) :
    ch (piE pi D) = frobeniusDivisorProd M et D := by
  rw [character_piE_eq_finsupp_prod, frobeniusDivisorProd_eq_prod_of_eq_zero M et hD]
  unfold Finsupp.prod
  refine Finset.prod_congr rfl fun x hx => ?_
  have hxM : x ∉ M := fun h => Finsupp.mem_support_iff.1 hx (hD x h)
  rw [hG.2.2 x hxM _ (isFrobeniusOverPlace_chosenFrobenius hp hK x)]

theorem isHecke_mono {R : Type} [CommMonoid R] {M0 M : Finset (B.HPlace ka K)}
    {ch : Ide ka K →* Rˣ} (h : IsHecke M0 ch) (hs : M0 ⊆ M) : IsHecke M ch :=
  ⟨h.1, h.2.1, fun x hx hM => h.2.2 x hx fun v hv => hM v (hs hv)⟩

def placeBelowValuationSubring₂ [Finite ka] (w : ValuationSubring (HE.Cl K)) (hw : w ≠ ⊤) : B.HPlace ka K :=
  ⟨HE.below w, fun c => FunctionFieldLFunctionRoots.constantsMemValuationRing_holds ka K (HE.below w) c, PlaceBelowFiniteField.below_ne_top w hw⟩

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
