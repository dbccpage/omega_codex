import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.KummerCharacters.RootsOfUnity
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.KummerCharacters.LAdicValues
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.KummerSelmerCount.TameCount
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.KummerTheory.RootsOfUnity

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem kummerSelmerInjection_of (hB : Base) : KummerSelmerInjection := by
  intro l p _ hp hlp ka K _ _ _ _ _ hKf M n norms_le_uniformBound hFiniteAdelicSubgroup
  obtain ⟨hn, hpn, hdvd, -⟩ := norms_le_uniformBound
  haveI : NeZero n := ⟨hn.ne'⟩
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  obtain ⟨ζ0, hζ0⟩ := exists_isPrimitiveRoot_of_dvd_card_sub_one hn hdvd
  have hζ := hζ0.map_of_injective (algebraMap ka K).injective
  have hζCl := hζ.map_of_injective (algebraMap K (HE.Cl K)).injective
  obtain ⟨ξ, hξ⟩ := PadicSections.K.ConstantRootsOfUnity.prim (PadicAlgCl l) n hn
  obtain ⟨ι, hι⟩ := exists_injective_rootsOfUnity_hom hζCl hξ
  let φ : SelmerUnitSubgroup ka K M n →* (HE.GK K →* (PadicAlgCl l)ˣ) :=
    (kummerCharacterEmbedded n hζ ι).comp (SelmerUnitSubgroup ka K M n).subtype
  have hN : (NthPowerSubgroup K n).subgroupOf (SelmerUnitSubgroup ka K M n) ≤ φ.ker := fun x hx => by
    rw [Subgroup.mem_subgroupOf] at hx
    exact kummerCharacterEmbedded_pow n hζ ι _ hx
  let F := QuotientGroup.lift ((NthPowerSubgroup K n).subgroupOf (SelmerUnitSubgroup ka K M n)) φ hN
  have hF : ∀ x : KummerSelmerGroup ka K M n, F x ∈ GaloisCharacterSet l M n := by
    intro x
    induction x using QuotientGroup.induction_on with
    | H a =>
      rw [QuotientGroup.lift_mk]
      exact kummerCharacterEmbedded_mem l n hζ0 ι (hB ka K hKf).1 M a a.2
  let G : KummerSelmerGroup ka K M n → GaloisCharacterSet l M n := fun x => ⟨F x, hF x⟩
  have hG : Function.Injective G := by
    intro x y hxy
    have hxy' : F x = F y := congrArg Subtype.val hxy
    induction x using QuotientGroup.induction_on with
    | H a =>
      induction y using QuotientGroup.induction_on with
      | H b =>
        rw [QuotientGroup.lift_mk, QuotientGroup.lift_mk] at hxy'
        apply QuotientGroup.eq.2
        rw [Subgroup.mem_subgroupOf]
        apply kummerCharacterEmbedded_ker hp n hpn hζ ι hι
        have : φ (a⁻¹ * b) = 1 := by rw [map_mul, map_inv, hxy', inv_mul_cancel]
        exact this
  haveI := hFiniteAdelicSubgroup.to_subtype
  exact Nat.card_le_card_of_injective G hG

theorem tameCharacterCount_of2 (hR : ArtinReciprocityCharacters) (hI : ChebotarevGaloisCharacterUnique) (hB : Base) (hF : FunctionFieldDivisorFiniteness) (hH : HeckeCharacterCountUpperBound)
    (hS : SelmerGroupCardLowerBound) : TameCharacterCount :=
  tameCharacterCount_of hR hI hB hF hH hS (kummerSelmerInjection_of hB)

end FunctionFieldLFunctionRoots
end G
end PadicSections
