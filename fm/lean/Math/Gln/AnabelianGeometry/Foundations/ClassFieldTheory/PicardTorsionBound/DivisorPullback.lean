import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.GenusInvariance
import Gln.AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.Main
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerRelation.Galois
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.EqualFieldAutomorphisms
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtensionGenus.GenusInequality
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.LaurentExpansion

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace DivisorConorm

open B

attribute [local instance] constantExtensionAlgebra

variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]

theorem lower (W : HPlace (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K)) :
    ∃ V : HPlace ka K, W.1.comap (algebraMap K (ConstantFieldCompositum₃ ka K)) = V.1 := by
  have : Normal K (ConstantFieldCompositum₃ ka K) := normal_constantExtension
  have : Algebra.IsIntegral K (ConstantFieldCompositum₃ ka K) := inferInstance
  refine ⟨⟨W.1.comap (algebraMap K (ConstantFieldCompositum₃ ka K)), fun c => ?_, fun h => W.2.2 (valuationSubring_eq_top_of_comap_eq_top₂ W.1 h)⟩, rfl⟩
  rw [ValuationSubring.mem_comap, ← baseToConstants_coe]
  exact W.2.1 _

theorem up_add (hK : IsFunField ka K) (D E : HDiv ka K) :
    ConormDivisor ka K constExtPlacesCard_holds hK (D + E) =
      ConormDivisor ka K constExtPlacesCard_holds hK D + ConormDivisor ka K constExtPlacesCard_holds hK E := by
  ext W
  obtain ⟨V, hV⟩ := lower W
  rw [Finsupp.add_apply, conormDivisor_eq _ hK _ V W hV, conormDivisor_eq _ hK _ V W hV,
    conormDivisor_eq _ hK _ V W hV, Finsupp.add_apply]

def upHom (hK : IsFunField ka K) : HDiv ka K →+ HDiv (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K) where
  toFun D := ConormDivisor ka K constExtPlacesCard_holds hK D
  map_zero' := by
    ext W
    obtain ⟨V, hV⟩ := lower W
    rw [conormDivisor_eq _ hK _ V W hV]; rfl
  map_add' := up_add hK

theorem val_eq (W : HPlace (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K)) (V : HPlace ka K)
    (hV : W.1.comap (algebraMap K (ConstantFieldCompositum₃ ka K)) = V.1) (x y : K) (m : ℤ)
    (h : V.1.valuation x = V.1.valuation y ^ m) :
    W.1.valuation (algebraMap K (ConstantFieldCompositum₃ ka K) x) = W.1.valuation (algebraMap K (ConstantFieldCompositum₃ ka K) y) ^ m := by
  have h1 := (valuation_comap_le_zpow_iff (algebraMap K (ConstantFieldCompositum₃ ka K)) W.1 x y m).1 (by rw [hV]; exact h.le)
  have h4 := (valuation_comap_le_iff₃ (algebraMap K (ConstantFieldCompositum₃ ka K)) W.1 (y ^ m) x).1 (by
    rw [hV, map_zpow₀, h])
  rw [map_zpow₀, map_zpow₀] at h4
  exact le_antisymm h1 h4

theorem unif_val (W : HPlace (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K)) {t t' : ConstantFieldCompositum₃ ka K} (ht : IsUnif W t)
    (ht' : IsUnif W t') : W.1.valuation t = W.1.valuation t' :=
  le_antisymm (ht'.2 _ ht.1) (ht.2 _ ht'.1)

theorem upHom_mem_prin (hK : IsFunField ka K) (hu : ∀ V : HPlace ka K, ∃ t : K, IsUnif V t)
    (D : HDiv ka K) (hD : D ∈ Prin ka K) : upHom hK D ∈ Prin (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K) := by
  obtain ⟨a, ha, hDa⟩ := hD
  refine ⟨algebraMap K (ConstantFieldCompositum₃ ka K) a, (map_ne_zero _).2 ha, fun W t' ht' => ?_⟩
  obtain ⟨V, hV⟩ := lower W
  obtain ⟨t, ht⟩ := hu V
  have htW := (constExtPlaceOverUnramified_holds ka K hK V).2 t ht W hV
  have e1 := val_eq W V hV a t (D V) (hDa V t ht)
  show _ = _ ^ (ConormDivisor ka K constExtPlacesCard_holds hK D W)
  rw [conormDivisor_eq _ hK _ V W hV, e1, unif_val W htW ht']

end DivisorConorm
end G
end PadicSections
