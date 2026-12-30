import Gln.AnabelianGeometry.Foundations.Curves.InertiaFixedRoots.PlaceBelow
import Gln.AnabelianGeometry.Foundations.Valuations.KummerInertia.FiniteLevel
import Gln.AnabelianGeometry.Foundations.Valuations.KummerInertia.KrullClosed
import Gln.AnabelianGeometry.Foundations.Valuations.KummerInertia.ValueComparison
import Gln.AnabelianGeometry.Foundations.Valuations.KummerInertia.TameCharacter
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.ValuationExtension

noncomputable section

namespace PadicSections
namespace G

open HE

variable {K : Type} [Field K]

theorem exists_tame_inertia_element_over_place (p : ℕ) (hp : p.Prime) [CharP (Cl K) p] (L : Subfield (Cl K))
    (hL : ClosureConstantField (K := K) p ≤ L) [Algebra.IsAlgebraic L (Cl K)]
    (hK : ∀ a : K, algebraMap K (Cl K) a ∈ L)
    (hF : letI := SubfieldInclusionAlgebra hL; B.IsFunField (ClosureConstantField (K := K) p) L)
    (V : letI := SubfieldInclusionAlgebra hL; B.HPlace (ClosureConstantField (K := K) p) L) {t : L}
    (ht : letI := SubfieldInclusionAlgebra hL; B.IsUnif V t) {l c : ℕ} (hl : l.Prime)
    (hl0 : ((l ^ c : ℕ) : ClosureConstantField (K := K) p) ≠ 0) {y : Cl K}
    (hy : y ^ (l ^ c) = algebraMap L (Cl K) t) :
    ∃ (O : ValuationSubring (Cl K)) (g : GK K) (ζ : ClosureConstantField (K := K) p),
      O.comap (algebraMap L (Cl K)) = V.1 ∧ O ≠ ⊤ ∧ g ∈ GeometricGroupOfSubfield L ∧ InertAt g O ∧
      IsPrimitiveRoot ζ (l ^ c) ∧ g y = (ζ : Cl K) * y ∧
      ∀ (r : Cl K) (u : L), r ^ (l ^ c) = algebraMap L (Cl K) u →
        O.valuation (algebraMap L (Cl K) u - 1) < 1 → g r = r := by
  letI := SubfieldInclusionAlgebra hL
  have : IsAlgClosed (ClosureConstantField (K := K) p) := isAlgClosed_closureConstantField hp
  obtain ⟨O, hP⟩ := ptAvgVal_ext (F := L) (E := Cl K) V.1
  have hOt : O ≠ ⊤ := by
    rintro rfl
    apply V.2.2
    rw [← hP]; ext x; simp
  have ht00 := isUnif_ne_zero₃ V ht
  have hpar : isParameterForValuationSubring O t :=
    ⟨(Valuation.ne_zero_iff _).2 ((map_ne_zero_iff _ (algebraMap L (Cl K)).injective).2 ht00),
      (valuation_algebraMap_lt_one_iff_of_comap_eq₃ hP t).2 ht.1,
      fun b hb => (valuation_algebraMap_le_iff_of_comap_eq hP b t).2 (ht.2 b ((valuation_algebraMap_lt_one_iff_of_comap_eq₃ hP b).1 hb))⟩
  have : NeZero ((l ^ c : ℕ) : ClosureConstantField (K := K) p) := ⟨hl0⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (ClosureConstantField (K := K) p) (l ^ c)
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (pow_ne_zero _ hl.ne_zero)
  have hunitO : ∀ x : ClosureConstantField (K := K) p, x ≠ 0 →
      O.valuation (algebraMap L (Cl K) (algebraMap (ClosureConstantField (K := K) p) L x)) = 1 :=
    fun x hx => (valuation_algebraMap_eq_one_iff_of_comap_eq hP _).2 (hPlace_valuation_constant_eq_one V hx)
  have hz1 : (algebraMap (ClosureConstantField (K := K) p) L ζ) ^ (l ^ c) = 1 := by
    rw [← map_pow, hζ.pow_eq_one, map_one]
  obtain ⟨σ, hσO, hσy⟩ := exists_algEquiv_stabilizing_mul_root hpar hl hy hz1 (hunitO ζ hζ0)
  let g : GK K :=
    { σ.toRingEquiv with
      commutes' := fun a => σ.commutes (⟨algebraMap K (Cl K) a, hK a⟩ : L) }
  have hgσ : ∀ x, g x = σ x := fun _ => rfl
  have hgeo : g ∈ GeometricGroupOfSubfield L := fun x hx => σ.commutes (⟨x, hx⟩ : L)
  have hin : InertAt g O := ⟨hσO, fun a ha => valuation_algEquiv_sub_self_lt_one hF O V hP σ hσO a ha⟩
  have hζA : IsPrimitiveRoot (algebraMap L (Cl K) (algebraMap (ClosureConstantField (K := K) p) L ζ)) (l ^ c) :=
    (hζ.map_of_injective (algebraMap (ClosureConstantField (K := K) p) L).injective).map_of_injective
      (algebraMap L (Cl K)).injective
  have hv1 : ∀ j, O.valuation (algebraMap L (Cl K) ((algebraMap (ClosureConstantField (K := K) p) L ζ) ^ j)) = 1 :=
    fun j => by rw [← map_pow]; exact hunitO _ (pow_ne_zero _ hζ0)
  have hk : ∀ j, O.valuation (algebraMap L (Cl K) ((algebraMap (ClosureConstantField (K := K) p) L ζ) ^ j) - 1) < 1 →
      (algebraMap (ClosureConstantField (K := K) p) L ζ) ^ j = 1 := by
    intro j hj
    by_contra hne
    have hne' : ζ ^ j - 1 ≠ 0 := by
      intro h; apply hne; rw [← map_pow, sub_eq_zero.1 h, map_one]
    have h1 := hunitO _ hne'
    rw [map_sub, map_sub, map_one, map_one, map_pow, map_pow] at h1
    rw [map_pow] at hj
    rw [h1] at hj
    exact lt_irrefl _ hj
  refine ⟨O, g, ζ, hP, hOt, hgeo, hin, hζ, ?_, ?_⟩
  · rw [hgσ, hσy]; rfl
  · intro r u hr hu
    exact algEquiv_fixes_root_of_principal_unit O σ hσO (pow_pos hl.pos c) hζA hv1 hk hr hu

end G
end PadicSections

end
