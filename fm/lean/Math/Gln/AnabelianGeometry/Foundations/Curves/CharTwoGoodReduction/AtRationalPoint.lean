import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CharTwoGoodReduction.FibreStatement
import Gln.AnabelianGeometry.Foundations.Curves.PicardReduction.TorsionIsomorphism
import Gln.AnabelianGeometry.Foundations.Curves.PicardReduction.ChangeOfConstantsAutomorphisms

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem kloostermanGoodReduction_of_goodModel (hGood : KloostermanGoodModel) (hFib : KloostermanFibreExists)
    (hVal : RatFuncClosureValuationRings) : KloostermanGoodReduction := by
  intro l _ hl2 F _ _ _ hF c d hd Y _ _ z y σ κ io hG t₀ ha
  have ha' : algebraMap F (AlgebraicClosure F) (c + d * t₀) ≠ 0 :=
    (map_ne_zero (algebraMap F (AlgebraicClosure F))).2 ha
  obtain ⟨Y₀, _, _, z₀, y₀, κ₀, exists_place_above₆, hfrob⟩ := hFib F hF _ ha'
  obtain ⟨s, hs⟩ := hfrob (c + d * t₀) rfl
  refine ⟨Y₀, inferInstance, inferInstance, z₀, y₀, κ₀, isKloostermanFibre_of_geometricFibre exists_place_above₆, (hVal F).2.1 t₀, ?_⟩
  intro w hw hwt n hn
  obtain ⟨hset, e, he⟩ := (hVal F).1 w hw
  have hq : 2 ≤ Fintype.card F := by rw [hF]; norm_num
  have ht₀w : algebraMap F (RatFuncClosure F) t₀ ∈ w :=
    mem_valuationSubring_of_pow_eq_self₃ w hq (by rw [← map_pow, FiniteField.pow_card])
  have hzw : HE.ratFuncVariableInClosure (F := F) ∈ w := by
    have h1 : HE.ratFuncVariableInClosure (F := F) - algebraMap F (RatFuncClosure F) t₀ ∈ w :=
      (w.valuation_le_one_iff _).1 (le_of_lt hwt)
    simpa using w.add_mem _ _ h1 ht₀w
  have hint : ¬ 1 < w.valuation (HE.ratFuncVariableInClosure (F := F)) :=
    not_lt.2 ((w.valuation_le_one_iff _).2 hzw)
  have ht0 : ∀ ht : HE.ratFuncVariableInClosure (F := F) ∈ w,
      e (IsLocalRing.residue w ⟨_, ht⟩) = algebraMap F (AlgebraicClosure F) t₀ := fun ht => by
    rw [residue_eq_of_valuation_sub_lt_one₂ w ht ht₀w hwt, he]
  have hfib' : IsKloostermanGeometricFibre (algebraMap F (AlgebraicClosure F) c +
      algebraMap F (AlgebraicClosure F) d * algebraMap F (AlgebraicClosure F) t₀) z₀ y₀ κ₀ := by
    rw [← map_mul, ← map_add]; exact exists_place_above₆
  have hne : algebraMap F (AlgebraicClosure F) c +
      algebraMap F (AlgebraicClosure F) d * algebraMap F (AlgebraicClosure F) t₀ ≠ 0 := by
    rw [← map_mul, ← map_add]; exact ha'
  letI : Algebra (IsLocalRing.ResidueField w) Y₀ :=
    ((algebraMap (AlgebraicClosure F) Y₀).comp e.toRingHom).toAlgebra
  obtain ⟨G, nd, -, -, -, -, hκ, hσ⟩ :=
    hGood F hF c d hd Y z y σ κ io hG w hw hint e he _ ht0 hne Y₀ z₀ y₀ κ₀ hfib'
  have hS : Set.range (algebraMap (IsLocalRing.ResidueField w) Y₀) =
      Set.range (algebraMap (AlgebraicClosure F) Y₀) := by
    ext a
    constructor
    · rintro ⟨b, rfl⟩; exact ⟨e b, rfl⟩
    · rintro ⟨b, rfl⟩
      refine ⟨e.symm b, ?_⟩
      change algebraMap _ Y₀ (e (e.symm b)) = _
      rw [RingEquiv.apply_symm_apply]
  have hall0 : AllDegOne (AlgebraicClosure F) Y₀ := (CBaseT_base _ Y₀ exists_place_above₆.1).2.2.2.2.2.1
  have hl0 : ((l : ℕ) : IsLocalRing.ResidueField w) ≠ 0 := by
    intro h0
    have h1 : ((l : ℕ) : AlgebraicClosure F) = 0 := by
      rw [← map_natCast e, h0, map_zero]
    rw [CharP.cast_eq_zero_iff (AlgebraicClosure F) 2] at h1
    exact hl2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (Fact.out)).1 h1).symm
  obtain ⟨φ, hφ⟩ := picTorsion_equiv_of_good_reduction hS hset G nd hall0 l Fact.out hl0 n
  refine ⟨φ, fun h' x => ?_, fun g hg => ?_⟩
  · exact hφ (ConstAutOfAlgEquiv (κ h')) (ConstAutOfRangeEq hS (ConstAutOfAlgEquiv (κ₀ h'))) (ConstAutOfAlgEquiv (κ₀ h'))
      (fun a ha => hκ h' a ha) rfl x
  · have hcard := (hVal F).2.2 w hw t₀ hwt
    have hcommF : AutReducesTo G (GenericCurveGaloisAut σ (isKloostermanGenericCurve_sig hG) g) (ConstAutOfRangeEq hS s) := by
      intro a ha
      refine hσ g hg.1 s.σ hs.2.1 hs.2.2 (fun c' hc hgc => ?_) a ha
      rw [hs.1]
      congr 1
      have h3 := hg.2 c' hc
      rw [hcard] at h3
      rw [residue_eq_of_valuation_sub_lt_one₂ w hgc (pow_mem hc _) h3, ← map_pow e]
      congr 1
    exact ⟨s, hs, fun x => hφ _ _ s hcommF rfl x⟩

end G
end PadicSections
