import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Specialisation.FreeAndGenerated
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.ReducedTowerLemmas
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerator.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.RootsInTower
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLSurjection.GeneratorRank
import Gln.AnabelianGeometry.Foundations.Curves.SmallPoints.Existence
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.RootsOfUnity
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.MaximalProPExtension.PlacesAbove
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerCocycles.SeparatingCharacters
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FreeProL.Density

noncomputable section

namespace PadicSections
namespace G

open GenusZeroSpecialisation HR B

theorem natCast_prime_ne_zero_of_good {K : Type} [Field K] {p l n : ℕ} {u : ValuationSubring (HE.Cl K)}
    {a : Fin n → Option (HE.Cl K)} (hl : l.Prime) (hu : Good p l u a) : (l : HE.Cl K) ≠ 0 := by
  intro h
  apply TowerPlaceInertiaTransport.rk_l hl hu
  have h' : (l : u) = 0 := by
    apply Subtype.ext
    simpa using h
  rw [← map_natCast (IsLocalRing.residue u) l, h', map_zero]

theorem towerGroupProlGenerated_holds : TowerGroupProlGenerated := by
  intro K _ p l n a u hl hn ha hu
  have : Fact l.Prime := ⟨hl⟩
  have hl0 := natCast_prime_ne_zero_of_good hl hu
  have hb : twBase (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l :=
    towerBase_ratFunc l hl hl0
  obtain ⟨-, hCpt, hTD, hPro⟩ := galois_towerGroup_isProL (HE.Cl K) (RatFunc (HE.Cl K))
    (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a) hb
  have := hCpt
  have := hTD
  refine ⟨hPro, ?_⟩
  have hW : ∀ i : Fin n, ∃ W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K))
      (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a),
      twOverSet (HE.Cl K) (RatFunc (HE.Cl K)) {V | OverPt (a i) V} _ W.1 := by
    intro i
    obtain ⟨V, hV⟩ := exists_place_over_point (HE.Cl K) (a i)
    obtain ⟨W, hW⟩ := PadicSections.K.PlaceExtensionExistence.ext_exists (F := RatFunc (HE.Cl K)) (K := MarkedLineTower l a) V.1
    refine ⟨⟨W, ?_, fun c => (hW _).2 (V.2.1 c)⟩, V, hV, ?_⟩
    · rintro rfl
      apply V.2.2
      exact eq_top_iff.2 fun x _ => (hW x).1 trivial
    · ext x
      exact hW x
  choose W hW using hW
  obtain ⟨z, hz⟩ := exists_compatible_roots_of_unity₂ (k := HE.Cl K) l hl hl0
  have hs : ∀ i, ∃ σ : MarkedLineGaloisGroup l a, twStab (W i) = (Subgroup.zpowers σ).topologicalClosure := by
    intro i
    have h := canonical_inertia_generators (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l
      (ptS a) hb z hz (W i)
    obtain ⟨si, hsi, -⟩ := h.1
    exact ⟨si, h.2 si hsi⟩
  choose x hx using hs
  let e : Fin (n - 1) ≃ {i : Fin n // i.1 ≠ 2} := (Fintype.equivFinOfCardEq (card_fin_ne_two hn)).symm
  let y' : {i : Fin n // i.1 ≠ 2} → MarkedLineGaloisGroup l a := fun i => x i.1
  have hy' : ∀ i, ∃ W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l
      (ptS a), twOverSet (HE.Cl K) (RatFunc (HE.Cl K)) {V | OverPt (a i.1) V} _ W.1 ∧
      ∃ g : MarkedLineGaloisGroup l a, g * y' i * g⁻¹ ∈ twStab W ∧
      (Subgroup.zpowers (g * y' i * g⁻¹)).topologicalClosure = twStab W := by
    intro i
    refine ⟨W i.1, hW i.1, 1, ?_, ?_⟩
    · simp only [one_mul, inv_one, mul_one, y']
      rw [hx i.1]
      exact Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)
    · simp only [one_mul, inv_one, mul_one, y']
      exact (hx i.1).symm
  refine ⟨fun j => x (e j).1, ?_⟩
  refine cgA1Dense_holds l (MarkedLineGaloisGroup l a) (n - 1) hl hPro _ ?_
  intro χ₁ χ₂ h
  refine PuncturedLineFrobeniusOrbits.character_ext_of_marked_elements kummerCharactersOfPuncturedLine_holds l hl0 n hn a ha y' hy' χ₁ χ₂ ?_
  intro i
  have := h (e.symm i)
  simpa [y'] using this

end G
end PadicSections
