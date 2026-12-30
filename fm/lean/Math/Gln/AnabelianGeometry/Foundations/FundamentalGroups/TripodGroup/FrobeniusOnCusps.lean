import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TripodGroup.FrobeniusOnCuspsStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TripodGroup.InertiaGenerate
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TripodGroup.RootsOfUnityReduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TripodGroup.CanonicalGeneratorConjugation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFrobeniusCriterion.TripodExample
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CanonicalInertiaGenerators.Conjugacy
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CanonicalInertiaGenerators.Uniqueness
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerFrobenius.ConjugationStable
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CoverOfLine.Conjugation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GroupOfPairs.KernelIsomorphism

noncomputable section

namespace PadicSections
namespace G

open B HR GenusZeroSpecialisation

namespace CuspGeneratorConjugation

variable {K : Type} [Field K] {l : ℕ}

theorem conj_deckToTowerPairKer_eq_towerConjugation (e : Fin0.TripodPairGroup K l) (hb : ∀ x : RatFunc (HE.Cl K), ∃ y : RatFunc (HE.Cl K),
      (e.1.2 : MarkedLineTower l (GenusZeroFrobeniusCriterion.a3 K) ≃+* MarkedLineTower l (GenusZeroFrobeniusCriterion.a3 K)).symm (algebraMap _ (MarkedLineTower l (GenusZeroFrobeniusCriterion.a3 K)) x) =
        algebraMap _ (MarkedLineTower l (GenusZeroFrobeniusCriterion.a3 K)) y)
    (s : MarkedLineGaloisGroup l (GenusZeroFrobeniusCriterion.a3 K)) :
    e * ((deckToTowerPairKer l (GenusZeroFrobeniusCriterion.a3 K) s : (Fin0.Tpi K l).ker) : Fin0.TripodPairGroup K l) * e⁻¹ =
      ((deckToTowerPairKer l (GenusZeroFrobeniusCriterion.a3 K) (towerConjugation e.1.2 hb s) : (Fin0.Tpi K l).ker) : Fin0.TripodPairGroup K l) := by
  apply Subtype.ext
  apply Prod.ext
  · show e.1.1 * 1 * e.1.1⁻¹ = 1
    group
  · exact RingEquiv.ext fun x => rfl

set_option synthInstance.maxHeartbeats 200000 in
theorem jconj (d s : MarkedLineGaloisGroup l (GenusZeroFrobeniusCriterion.a3 K)) (p : ℕ) :
    ((deckToTowerPairKer l (GenusZeroFrobeniusCriterion.a3 K) (d * s ^ p * d⁻¹) : (Fin0.Tpi K l).ker) : Fin0.TripodPairGroup K l) =
      ((deckToTowerPairKer l (GenusZeroFrobeniusCriterion.a3 K) d : (Fin0.Tpi K l).ker) : Fin0.TripodPairGroup K l) *
        ((deckToTowerPairKer l (GenusZeroFrobeniusCriterion.a3 K) s : (Fin0.Tpi K l).ker) : Fin0.TripodPairGroup K l) ^ p *
        ((deckToTowerPairKer l (GenusZeroFrobeniusCriterion.a3 K) d : (Fin0.Tpi K l).ker) : Fin0.TripodPairGroup K l)⁻¹ := by
  let φ : MarkedLineGaloisGroup l (GenusZeroFrobeniusCriterion.a3 K) →* Fin0.TripodPairGroup K l := (Fin0.Tpi K l).ker.subtype.comp (deckToTowerPairKer l (GenusZeroFrobeniusCriterion.a3 K))
  have h : ∀ x, ((deckToTowerPairKer l (GenusZeroFrobeniusCriterion.a3 K) x : (Fin0.Tpi K l).ker) : Fin0.TripodPairGroup K l) = φ x := fun _ => rfl
  rw [h, h, h, map_mul, map_mul, map_inv, map_pow]

end CuspGeneratorConjugation

set_option maxHeartbeats 1000000 in
open CuspGeneratorConjugation in
theorem fin0Sq_holds : CuspGeneratorsGenerate := by
  intro l hl _ K _ _
  have : Fact l.Prime := ⟨hl⟩
  have hl0 : (l : HE.Cl K) ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
  have hpn := ThreePointNormalisation.ptNorm_a3 K
  have hfx := ThreePointNormalisation.fixed_a3 K
  obtain ⟨ze, hze⟩ := existsCompatiblePrimitiveRoots_holds l hl K
  obtain ⟨c, hc, -⟩ := exists_canonical_cusp_elements K l 3 le_rfl (GenusZeroFrobeniusCriterion.a3 K) ze hl hpn hfx hze
  obtain ⟨W0, hW0, -⟩ := hc 0
  obtain ⟨W1, hW1, -⟩ := hc 1
  obtain ⟨s0, hs0, hcan0⟩ := CanonicalCuspElements.gen hl hl0 ze hze W0
  obtain ⟨s1, hs1, hcan1⟩ := CanonicalCuspElements.gen hl hl0 ze hze W1
  let sv : Fin 2 → MarkedLineGaloisGroup l (GenusZeroFrobeniusCriterion.a3 K) := ![s0, s1]
  let Wv : Fin 2 → towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l
    (ptS (GenusZeroFrobeniusCriterion.a3 K)) := ![W0, W1]
  have hWv : ∀ i : Fin 2, GenusZeroSpecialisation.Over l (GenusZeroFrobeniusCriterion.a3 K) (GenusZeroFrobeniusCriterion.a3 K (Fin.castSucc i)) (Wv i) := by
    intro i
    fin_cases i
    · exact hW0
    · exact hW1
  have hcanv : ∀ (i : Fin 2) b, FrattiniFrame.IsCanonicalGeneratorAtLevel l b (ze b) (Wv i) (sv i) := by
    intro i
    fin_cases i
    · exact hcan0
    · exact hcan1
  refine ⟨fun i => deckToTowerPairKer l (GenusZeroFrobeniusCriterion.a3 K) (sv i), ?_, ?_⟩
  · have hg : (Subgroup.closure ({s0, s1} : Set (MarkedLineGaloisGroup l (GenusZeroFrobeniusCriterion.a3 K)))).topologicalClosure = ⊤ :=
      Fin0SqGen.fin0SqGen01 l (HE.Cl K) hl0 W0 W1 hW0 hW1 s0 (hcan0 0).1 hs0.symm s1 (hcan1 0).1
        hs1.symm
    let Je := deckEquivTowerPairKer l (GenusZeroFrobeniusCriterion.a3 K)
    have hr : Set.range (fun i => deckToTowerPairKer l (GenusZeroFrobeniusCriterion.a3 K) (sv i)) =
        (Je.toMulEquiv.toMonoidHom) '' ({s0, s1} : Set (MarkedLineGaloisGroup l (GenusZeroFrobeniusCriterion.a3 K))) := by
      ext y
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i
        · exact ⟨s0, Or.inl rfl, rfl⟩
        · exact ⟨s1, Or.inr rfl, rfl⟩
      · rintro ⟨s, hs, rfl⟩
        rcases hs with rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    unfold NrLE.Gen
    rw [hr, ← MonoidHom.map_closure]
    apply SetLike.coe_injective
    rw [Subgroup.topologicalClosure_coe, Subgroup.coe_top, Subgroup.coe_map]
    have hh : (Je.toMulEquiv.toMonoidHom : MarkedLineGaloisGroup l (GenusZeroFrobeniusCriterion.a3 K) → (Fin0.Tpi K l).ker) =
        (Je.toHomeomorph : MarkedLineGaloisGroup l (GenusZeroFrobeniusCriterion.a3 K) → (Fin0.Tpi K l).ker) := rfl
    rw [hh, ← Je.toHomeomorph.image_closure, ← Subgroup.topologicalClosure_coe, hg, Subgroup.coe_top,
      Set.image_univ_of_surjective Je.toHomeomorph.surjective]
  · intro p hp hpl u hu hl0u e hF i
    have h1 : FixesLineCoordinate l (GenusZeroFrobeniusCriterion.a3 K) e.1.2 := e.2.1
    have hcst : ∀ y : HE.Cl K, e.1.2 (cM l (GenusZeroFrobeniusCriterion.a3 K) y) = cM l (GenusZeroFrobeniusCriterion.a3 K) (e.1.1 y) := e.2.2
    have hF' : HE.Fr p e.1.1 u 1 := hF
    have hcsym : ∀ y : HE.Cl K, e.1.2.symm (cM l (GenusZeroFrobeniusCriterion.a3 K) y) = cM l (GenusZeroFrobeniusCriterion.a3 K) (e.1.1.symm y) := by
      intro y
      rw [RingEquiv.symm_apply_eq, hcst, AlgEquiv.apply_symm_apply]
    have h1s : FixesLineCoordinate l (GenusZeroFrobeniusCriterion.a3 K) e.1.2.symm := (RingEquiv.symm_apply_eq _).2 h1.symm
    have hf := PuncturedLineFrobeniusOrbits.CoverDatumTransport.keepsL e.1.2 h1 (fun y => ⟨e.1.1 y, hcst y⟩)
    have hb := PuncturedLineFrobeniusOrbits.CoverDatumTransport.keepsL e.1.2.symm h1s (fun y => ⟨e.1.1.symm y, hcsym y⟩)
    have hcs : ∀ y : HE.Cl K, ∃ y' : HE.Cl K,
        e.1.2.symm (algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l (GenusZeroFrobeniusCriterion.a3 K))
          (algebraMap (HE.Cl K) (RatFunc (HE.Cl K)) y)) =
        algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l (GenusZeroFrobeniusCriterion.a3 K)) (algebraMap (HE.Cl K) (RatFunc (HE.Cl K)) y') :=
      fun y => ⟨e.1.1.symm y, hcsym y⟩
    have hroot : ∀ b, e.1.1 (ze b) = ze b ^ p := fun b =>
      RootsOfUnityReduction.fr_root l p hl u hl0u e.1.1 hF' b (ze b) (hze b).1.pow_eq_one
    have hroots : twRoots (HE.Cl K) l (fun b => ze b ^ p) := by
      intro b
      refine ⟨(hze b).1.pow_of_coprime p ?_, ?_⟩
      · exact Nat.Coprime.pow_right b ((Nat.coprime_primes hp hl).2 hpl)
      · show (ze (b + 1) ^ p) ^ l = ze b ^ p
        rw [← pow_mul, mul_comm p l, pow_mul, (hze b).2]
    have hpt : ∃ c0 : HE.Cl K, GenusZeroFrobeniusCriterion.a3 K (Fin.castSucc i) = some c0 ∧ e.1.1 c0 = c0 := by
      fin_cases i
      · exact ⟨0, rfl, map_zero _⟩
      · exact ⟨1, rfl, map_one _⟩
    obtain ⟨c0, hc0, hgc0⟩ := hpt
    have hW' := hWv i
    rw [hc0] at hW'
    obtain ⟨V, -, hV⟩ := id hW'
    have hcan' : ∀ b, FrattiniFrame.IsCanonicalGeneratorAtLevel l b (ze b ^ p) (PlaceImageUnderTowerAut.push e.1.2 hcs (Wv i))
        (towerConjugation e.1.2 hb (sv i)) := fun b =>
      Fin0SqCan.conj_can e.1.2 hf hb hcs (Wv i) V hV (sv i) _ (towerConjugation_isConj _ _ _) b (ze b)
        (ze b ^ p) (by
          show e.1.2 (cM l (GenusZeroFrobeniusCriterion.a3 K) (ze b)) = cM l (GenusZeroFrobeniusCriterion.a3 K) (ze b ^ p)
          rw [hcst, hroot]) (hcanv i b)
    have hov := Fin0SqCan.push_over e.1.2 h1 hf hcs c0 (by rw [hcst, hgc0]) (Wv i) hW'
    have hov' : GenusZeroSpecialisation.Over l (GenusZeroFrobeniusCriterion.a3 K) (GenusZeroFrobeniusCriterion.a3 K (Fin.castSucc i)) (PlaceImageUnderTowerAut.push e.1.2 hcs (Wv i)) := by
      rw [hc0]; exact hov
    have hk : IsAlgClosed (HE.Cl K) := inferInstance
    have hCj := placesOverPointConjugate_holds (HE.Cl K) l 3 (GenusZeroFrobeniusCriterion.a3 K) (some c0) hk hl hl0 hpn
      (Wv i) (PlaceImageUnderTowerAut.push e.1.2 hcs (Wv i)) hW' hov
    obtain ⟨d, -, hd⟩ := hCj
    have hun : towerConjugation e.1.2 hb (sv i) = d * sv i ^ p * d⁻¹ :=
      canonicalGeneratorUniqueOfRoots_holds (HE.Cl K) l 3 (GenusZeroFrobeniusCriterion.a3 K) hk hl hl0 hpn (fun b => ze b ^ p) hroots
        (Fin.castSucc i) _ hov' _ _ hcan'
        (fun b => hd b _ _ (CanonicalGeneratorPowers.pow_can b (ze b) (Wv i) (sv i) (hcanv i b) p))
    refine ⟨((deckToTowerPairKer l (GenusZeroFrobeniusCriterion.a3 K) d : (Fin0.Tpi K l).ker) : Fin0.TripodPairGroup K l),
      (deckToTowerPairKer l (GenusZeroFrobeniusCriterion.a3 K) d).2, ?_⟩
    dsimp only
    rw [conj_deckToTowerPairKer_eq_towerConjugation e hb (sv i), hun, jconj]

end G
end PadicSections
