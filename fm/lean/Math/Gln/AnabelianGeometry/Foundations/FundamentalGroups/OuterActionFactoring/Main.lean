import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OuterActionFactoring.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OuterActionFactoring.Limit
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OuterActionFactoring.StabilizerInner
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OuterActionFactoring.InnerSubgroup

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem exists_isTowerLift (hExt : TowerAutomorphismExtension)
    (k L A F AA : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA]
    (l : ℕ) (hB : IsBaseChangeFunctionField k L A F) (hAA : IsAlgClosed AA) (hAlg : Algebra.IsAlgebraic F AA)
    (hl : l.Prime) (hlk : (l : k) ≠ 0) (S : Set (HPlace k L)) (hS : S.Finite)
    (io : twT k L A l S →+* twT A F AA l (ConstantAndGenericPlaces k L A F S))
    (hio : ∀ a : L, io (algebraMap L _ a) = algebraMap F _ (algebraMap L F a))
    (si : A ≃ₐ[L] A) : ∃ τ : RingAut (ExtendedTower k L A F AA l S), IsTowerLift io si τ := by
  have : IsGalois L (twT k L A l S) := isGalois_proLTower k L A l S
  let h : twT k L A l S ≃+* twT k L A l S := (si.restrictNormal (twT k L A l S)).toRingEquiv
  have hh : ∀ y : twT k L A l S, ((h y : twT k L A l S) : A) = si (y : A) :=
    fun y => AlgEquiv.restrictNormal_commutes si _ y
  have hsk : ∀ c : k, si (algebraMap k A c) = algebraMap k A c := fun c => by
    rw [IsScalarTower.algebraMap_apply k L A, si.commutes]
  have hsk' : ∀ c : k, si.symm (algebraMap k A c) = algebraMap k A c := fun c => by
    rw [IsScalarTower.algebraMap_apply k L A, si.symm.commutes]
  obtain ⟨⟨τ, hτ1, hτ2⟩, -⟩ := hExt k L A F AA l hB hAA hAlg hl hlk S hS io hio
    si.toRingEquiv h
    (fun a => ⟨a, si.commutes a, by
      apply Subtype.ext; rw [hh]; simp⟩)
    (fun a => ⟨a, si.symm.commutes a, by
      apply Subtype.ext
      change ((h.symm (algebraMap L _ a) : twT k L A l S) : A) = _
      have e : h.symm (algebraMap L _ a) = algebraMap L _ a := by
        rw [RingEquiv.symm_apply_eq]; apply Subtype.ext; rw [hh]; simp
      rw [e]⟩)
    (fun c => ⟨c, hsk c⟩) (fun c => ⟨c, hsk' c⟩)
    (fun V hV V' hV' => by
      have : V' = V := by
        apply Subtype.ext; ext a
        exact (hV' a a (si.commutes a)).symm
      exact this ▸ hV)
  refine ⟨τ, fun y y' hy => ?_, hτ2⟩
  rw [hτ1]; congr 1; apply Subtype.ext; rw [hh, hy]

theorem innerAction_of_trivial_on_tower (hFG : GaloisGroupProLFinitelyGenerated) (hFrattiniAvoidField : LiftConjugationFrattiniQuotient) (hGal : TowerGaloisProperty)
    (hBasis : FinitelyGeneratedProfiniteOpenBasis) (hAut : ∀ l : ℕ, AutPrimePowerOrderOnFiniteQuotients l) (hExt : TowerAutomorphismExtension)
    (hCont : LiftActionContinuous) (hBar : ResidueAutomorphismInduced) (hLim : TowerReductionExists) (hGK : GaussRingPreserved)
    (hSetOf : RankOneOverPlace) (hC3 : ConstantReductionRankOne) : TrivialLiftActsInner := by
  intro k L A F AA _ _ _ _ _ _ _ _ _ _ _ _ l hB hAA hAlg hl hlk hCI S hS io hio si hsi τ hτio hτA
  have hgen := hB.2.2.2.2.2.2
  have hτ : IsTowerLift io si τ := by
    refine ⟨fun y y' hy => ?_, hτA⟩
    have : y' = y := Subtype.ext (hy.trans (hsi y))
    rw [this, hτio]
  have := compactSpace_towerGaloisGroup k L A F AA l S
  have := totallyDisconnectedSpace_twDe k L A F AA l S
  obtain ⟨hproL, d, x, hx⟩ := hFG k L A F AA l hB hAA hAlg hl hlk hCI S hS
  have hex := exists_isTowerLift hExt k L A F AA l hB hAA hAlg hl hlk S hS.1 io hio
  obtain ⟨j, hj, hjc⟩ := exists_conj_of_forall_openNormal (EmbeddingFixingSubgroup io) (embeddingFixingSubgroup_closed io) (twIsConj τ)
    (fun U hUn hUo => by
      obtain ⟨U', hU'n, hU'o, hU'U, hU's⟩ := hBasis _ d x hx U hUn hUo
      have := hU'n
      let N := ConjModuloSubgroup hgen io hio U' hU's
      have hNn : N.Normal := conjModuloSubgroup_normal hgen io hio U' hU's hex
      have hNo : IsOpen (N : Set (A ≃ₐ[L] A)) := conjModuloSubgroup_open hgen io hio U' hU's
        (hCont k L A F AA l hB hAA hAlg hl hlk S hS.1 io hio U' hU'n hU'o)
      have hNp := conjModuloSubgroup_pow hgen io hio U' hU's hl (hAut l) hproL hU'o hex
        (fun si τ h χ g g' hc => hFrattiniAvoidField k L A F AA l hB hAA hAlg hl hlk hCI S hS io hio si τ h χ g g' hc)
      have hst : ∀ z : HPlace k L, z ∉ S → ∀ O : ValuationSubring A,
          O.comap (algebraMap L A) = z.1 → ∀ si0 : A ≃ₐ[L] A, (∀ b : A, si0 b ∈ O ↔ b ∈ O) →
          si0 ∈ N := by
        intro z hz O hO si0 hsi0
        obtain ⟨τ0, hτ0⟩ := hex si0
        obtain ⟨j0, hj0, hc0⟩ := CRdFacRed_main hC3 hLim hGK hBar hSetOf k L A F AA l hB hAA hAlg
          hl hlk S hS.1 io hio z hz O hO si0 hsi0 τ0 hτ0
        exact ⟨τ0, hτ0, j0, hj0, fun g g' hgg => by rw [hc0 g g' hgg]; simp [U'.one_mem]⟩
      have hsiN : si ∈ N := hGal k L A hB.1 hB.2.1 hB.2.2.1 hB.2.2.2.1 l hl hlk S hS.1 N hNn hNo
        hNp hst si hsi
      obtain ⟨j, hj, hjU⟩ := actsByConjModulo_all hgen io hio U' hsiN τ hτ
      exact ⟨j, hj, fun g g' hgg => hU'U (hjU g g' hgg)⟩)
  exact ⟨j, hj, hjc⟩

end G
end PadicSections
