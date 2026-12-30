import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OuterActionFactoring.StabilizerResidue

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem CRdFacRed_main (hC3 : ConstantReductionRankOne) (hLim : TowerReductionExists) (hGK : GaussRingPreserved)
    (hBar : ResidueAutomorphismInduced) (hSetOf : RankOneOverPlace)
    (k L A F AA : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA]
    (l : ℕ) (hB : IsBaseChangeFunctionField k L A F) (hAA : IsAlgClosed AA) (hAlg : Algebra.IsAlgebraic F AA)
    (hl : l.Prime) (hlk : (l : k) ≠ 0) (S : Set (HPlace k L)) (hS : S.Finite)
    (io : twT k L A l S →+* twT A F AA l (ConstantAndGenericPlaces k L A F S))
    (hio : ∀ a : L, io (algebraMap L _ a) = algebraMap F _ (algebraMap L F a))
    (z : HPlace k L) (hz : z ∉ S) (O : ValuationSubring A) (hO : O.comap (algebraMap L A) = z.1)
    (si : A ≃ₐ[L] A) (hsi : ∀ b, si b ∈ O ↔ b ∈ O)
    (τ : RingAut (twT A F AA l (ConstantAndGenericPlaces k L A F S))) (hτ : IsTowerLift io si τ) :
    ∃ j : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S), (∀ y, j (io y) = io y) ∧
      ∀ g g', twIsConj τ g g' → g' = j * g * j⁻¹ := by
  have hB' := hB
  obtain ⟨hkc, hLf, hAc, hLA, hkF, hli, hgen⟩ := hB'
  haveI := hkc
  obtain ⟨hOset, hkO, hres⟩ := hSetOf k L A hkc hLf hAc hLA O z hO
  obtain ⟨e, he⟩ := CRdFacRed_resEquiv O hkO hres
  letI : Algebra (IsLocalRing.ResidueField O) L := ((algebraMap k L).comp e.symm.toRingHom).toAlgebra
  have hcompat : ∀ (c : k) (h : algebraMap k A c ∈ O),
      algebraMap (IsLocalRing.ResidueField O) L (IsLocalRing.residue O ⟨_, h⟩) =
        algebraMap k L c := by
    intro c h
    change (algebraMap k L) (e.symm (IsLocalRing.residue O ⟨_, h⟩)) = _
    rw [← he c h, e.symm_apply_apply]
  obtain ⟨G, hGL, -⟩ := hC3 k A O hOset hkO hres L hcompat hLf F hkF hli hgen
  obtain ⟨R⟩ := hLim k L A F AA l hB hAA hAlg hl hlk S z hS hz O hO hcompat G hGL io hio
  have hfixL := isTowerLift_fixes_base io hio si τ hτ
  have hkB : ∀ m, τ m ∈ R.B ↔ m ∈ R.B :=
    hGK k L A F AA l hB hAA hAlg hl hlk S z hS hz O G io hio hO R si.toRingEquiv τ hsi hτ.2
      (fun a => ⟨a, hfixL a⟩)
      (fun a => ⟨a, by rw [RingEquiv.symm_apply_eq, hfixL a]⟩)
  obtain ⟨abar, hrb, hcj⟩ := hBar k L A F AA l hB hAA hAlg hl hlk S z hS hz O G io R τ
    (keepsBaseField_of_isTowerLift hgen io hio si τ hτ).1 hkB
  have hsiT := stabiliser_trivial_on_tower l S O hres z hz hO si hsi
  exact CRdFacRed_fromBar io hio R τ (fun y => hτ.1 y y (hsiT y).symm) abar hrb hcj

end G
end PadicSections
