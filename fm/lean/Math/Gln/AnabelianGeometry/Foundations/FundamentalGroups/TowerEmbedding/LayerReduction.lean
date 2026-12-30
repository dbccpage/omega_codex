import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.TowerStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.TowerStatements

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V IntermediateField Module

theorem exists_layer_reduction (hDown : UnramifiedLTowerHasGoodReduction) (hUnr : TrivialInertiaIffUnramified) {A F AA L : Type}
    [Field A] [Field F] [Field AA] [Field L] [Algebra A F] [Algebra F AA] [Algebra A AA]
    [IsScalarTower A F AA] [Algebra L F] (O : ValuationSubring A)
    [Algebra (IsLocalRing.ResidueField O) L] (S0 : Set (HPlace A F)) (l : ℕ) (hO : IsClosedEquicharRankOneValuedField A O)
    (hl : l.Prime) (hlO : (l : IsLocalRing.ResidueField O) ≠ 0) (hlA : (l : A) ≠ 0)
    (hFf : IsFunField A F) (R : GoodReductionWithPlaces A O F L S0)
    (hGL : ∀ a : L, ∃ h : algebraMap L F a ∈ R.Gr.A, R.Gr.res ⟨_, h⟩ = a)
    (E : IntermediateField F AA) [FiniteDimensional F E] [IsGalois F E]
    (hE : ∃ a : ℕ, finrank F E = l ^ a) (hu : twUnramOff A F AA S0 E) :
    ∃ (Eb : Type) (_ : Field Eb) (_ : Algebra L Eb) (_ : Algebra (IsLocalRing.ResidueField O) Eb)
      (_ : IsScalarTower (IsLocalRing.ResidueField O) L Eb) (BE : ValuationSubring E)
      (resE : BE →+* Eb),
      BE.comap (algebraMap F E) = R.Gr.A ∧
      Function.Surjective resE ∧ (∀ b : BE, resE b = 0 ↔ BE.valuation (b : E) < 1) ∧
      (∀ B : ValuationSubring E, B.comap (algebraMap F E) = R.Gr.A → B = BE) ∧
      (∀ a : L, ∃ h : algebraMap F E (algebraMap L F a) ∈ BE, resE ⟨_, h⟩ = algebraMap L Eb a) ∧
      FiniteDimensional L Eb ∧ IsGalois L Eb ∧ finrank L Eb = finrank F E ∧
      IsUnramifiedOffPlaces R.redSet Eb ∧
      ∃ φ : (E ≃ₐ[F] E) ≃* (Eb ≃ₐ[L] Eb),
        ∀ (σ : E ≃ₐ[F] E) (b : BE), ∃ h : σ b ∈ BE, resE ⟨σ b, h⟩ = φ σ (resE b) := by
  have hAc : IsAlgClosed A := hO.1
  have hunr : IsUnramifiedOffPlaces S0 E :=
    (hUnr A F AA l hAc hFf hl hlA S0 E inferInstance inferInstance hE).1 hu
  obtain ⟨Eb, iF, iA, iR, iT, R', hcomap, -, -, huniq, hred, hfd, hgal, hrank, hunrb, φ, hφ⟩ :=
    hDown A O F L S0 l hO hl hlO R E hE hunr
  refine ⟨Eb, iF, iA, iR, iT, R'.Gr.A, R'.Gr.res, hcomap, R'.Gr.res_surj, R'.Gr.res_eq_zero, huniq,
    fun a => ?_, hfd, hgal, hrank, hunrb, φ, fun σ b => ?_⟩
  · obtain ⟨h0, h0e⟩ := hGL a
    have h1 : algebraMap F E (algebraMap L F a) ∈ R'.Gr.A := by
      have : algebraMap L F a ∈ R'.Gr.A.comap (algebraMap F E) := by rw [hcomap]; exact h0
      exact this
    refine ⟨h1, ?_⟩
    rw [← Defs_red_mem, hred _ h0, Defs_red_mem _ h0, h0e]
  · have hB : R'.Gr.A.comap σ.symm.toRingHom = R'.Gr.A := by
      apply huniq
      ext x
      simp only [ValuationSubring.mem_comap]
      show σ.symm (algebraMap F E x) ∈ R'.Gr.A ↔ x ∈ R.Gr.A
      rw [AlgEquiv.commutes, ← hcomap]
      rfl
    have hσb : σ b ∈ R'.Gr.A := by
      have : σ b ∈ R'.Gr.A.comap σ.symm.toRingHom := by
        rw [ValuationSubring.mem_comap]
        show σ.symm (σ b) ∈ R'.Gr.A
        rw [AlgEquiv.symm_apply_apply]; exact b.2
      rw [hB] at this; exact this
    refine ⟨hσb, ?_⟩
    rw [← Defs_red_mem, hφ σ b b.2, Defs_red_mem _ b.2]

end G
end PadicSections
