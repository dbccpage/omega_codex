import Gln.ArtinConjecture.GaloisFields.Families.GermData.DiamondOperators
import Gln.ArtinConjecture.GaloisFields.Families.GermData.ChangeOfVariables
import Gln.ArtinConjecture.GaloisFields.LocalFields.CoefficientRings.Main
import Gln.ArtinConjecture.GaloisFields.Families.Bases.CoefficientRingNorms
import Gln.ArtinConjecture.SolubleLayers.Main.BoundaryPoints.AxisOrigin
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical NumberField
open ArtinGalois.Fam ArtinSoluble
noncomputable section
namespace ArtinGaloisProofs.GermDataExistence

theorem exists_reindex {r : ℕ} {σ : Type} [Finite σ] {K L : Type} [Field K] [Field L] (φ : K →+* L) (idx : σ ≃ Fin r) :
    ∃ ψ : MvPowerSeries (Fin r) K →+* MvPowerSeries σ L,
      (∀ a, ψ (MvPowerSeries.C a) = MvPowerSeries.C (φ a)) ∧
      (∀ q, ψ (MvPowerSeries.X (idx q)) = MvPowerSeries.X q) ∧
      ∀ f, MvPowerSeries.constantCoeff (ψ f) = φ (MvPowerSeries.constantCoeff f) := by
  let a : Fin r → MvPowerSeries σ L := fun i => MvPowerSeries.X (idx.symm i)
  have ha : MvPowerSeries.HasSubst a := MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by simp [a]
  let ψ : MvPowerSeries (Fin r) K →+* MvPowerSeries σ L :=
    (MvPowerSeries.substAlgHom ha).toRingHom.comp (MvPowerSeries.map φ)
  have hC : ∀ b, ψ (MvPowerSeries.C b) = MvPowerSeries.C (φ b) := fun b => by
    show MvPowerSeries.substAlgHom ha (MvPowerSeries.map φ (MvPowerSeries.C b)) = _
    rw [MvPowerSeries.map_C]
    exact (MvPowerSeries.substAlgHom ha).commutes (φ b)
  have hX : ∀ i, ψ (MvPowerSeries.X i) = a i := fun i => by
    show MvPowerSeries.substAlgHom ha (MvPowerSeries.map φ (MvPowerSeries.X i)) = _
    rw [MvPowerSeries.map_X, MvPowerSeries.substAlgHom_apply, MvPowerSeries.subst_X ha]
  refine ⟨ψ, hC, fun q => by simp [hX, a], fun f => ?_⟩
  have hk : ArtinGaloisProofs.F9_germ.PowerSeriesVariableIdeal r K ≤ RingHom.ker (MvPowerSeries.constantCoeff.comp ψ) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    simp [hX, a]
  have := hk ((ArtinGaloisProofs.F9_germ.mem_powerSeriesVariableIdeal (f := f - MvPowerSeries.C (MvPowerSeries.constantCoeff f))).2 (by simp))
  simpa [hC, sub_eq_zero] using this

theorem germData (U : ArtinGalois.JG.At) : Nonempty (ArtinGalois.JG.GermData U) := by
  have : PComplete U.B.p U.c.O := ArtinGaloisProofs.F9_germ.coefficientRing_padicComplete ArtinGalois.Fam.coefficientRingProperties_holds U.c
  have hF := U.hF
  obtain ⟨-, ⟨x, hx, -⟩, hg, -⟩ := hF.f9_2b U.B U.Gr.D U.c U.Gr.𝔊 U.Gr.φ0 U.Gr.fam (ArtinSoluble.Main.CrystallineBoundaryPoints.isOrigin hF U.Gr)
  obtain ⟨g, hgx, -⟩ := hg x hx
  obtain ⟨idx, hbij, hidx⟩ := exists_idx U
  let e := Equiv.ofBijective idx hbij
  choose z hz hdia using fun q => exists_diamond_operator_eq U q (idx q) (hidx q)
  obtain ⟨θ, hθC, hθ0, hθu⟩ := exists_sub (D := U.Gr.D) (c := U.c) fun i => (hz (e.symm i)).unit
  obtain ⟨ψ, hψC, hψX, hψ0⟩ := exists_reindex ((IntermediateField.inclusion U.hcS : U.c.Ep →ₐ[_] U.S.E) : U.c.Ep →+* U.S.E) e
  refine ⟨{ g := g, toGerm := ⟨x, hx, hgx⟩, j := ψ.comp θ, hLocal := ⟨fun f hf => ?_⟩, scal := fun a => ?_, diamondCondition := fun q v hv => ?_ }⟩
  · rw [MvPowerSeries.isUnit_iff_constantCoeff, RingHom.comp_apply, hψ0, hθ0, isUnit_map_iff] at hf
    exact MvPowerSeries.isUnit_iff_constantCoeff.2 hf
  · rw [RingHom.comp_apply, hθC, hψC]
    rfl
  · rw [eq_qv_of_ideal_eq U q v hv, hdia, ← RingHom.comp_apply g, ArtinGaloisProofs.F9_germ.toGerm_sig hgx, RingHom.comp_apply]
    have h := hθu (idx q)
    have he : e.symm (idx q) = q := e.symm_apply_apply q
    simp only [IsUnit.unit_spec, he] at h
    rw [h, map_add, map_one]
    exact congrArg _ (hψX q)

end ArtinGaloisProofs.GermDataExistence

theorem ArtinGalois.JG.impAt_F1_holds : ArtinGalois.JG.ImpAt_F1 := by
  unfold ArtinGalois.JG.ImpAt_F1
  exact ArtinGaloisProofs.GermDataExistence.germData
