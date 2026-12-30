import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.NormalizedMassChain
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitTestFunctions.UnitShell
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralProjection.LocalComponentMap
set_option autoImplicit false
open NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitRieszShellFunction
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs

section sys
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
  {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k} {κ : ℕ} {O : ℝ}

theorem chosen_torus_element_addChar_ne_one (S : Sys T Tw n gc g κ O) (hW : ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S) (i : ArtinGalois.PW.Fam Tw) :
    g.bar (ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S) = ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S ∧ (ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S).val.IsDiag ∧
    ArtinGalois.AutomorphicHeckeAnalysis.L10.IsStandardSystemDatum S (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) (ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S) i 0 (ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0) ∧
    ∀ v : (places k).V, v ∉ (W0 T Tw n gc).S → ∀ w ∈ ({v.1, conjOf v.1} : Finset (RamanujanSelberg.Pl k)), ∀ a b : Fin (2 * n + 1),
      b.val = a.val + 1 →
      (∀ y : w.adicCompletion k, ‖y‖ ≤ 1 →
        (g.Z (2 * n + 1)).ψl w ((cpt w (ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S)).val a a * ((cpt w (ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S)).val b b)⁻¹ * y) = 1) ∧
      ∃ y : w.adicCompletion k, ‖y‖ ≤ RamanujanSelberg.q w ∧
        (g.Z (2 * n + 1)).ψl w ((cpt w (ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S)).val a a * ((cpt w (ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S)).val b b)⁻¹ * y) ≠ 1 := by
  obtain ⟨-, x, hx⟩ := hW
  have hE : ∃ x, ArtinGalois.AutomorphicHeckeAnalysis.L12.EOk S x := ⟨x, hx⟩
  have h1 : ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S = hE.choose.1 := by unfold ArtinGalois.AutomorphicHeckeAnalysis.L12.E0; rw [dif_pos hE]
  have h2 : ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S = hE.choose.2 := by unfold ArtinGalois.AutomorphicHeckeAnalysis.L12.T0; rw [dif_pos hE]
  have hsp := hE.choose_spec
  rw [ArtinGalois.AutomorphicHeckeAnalysis.L12.EOk, ← h1, ← h2] at hsp
  obtain ⟨-, hbar, -, hdiag, -, -, hex⟩ := hsp
  have hoff : ArtinGalois.SliceCentralCharacter.IsSupportedOffS T Tw n gc 0 := by intro p hp; simp at hp
  obtain ⟨D, hD, hpsi⟩ := hex i 0 hoff
  have hD' : ∃ D, ArtinGalois.AutomorphicHeckeAnalysis.L10.IsStandardSystemDatum S (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) (ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S) i 0 D := ⟨D, hD⟩
  refine ⟨hbar, hdiag, ?_, hpsi⟩
  unfold ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW; rw [dif_pos hD']; exact hD'.choose_spec

theorem phi_shell (hC : ConjStd) (S : Sys T Tw n gc g κ O) (hW : ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S) (i : ArtinGalois.PW.Fam Tw)
    (v : (places k).V) (hvS : v ∉ (W0 T Tw n gc).S) (h : (places k).split v) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ s : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qs v h).x.K,
      ((g.Qs v h).x.q : ℝ) ^ (-((2 * n + 1 : ℕ) : ℝ)) < ‖s.det‖ → ‖s.det‖ ≤ 1 →
      (ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0).Φs v h s =
        c * ArtinGalois.AutomorphicHeckeAnalysis.SplitWeightDensity.splitCentreMaximalCompactIndicator (g.Qs v h) (cpt (g.Qs v h).w (ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S)) s := by
  obtain ⟨hbar, -, hDs, -⟩ := chosen_torus_element_addChar_ne_one S hW i
  obtain ⟨f, -, -, -, -, hstd⟩ := hDs
  obtain ⟨c, hc0, -, hs⟩ := hstd v hvS (by simp)
  refine ⟨c, hc0, fun s h1 h2 => ?_⟩
  have hN : 1 ≤ 2 * n + 1 := by omega
  obtain ⟨Y, hYv, hU⟩ := unitTestFunction_eq_ite_conj_mem_glIntegers g v h hN (cpt (g.Qs v h).w (ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S)) s h1 h2
  rw [hU]
  have hw : (g.Qs v h).w = v.1 := (g.hs v h).1
  have hne : conjOf (g.Qs v h).w ≠ (g.Qs v h).w := fun e => ArtinGaloisProofs.SplitLocalGlobalComparison.ne_conj g v h e.symm
  obtain ⟨sS, hIn, hcs⟩ := ArtinGaloisProofs.LocalTestBoundedness.split_pt hC g (g.Qs v h).w hne Y
  have H := hs sS hIn
  simp only [dif_pos h] at H
  have hcpt : ((cpt (g.Qs v h).w (g.act sS (ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S)⁻¹)).val) = s := by
    have hb : g.bar (ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S)⁻¹ = (ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S)⁻¹ := by
      unfold GlobalChoices.bar at hbar ⊢; rw [map_inv, hbar]
    rw [GlobalChoices.act, hb, inv_inv, map_mul, map_mul, hcs, map_inv, Units.val_mul, Units.val_mul, hYv]
    simp only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  rw [hcpt] at H
  by_cases hY : Y ∈ RamanujanSelberg.KO (g.Qs v h).x.v (2 * n + 1)
  · rw [if_pos hY, mul_one]
    apply H.1
    rw [← hw, hcs]
    exact hY
  · rw [if_neg hY, mul_zero]
    by_contra hne0
    obtain ⟨z, -, hz1, -⟩ := H.2 hne0
    rw [← hw, map_mul, hcs, ArtinGaloisProofs.HeckeSpectralProjection.localComponent_scalar₃] at hz1
    have hYd : ‖Y.val.det‖ = ‖s.det‖ := by rw [hYv, det_conj]
    generalize (Units.map (ArtinGaloisProofs.HeckeSpectralProjection.evu (g.Qs v h).w : RamanujanSelberg.Ad k →* (g.Qs v h).w.adicCompletion k)) z = zw at hz1
    refine hY (ArtinGaloisProofs.WhittakerVectorSizeBound.mem_maximalCompact_of_norm_det_bounds ⟨zw⁻¹, _, ArtinGaloisProofs.a5_e1b.mem_maximalCompact_iff_mem_integralGL.2 hz1, ?_⟩ hN (g.Qs v h).D.unif
      (hYd ▸ h1) (hYd ▸ h2))
    have hdd : (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) zw⁻¹ * RamanujanSelberg.blockScalarDiagonal (2 * n + 1) zw : GL (Fin (2 * n + 1)) ((g.Qs v h).w.adicCompletion k)) = 1 := by
      apply Units.ext
      rw [Units.val_mul, scalar_val_eq_smul_one, scalar_val_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, smul_smul, Units.val_inv_eq_inv_val,
        inv_mul_cancel₀ (Units.ne_zero zw), one_smul, Units.val_one]
    rw [← mul_assoc, hdd, one_mul]

theorem t_norm (S : Sys T Tw n gc g κ O) (hW : ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S) (i : ArtinGalois.PW.Fam Tw)
    (v : (places k).V) (hvS : v ∉ (W0 T Tw n gc).S) (h : (places k).split v) :
    (cpt (g.Qs v h).w (ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S)).val.IsDiag ∧
    ∀ a b : Fin (2 * n + 1), b.val = a.val + 1 →
      (∀ y : (g.Qs v h).x.K, ‖y‖ ≤ 1 → (g.Qs v h).D.ψ ((cpt (g.Qs v h).w (ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S)).val a a *
        ((cpt (g.Qs v h).w (ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S)).val b b)⁻¹ * y) = 1) ∧
      ∃ y : (g.Qs v h).x.K, ‖y‖ ≤ (g.Qs v h).x.q ∧ (g.Qs v h).D.ψ ((cpt (g.Qs v h).w (ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S)).val a a *
        ((cpt (g.Qs v h).w (ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S)).val b b)⁻¹ * y) ≠ 1 := by
  obtain ⟨-, hdiag, -, hpsi⟩ := chosen_torus_element_addChar_ne_one S hW i
  have hw : (g.Qs v h).w = v.1 := (g.hs v h).1
  have hmem : (g.Qs v h).w ∈ ({v.1, conjOf v.1} : Finset (RamanujanSelberg.Pl k)) := by rw [hw]; simp
  have hψ : ∀ y, (g.Z (2 * n + 1)).ψl (g.Qs v h).w y = (g.Qs v h).D.ψ y := fun y => by
    rw [(g.hs v h).2.2.2 y, ← g.hψ.1 (2 * n + 1)]; rfl
  refine ⟨hdiag.map rfl, fun a b hab => ?_⟩
  obtain ⟨p1, y, hy, hy2⟩ := hpsi v hvS _ hmem a b hab
  exact ⟨fun y hy => (hψ _).symm.trans (p1 y hy), y, hy, (hψ _) ▸ hy2⟩

end sys
end ArtinGaloisProofs.SplitRieszShellFunction
