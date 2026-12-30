import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.SphericalLineInert
import Gln.ArtinConjecture.GaloisFields.PadicGroups.SymmetricSpace.GlobalPointsDense
import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertTestFunctions.CentralTwistIntegrality
set_option autoImplicit false
open NumberField MeasureTheory Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.InertCentralTwistIntegrality
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs

theorem pin {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) {N : ℕ} (v : (places k).V) (h : ¬ (places k).split v)
    (t : RamanujanSelberg.G k N) (ht : g.bar t = t) (hd : t.val.IsDiag) (Φ : Matrix (Fin N) (Fin N) (g.Qi v h).x.K → ℂ)
    (ω : (g.Qi v h).x.Kˣ →* ℂˣ) (hT : (g.Qi v h).Test ω Φ) (c : ℂ)
    (hL : ∀ s : RamanujanSelberg.G k N, g.InAdelicSymmetricSpace s → (cpt v.1 s ∈ RamanujanSelberg.KO v.1 N → Φ (cpt (g.Qi v h).w (g.act s t⁻¹)).val = c) ∧
      (Φ (cpt (g.Qi v h).w (g.act s t⁻¹)).val ≠ 0 → ∃ z : (RamanujanSelberg.Ad k)ˣ, cpt v.1 (RamanujanSelberg.blockScalarDiagonal N z * s) ∈ RamanujanSelberg.KO v.1 N))
    (y : Matrix (Fin N) (Fin N) (g.Qi v h).x.K) :
    Φ y = c * ArtinGalois.AutomorphicHeckeAnalysis.SphericalLineInertInputs.inertIntegralTranslateIndicator (g.Qi v h) (cpt (g.Qi v h).w t) y := by
  by_cases hy : (g.Qi v h).InLocalSymmetricSpace y
  swap
  · rw [hT.1 y hy]; unfold ArtinGalois.AutomorphicHeckeAnalysis.SphericalLineInertInputs.inertIntegralTranslateIndicator; rw [if_neg (fun H => hy H.1)]; ring
  obtain ⟨s₀, hs₀, hys, -, -⟩ := ArtinGalois.AutomorphicHeckeAnalysis.SphericalLineInertInputs.inSDense_holds k g N v h y hy
  have hw : (g.Qi v h).w = v.1 := (g.hi v h).1
  have hbm : ∀ a b : RamanujanSelberg.G k N, g.bar (a * b) = g.bar a * g.bar b := fun a b =>
    map_mul (Matrix.GeneralLinearGroup.map g.c.toRingHom) a b
  have hbi : g.bar t⁻¹ = t⁻¹ := by
    rw [show g.bar t⁻¹ = (g.bar t)⁻¹ from map_inv (Matrix.GeneralLinearGroup.map g.c.toRingHom) t, ht]
  have hsS : g.InAdelicSymmetricSpace (t⁻¹ * s₀ * t) := by
    unfold GlobalChoices.InAdelicSymmetricSpace at hs₀ ⊢
    rw [hbm, hbm, hbi, ht]
    calc t⁻¹ * s₀ * t * (t⁻¹ * g.bar s₀ * t) = t⁻¹ * (s₀ * g.bar s₀) * t := by group
      _ = 1 := by rw [hs₀]; group
  have hact : g.act (t⁻¹ * s₀ * t) t⁻¹ = s₀ := by
    unfold GlobalChoices.act; rw [hbi]; group
  obtain ⟨hA, hB⟩ := hL _ hsS
  rw [hact, hys] at hA hB
  rw [← hw] at hA hB
  have hM : cpt (g.Qi v h).w (t⁻¹ * s₀ * t) = (cpt (g.Qi v h).w t)⁻¹ * cpt (g.Qi v h).w s₀ * cpt (g.Qi v h).w t := by
    simp only [map_mul, map_inv]
  rw [hM] at hA
  have hd' : (cpt (g.Qi v h).w t).val.IsDiag := hd.map rfl
  have hy' : (g.Qi v h).InLocalSymmetricSpace (cpt (g.Qi v h).w s₀).val := by rw [hys]; exact hy
  have hl := loc (g.Qi v h) (cpt (g.Qi v h).w t) (cpt (g.Qi v h).w s₀) hd' hy'
  rw [hys] at hl
  unfold ArtinGalois.AutomorphicHeckeAnalysis.SphericalLineInertInputs.inertIntegralTranslateIndicator
  by_cases hint : ∀ a b, ‖((cpt (g.Qi v h).w t)⁻¹ * cpt (g.Qi v h).w s₀ * cpt (g.Qi v h).w t).val a b‖ ≤ 1
  · rw [if_pos ⟨hy, fun a b => (hl a b).1.le.trans (hint a b)⟩, mul_one]
    exact hA ((mem_integralGL_iff_norm_entries_le_one _ _).2 ⟨hint, fun a b => (hl a b).2.le.trans (hint a b)⟩)
  · rw [if_neg (fun H => hint fun a b => (hl a b).1.symm.le.trans (H.2 a b)), mul_zero]
    by_contra hne
    obtain ⟨z, hz⟩ := hB hne
    rw [map_mul, hM] at hz
    obtain ⟨h1, h2⟩ := (mem_integralGL_iff_norm_entries_le_one _ _).1 hz
    exact hint (int_of_twist _ _ ((z : RamanujanSelberg.Ad k).2 (g.Qi v h).w) (by
      ext a b
      simp only [cpt, Matrix.GeneralLinearGroup.map_apply, RamanujanSelberg.blockScalarDiagonal, Matrix.diagonal_apply]
      split_ifs with h₁ h₂ <;> first | rfl | exact absurd a.isLt h₂) (fun a b => (hl a b).2) h1 h2)

theorem main {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
    {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k} {κ : ℕ} {O : ℝ}
    (S : Sys T Tw n gc g κ O) (hY : ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S) (v : (places k).V)
    (hv : v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S \ (W0 T Tw n gc).S) (h : ¬ (places k).split v) :
    ∃ c : ℂ, ∀ i (y : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qi v h).x.K),
      (ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0).Φi v h y = c * ArtinGalois.AutomorphicHeckeAnalysis.SphericalLineInertInputs.inertIntegralTranslateIndicator (g.Qi v h) (cpt (g.Qi v h).w (ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S)) y := by
  obtain ⟨-, hex⟩ := hY
  have hx : ArtinGalois.AutomorphicHeckeAnalysis.L12.EOk S (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S) := by
    have e1 : ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S = hex.choose.1 := by unfold ArtinGalois.AutomorphicHeckeAnalysis.L12.E0; rw [dif_pos hex]
    have e2 : ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S = hex.choose.2 := by unfold ArtinGalois.AutomorphicHeckeAnalysis.L12.T0; rw [dif_pos hex]
    rw [e1, e2]; exact hex.choose_spec
  obtain ⟨-, hbar, -, hdiag, -, -, hstd⟩ := hx
  have hvS : v ∉ (W0 T Tw n gc).S := (Finset.mem_sdiff.1 hv).2
  have hoff : IsSupportedOffS T Tw n gc 0 := fun p hp => by simp at hp
  have key : ∀ i, ∃ ci : ℂ, ci * (g.Qi v h).InertWhittakerOfTestFunction (ArtinGalois.AutomorphicHeckeAnalysis.SphericalLineInertInputs.inertIntegralTranslateIndicator (g.Qi v h) (cpt (g.Qi v h).w (ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S))) 1 = 1 ∧
      ∀ y, (ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0).Φi v h y = ci * ArtinGalois.AutomorphicHeckeAnalysis.SphericalLineInertInputs.inertIntegralTranslateIndicator (g.Qi v h) (cpt (g.Qi v h).w (ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S)) y := by
    intro i
    have hex2 : ∃ D, ArtinGalois.AutomorphicHeckeAnalysis.L10.IsStandardSystemDatum S (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) (ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S) i 0 D :=
      let ⟨D, hD, _⟩ := hstd i 0 hoff; ⟨D, hD⟩
    have hDs : ArtinGalois.AutomorphicHeckeAnalysis.L10.IsStandardSystemDatum S (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) (ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S) i 0 (ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0) := by
      unfold ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW; rw [dif_pos hex2]; exact hex2.choose_spec
    obtain ⟨f, -, hf1, hP, -, hL⟩ := hDs
    have hfv : f v = 1 := hf1 v (by simp)
    obtain ⟨ω, E, hT, -, p, -, -, hEf⟩ := hP.2.2.2 v h
    obtain ⟨c, -, -, hc⟩ := hL v hvS (by simp)
    have hpin : ∀ y, (ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0).Φi v h y =
        c * ArtinGalois.AutomorphicHeckeAnalysis.SphericalLineInertInputs.inertIntegralTranslateIndicator (g.Qi v h) (cpt (g.Qi v h).w (ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S)) y :=
      pin g v h (ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S) hbar hdiag _ ω hT c (fun s hs => by
        have H := hc s hs
        simp only [dif_neg h] at H
        exact ⟨H.1, fun hne => let ⟨z, _, hz, _⟩ := H.2 hne; ⟨z, hz⟩⟩)
    refine ⟨c, ?_, hpin⟩
    have hW : (g.Qi v h).InertWhittakerOfTestFunction ((ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0).Φi v h) 1 = 1 := by
      rw [E.mean 1]
      have := E.prob
      have : ∀ o, E.f o * E.W o 1 = 1 := fun o => by rw [(hEf o).1, hfv, E.one o, Pi.one_apply, one_mul]
      simp only [this, integral_const]
      simp
    rw [show (ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0).Φi v h = fun y => c * ArtinGalois.AutomorphicHeckeAnalysis.SphericalLineInertInputs.inertIntegralTranslateIndicator (g.Qi v h)
      (cpt (g.Qi v h).w (ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S)) y from funext hpin] at hW
    rw [← hW]
    unfold QL.InertWhittakerOfTestFunction
    rw [← integral_const_mul]
    congr 1; funext b; ring
  refine ⟨((g.Qi v h).InertWhittakerOfTestFunction (ArtinGalois.AutomorphicHeckeAnalysis.SphericalLineInertInputs.inertIntegralTranslateIndicator (g.Qi v h) (cpt (g.Qi v h).w (ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S))) 1)⁻¹, fun i y => ?_⟩
  obtain ⟨ci, hci, hp⟩ := key i
  rw [hp y, eq_inv_of_mul_eq_one_left hci]
end ArtinGaloisProofs.InertCentralTwistIntegrality
