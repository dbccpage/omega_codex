import Gln.ArtinConjecture.GaloisFields.Statements.ConditionalForms.Part22
import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.IntegrabilityFiniteVolume
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.PeterssonProduct.Statement
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.PeterssonProduct.FiniteVolumeStatement
import Gln.ArtinConjecture.GaloisFields.TraceFormula.KernelUnfolding.Assembly
import Gln.ArtinConjecture.GaloisFields.MeasureTheory.WeilIntegration.Main
import Gln.ArtinConjecture.GaloisFields.Adeles.Conjugation.FixedPointIsomorphism
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaComponents.DecompositionUniqueness
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralKernel.HeckeWordsLinear
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate Pointwise
noncomputable section
namespace ArtinGaloisProofs.ThetaPeterssonUnfolding
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis.Sp ArtinGalois.AutomorphicHeckeAnalysis.Cd ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding

theorem adelicScalar_comm_petersson {k : Fld} [NumberField k] {N : ℕ} (z : (RamanujanSelberg.Ad k)ˣ) (y : RamanujanSelberg.G k N) :
    RamanujanSelberg.blockScalarDiagonal N z * y = y * RamanujanSelberg.blockScalarDiagonal N z := by
  ext a b
  simp [RamanujanSelberg.blockScalarDiagonal, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]

theorem bar_bar (hCS : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) {N : ℕ}
    (x : RamanujanSelberg.G k N) : g.bar (g.bar x) = x := by
  have h := (hCS k g.c g.hc).1
  ext a b
  simp [GlobalChoices.bar, h]

theorem act_mem_symmetricSpace_of_standardConj₂ (hCS : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) {N : ℕ}
    (s x : RamanujanSelberg.G k N) (hs : g.InAdelicSymmetricSpace s) : g.InAdelicSymmetricSpace (g.act s x) := by
  have h1 : g.bar (g.bar x) = x := bar_bar hCS g x
  have h2 : ∀ a b : RamanujanSelberg.G k N, g.bar (a * b) = g.bar a * g.bar b := fun a b => map_mul _ a b
  have h3 : ∀ a : RamanujanSelberg.G k N, g.bar a⁻¹ = (g.bar a)⁻¹ := fun a => map_inv _ a
  unfold GlobalChoices.InAdelicSymmetricSpace at *
  unfold GlobalChoices.act
  rw [h2, h2, h3, h1]
  calc x⁻¹ * s * g.bar x * ((g.bar x)⁻¹ * g.bar s * x) = x⁻¹ * (s * g.bar s) * x := by group
    _ = 1 := by rw [hs]; group

theorem act_act {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) {N : ℕ} (s y z : RamanujanSelberg.G k N) :
    g.act (g.act s y) z = g.act s (y * z) := by
  unfold GlobalChoices.act GlobalChoices.bar
  rw [map_mul, mul_inv_rev]
  group

theorem theta_cen (hCS : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) {N : ℕ}
    (Φ : RamanujanSelberg.G k N → ℂ) (ω : (RamanujanSelberg.Ad k)ˣ → ℂ) (hω : ∀ s z, g.InAdelicSymmetricSpace s → Φ (g.act s (RamanujanSelberg.blockScalarDiagonal N z)) = ω z * Φ s)
    (z : (RamanujanSelberg.Ad k)ˣ) (x : RamanujanSelberg.G k N) : g.θ Φ (RamanujanSelberg.blockScalarDiagonal N z * x) = ω z * g.θ Φ x := by
  unfold GlobalChoices.θ
  rw [← tsum_mul_left]
  refine tsum_congr fun s => ?_
  rw [adelicScalar_comm_petersson z x, ← act_act, hω _ _ (act_mem_symmetricSpace_of_standardConj₂ hCS g _ x s.out.2)]

theorem sat_smul {k : Fld} [NumberField k] {N : ℕ} (w : RamanujanSelberg.Pl k) (φ : RamanujanSelberg.G k N → ℂ) (m : Multiset ℂ) (c : ℂ)
    (h : RamanujanSelberg.Sat w φ m) : RamanujanSelberg.Sat w (fun x => c * φ x) m := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun u hu x => by simp only [h2 u hu x], fun ϖ hϖ i hi x => ?_⟩
  have e := h3 ϖ hϖ i hi x
  rw [ArtinGaloisProofs.SpectralMeasureMeasurability.hecke_eq] at e ⊢
  rw [← Finset.mul_sum, e]
  ring

theorem sat_trans {k : Fld} [NumberField k] {N : ℕ} (w : RamanujanSelberg.Pl k) (φ : RamanujanSelberg.G k N → ℂ) (m : Multiset ℂ)
    (y : RamanujanSelberg.G k N) (h : RamanujanSelberg.Sat w φ m) : RamanujanSelberg.Sat w (fun x => φ (y * x)) m := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun u hu x => by simp only [← mul_assoc, h2 u hu], fun ϖ hϖ i hi x => ?_⟩
  have e := h3 ϖ hϖ i hi (y * x)
  simp only [RamanujanSelberg.hecke, mul_assoc] at e ⊢
  exact e

theorem cen_share {k : Fld} [NumberField k] {N J : ℕ} (Sg : Finset (RamanujanSelberg.Pl k)) (F : RamanujanSelberg.G k N → ℂ)
    (φ : Fin J → RamanujanSelberg.G k N → ℂ) (a : Fin J → RamanujanSelberg.Pl k → Multiset ℂ) (hE : EigDec Sg F J φ a)
    (z : (RamanujanSelberg.Ad k)ˣ) (c : ℂ) (hc : ∀ x, F (RamanujanSelberg.blockScalarDiagonal N z * x) = c * F x) (j : Fin J) (x : RamanujanSelberg.G k N) :
    φ j (RamanujanSelberg.blockScalarDiagonal N z * x) = c * φ j x := by
  have h := ArtinGaloisProofs.SpectralFamilyMembership.eig_uniq Sg (fun j x => c * φ j x) (fun j x => φ j (RamanujanSelberg.blockScalarDiagonal N z * x)) a
    (fun j w hw => sat_smul w _ _ c (hE.2.2.1 j w hw)) (fun j w hw => sat_trans w _ _ _ (hE.2.2.1 j w hw))
    hE.2.2.2 (fun y => by rw [← hE.1, hc, hE.1, Finset.mul_sum]) j
  exact congrFun h x

theorem isCuspForm_mul_right {k : Fld} [NumberField k] {N : ℕ} {φ : RamanujanSelberg.G k N → ℂ} (hφ : RamanujanSelberg.IsCuspForm φ) (t : RamanujanSelberg.G k N) :
    RamanujanSelberg.IsCuspForm fun x => φ (x * t) where
  cont := hφ.cont.comp (continuous_id.mul continuous_const)
  inv γ x := by simp only [mul_assoc]; exact hφ.inv γ (x * t)
  cen z := by
    obtain ⟨c, hc⟩ := hφ.cen z
    exact ⟨c, fun x => by simp only [mul_assoc]; exact hc (x * t)⟩
  bdd := by
    obtain ⟨C, hC⟩ := hφ.bdd
    exact ⟨C, fun x => hC _⟩
  cusp i hi hi' μ _ D hD x := by simpa only [mul_assoc] using hφ.cusp i hi hi' μ D hD (x * t)
  ne h := hφ.ne (funext fun x => by simpa using congrFun h (x * t⁻¹))

theorem petersson_sum_left₂ (hV : ArtinGalois.AutomorphicHeckeAnalysis.PiB.FinVolB) {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) {N J : ℕ}
    (f : Fin J → RamanujanSelberg.G k N → ℂ) (ψ : RamanujanSelberg.G k N → ℂ) (hf : ∀ j, Continuous (f j)) (hfb : ∀ j, ∃ C, ∀ x, ‖f j x‖ ≤ C)
    (hψ : Continuous ψ) (hψb : ∃ C, ∀ x, ‖ψ x‖ ≤ C) :
    peterssonProduct g (fun x => ∑ j, f j x) ψ = ∑ j, peterssonProduct g (f j) ψ := by
  haveI : BorelSpace (RamanujanSelberg.G k N) := ⟨rfl⟩
  have hfin : (g.Z N).μ ((g.Z N).D ∩ determinantSlab₂) ≠ ⊤ := (hV k g N).ne
  obtain ⟨C2, hC2⟩ := hψb
  have hint : ∀ j, IntegrableOn (fun x => f j x * conj (ψ x)) ((g.Z N).D ∩ determinantSlab₂) (g.Z N).μ := by
    intro j
    obtain ⟨C1, hC1⟩ := hfb j
    refine Measure.integrableOn_of_bounded (M := C1 * C2) hfin ?_ (Filter.Eventually.of_forall fun x => ?_)
    · exact ((hf j).mul (Complex.continuous_conj.comp hψ)).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul (hC1 x) (hC2 x) (norm_nonneg _) ((norm_nonneg _).trans (hC1 x))
  unfold peterssonProduct
  rw [← integral_finsetSum _ fun j _ => hint j]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [Finset.sum_mul]

theorem assembly (hP : ArtinGalois.AutomorphicHeckeAnalysis.PtR2.PeterssonNormNeZero) (hO : ArtinGalois.AutomorphicHeckeAnalysis.PtR2.PeterssonOrthogonalOfSatakeNe) (hR : ArtinGalois.AutomorphicHeckeAnalysis.PtR2.PeterssonRightInvariant)
    (hPS : ArtinGalois.AutomorphicHeckeAnalysis.PtR.PeriodSlabVanishing) (hU : ArtinGalois.AutomorphicHeckeAnalysis.PtR.UnfoldedIntegralVanishing) :
    ArtinGalois.ConditionalImplications.PeriodClaimOfPeterssonPositivity := by
  intro hPI hV hPB hSC hCS hCI hUn hThU hBd hCc hIn hTr hSa hFC k _ _ k' L K _ _ hS T gc hB g n O hn
  obtain ⟨κ₁, h1⟩ := hSC k k' L K hS T gc hB g n O hn
  obtain ⟨κ₂, h2⟩ := hThU hIn hTr hSa hFC k k' L K hS T gc hB g n O hn
  obtain ⟨κ₃, h3⟩ := hPI hIn hTr hSa hFC k k' L K hS T gc hB g n O hn
  have hFix := ArtinGalois.AutomorphicHeckeAnalysis.Wl.xFix_holds hCS
  obtain ⟨μF, DF, e1, e2, e3, e4, e5⟩ := ArtinGaloisProofs.MeanTestUnfolding.exists_biinvariant_measure_fundamentalDomain hFix g (2 * n + 1)
  obtain ⟨R, hRGQ, hdec, e, he⟩ := ArtinGaloisProofs.MeanTestUnfolding.exists_orbit_representative k g (2 * n + 1)
  have hcc : ∀ a, g.c (g.c a) = a := (hCS k g.c g.hc).1
  have hGQc : (RationalGeneralLinear k (2 * n + 1) : Set (RamanujanSelberg.G k (2 * n + 1))).Countable :=
    Set.countable_coe_iff.mp (ArtinGaloisProofs.MeanTestUnfolding.countable_GQ (k := k) (N := 2 * n + 1))
  have hRc : Countable R := (Set.Countable.mono hRGQ hGQc).to_subtype
  have := (g.Z (2 * n + 1)).h
  let d : UnfoldingMeasureData g (2 * n + 1) := ⟨μF, DF, ⋃ ρ : R, ρ.1 • (g.Z (2 * n + 1)).D⟩
  have hd : d.IsAdmissibleMeasureData := ⟨e1, e2, e3, e4, e5, ArtinGaloisProofs.MeanTestUnfolding.fd_union (g.Z (2 * n + 1)).μ (RationalGeneralLinear k (2 * n + 1)) _
      (sup_le inf_le_left (ArtinGaloisProofs.MeanTestUnfolding.rationalCentre_le_rationalPoints (k := k))) R hRGQ hdec _ (g.Z (2 * n + 1)).fd⟩
  have hN0 : 0 < 2 * n + 1 := by omega
  refine ⟨max κ₁ (max κ₂ κ₃), fun κ hκ Tw hN S t ht i J φ a hE j => ?_⟩
  have hκ1 : κ ≥ κ₁ := le_trans (le_max_left _ _) hκ
  have hκ2 : κ ≥ κ₂ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hκ
  have hκ3 : κ ≥ κ₃ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hκ
  have hoff : IsSupportedOffS T Tw n gc 0 := fun p hp => by simp at hp
  by_contra hno
  have hno' : ∀ y, ¬ Per g.c (2 * n + 1) fun x => φ j (x * y) := fun y hy => hno ⟨y, hy⟩
  obtain ⟨⟨ω, -, hω⟩, hZ⟩ := h1 κ hκ1 Tw hN S i
  have descentField1 : ∀ j' z x, φ j' (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * x) = ω z * φ j' x := by
    intro j' z x
    refine cen_share Tw.S _ φ a hE z (ω z) (fun y => ?_) j' x
    show g.θ (S.Φ i 0) (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * y * t⁻¹) = ω z * g.θ (S.Φ i 0) (y * t⁻¹)
    rw [mul_assoc, theta_cen hCS g _ ω (fun s z hs => hω 0 s z hoff hs)]
  have same : ∀ j' j'', ArtinGalois.AutomorphicHeckeAnalysis.PtR2.SameCen (φ j') (φ j'') := fun j' j'' z => ⟨ω z, fun x => ⟨descentField1 j' z x, descentField1 j'' z x⟩⟩
  have hθ : g.θ (S.Φ i 0) = fun x => ∑ j', φ j' (x * t) := by
    funext x
    have := hE.1 (x * t)
    simpa only [mul_inv_cancel_right] using this
  have hψ : ∀ j', RamanujanSelberg.IsCuspForm fun x => φ j' (x * t) := fun j' => isCuspForm_mul_right (hE.2.1 j') t
  have hpet : peterssonProduct g (g.θ (S.Φ i 0)) (fun x => φ j (x * t)) ≠ 0 := by
    rw [hθ, petersson_sum_left₂ hV g (fun j' x => φ j' (x * t)) _ (fun j' => (hψ j').cont) (fun j' => (hψ j').bdd)
      (hψ j).cont (hψ j).bdd, Finset.sum_eq_single j]
    · rw [hR hV hUn k g _ (φ j) (φ j) hN0 (hE.2.1 j) (hE.2.1 j) (same j j) t]
      exact hP hV k g _ (φ j) hN0 (hE.2.1 j)
    · intro j' _ hj'
      rw [hR hV hUn k g _ (φ j') (φ j) hN0 (hE.2.1 j') (hE.2.1 j) (same j' j) t]
      obtain ⟨w, hw, hne⟩ := hE.2.2.2 j' j hj'
      exact hO hV k g _ Tw.S (φ j') (φ j) (a j') (a j) hN0 (hE.2.1 j') (hE.2.1 j) (fun w hw => hE.2.2.1 j' w hw)
        (fun w hw => hE.2.2.1 j w hw) ⟨w, hw, hne⟩ (same j' j)
    · intro h; exact absurd (Finset.mem_univ j) h
  have hZ' : ∀ s (z : kˣ), z.val * IsCMField.complexConj k z.val = 1 → g.InAdelicSymmetricSpace s →
      S.Φ i 0 (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z) * s) = S.Φ i 0 s :=
    fun s z hz hs => hZ 0 s z hoff hs hz
  have hcont := (h2 κ hκ2 Tw hN S i 0 hoff).1
  have hinv : ∀ γ ∈ RationalGeneralLinear k (2 * n + 1), ∀ x, φ j (γ * x * t) = φ j (x * t) := by
    rintro γ ⟨γ', rfl⟩ x
    exact (hψ j).inv γ' x
  have hglue := ArtinGaloisProofs.MeanTestUnfolding.kernel_unfolding_gluing g hcc R hRGQ hdec e he
    (ArtinGaloisProofs.MeanTestUnfolding.absDet_rational_mul k (2 * n + 1)) (S.Φ i 0) (fun x => φ j (x * t)) hZ' hcont (hψ j).cont hinv
    (hψ j).bdd (h3 κ hκ3 Tw hN S i)
  have hper : ∀ y (a b : ℝ), 0 < a → ∫ h in d.DF ∩ {h | a ≤ ab h ∧ ab h ≤ b}, φ j (h * y * t) ∂d.μF = 0 := by
    intro y a b ha
    simpa only [mul_assoc] using hPS k g _ d (φ j) hN0 hd (hE.2.1 j) hno' (y * t) a b ha
  have hz := hU ArtinGalois.AutomorphicHeckeAnalysis.Wl.xWeil_holds hCS hUn k g _ d (S.Φ i 0) (fun x => φ j (x * t)) hN0 hd hZ' hcont
    (h3 κ hκ3 Tw hN S i) (hψ j).cont hinv (hψ j).bdd hper
  exact hpet (hglue.trans hz)

end ArtinGaloisProofs.ThetaPeterssonUnfolding
