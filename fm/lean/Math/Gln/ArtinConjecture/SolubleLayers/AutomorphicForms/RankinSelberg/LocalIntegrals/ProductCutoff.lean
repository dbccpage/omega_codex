import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.LocalIntegrals.SplitCutoff
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.LocalIntegrals.InertCutoff
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.LocalIntegrals.GlobalCutoff
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.LocalIntegrals.IntegralHilbert90
import Gln.ArtinConjecture.GaloisFields.Adeles.HaarFactorization.TestFunctionFactorization
import Gln.ArtinConjecture.GaloisFields.Statements.Periods.FlickerGlobalIdentity
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinSoluble.X.A12.Loc
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.Mz ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation ArtinGalois.AutomorphicHeckeAnalysis.ProductMeasureFubini
attribute [local instance] ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.inst_measurableSpace_gl_adicCompletion ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.inst_borelSpace_gl_adicCompletion
variable {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) {m : ℕ}
open ArtinGalois.AutomorphicHeckeAnalysis.L12 (IsMassFormulaSystem E0 T0 DsW)

theorem eventually_cpt_mem (s : RamanujanSelberg.G k m) : ∀ᶠ w in Filter.cofinite, cpt w s ∈ RamanujanSelberg.KO w m := by
  have h (x : RamanujanSelberg.G k m) : ∀ᶠ w in Filter.cofinite, ∀ i j, ‖(cpt w x).val i j‖ ≤ 1 :=
    Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j =>
      Filter.Eventually.mono (x.val i j).2.2 fun w hw => Valued.toNormedField.norm_le_one_iff.2 hw
  filter_upwards [h s, h s⁻¹] with w h1 h2
  rw [map_inv] at h2
  exact ArtinGaloisProofs.TestFunctionFactorization.mem_integralGL_of_norm_le_one w (cpt w s) h1 h2

variable {g} {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K} {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS}
  {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {κ : ℕ} {O : ℝ} {S : Sys T Tw n gc g κ O}

theorem sysY_admissible (hW : IsMassFormulaSystem S) : ArtinGalois.AutomorphicHeckeAnalysis.L12.EOk S (E0 S, T0 S) := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 ArtinGalois.AutomorphicHeckeAnalysis.L12.T0
  rw [dif_pos hW.2, dif_pos hW.2]
  exact hW.2.choose_spec

theorem sysY_std (hW : IsMassFormulaSystem S) (i) : ArtinGalois.AutomorphicHeckeAnalysis.L10.IsStandardSystemDatum S (E0 S) (T0 S) i 0 (DsW S i 0) := by
  obtain ⟨D, hD, -⟩ := (sysY_admissible hW).2.2.2.2.2.2 i 0 (by intro p hp; simp at hp)
  have h : ∃ D, ArtinGalois.AutomorphicHeckeAnalysis.L10.IsStandardSystemDatum S (E0 S) (T0 S) i 0 D := ⟨D, hD⟩
  unfold ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW
  rw [dif_pos h]
  exact h.choose_spec

theorem exists_integralOffPlacesIndicator_eq_one (hc : ConjStd) (hW : IsMassFormulaSystem S) (i y) (hy : S.Φ i 0 (g.act 1 y) ≠ 0) :
    ∃ h ∈ FixedTimesCentreSubgroup g (2 * n + 1), IntegralOffPlacesIndicator (E0 S) (h * y) = 1 := by
  refine integral_hilbert90 g hc _ y fun v hv => ?_
  obtain ⟨hSE, -, -, -, hT, -⟩ := sysY_admissible hW
  obtain ⟨f, -, -, hP, -, hstd⟩ := sysY_std hW i
  have hs : g.InAdelicSymmetricSpace (g.act 1 y) := ArtinGaloisProofs.a12_l7n_exp7.act_mem_symmetricSpace g hc (by simp [GlobalChoices.InAdelicSymmetricSpace, GlobalChoices.bar]) y
  generalize g.act 1 y = s at *
  obtain ⟨c, -, -, h⟩ := hstd v (fun h => hv (hSE v h)) (by simp)
  have h3 := (h (g.act s (T0 S)) (ArtinGaloisProofs.a12_l7n_exp7.act_mem_symmetricSpace g hc hs _)).2
  have ha : g.act (g.act s (T0 S)) (T0 S)⁻¹ = s := by
    rw [ArtinGaloisProofs.TestFunctionFactorization.act_act, mul_inv_cancel]; simp [GlobalChoices.act, GlobalChoices.bar]
  rw [ha] at h3
  obtain ⟨z, hz, z1, z2⟩ := h3 fun h0 => hy <| mul_eq_zero_of_right (S.Φa s) <| (hP.1 s hs).trans <|
    finprod_eq_zero _ v h0 <| Filter.eventually_cofinite.1 <| by
      have hi : Function.Injective fun v : (places k).V => v.1 := Subtype.val_injective
      filter_upwards [hP.2.1, hi.tendsto_cofinite.eventually (eventually_cpt_mem s)] with u h1 h2 using h1 s hs h2
  obtain ⟨t1, t2⟩ := hT v (Or.inl hv)
  have key (w) (t1 : cpt w (T0 S) = 1) (t2 : cpt (conjOf w) (T0 S) = 1)
      (h : cpt w (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * g.act s (T0 S)) ∈ RamanujanSelberg.KO w _) : cpt w (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * s) ∈ RamanujanSelberg.KO w _ := by
    rw [GlobalChoices.act, map_mul, map_mul, map_mul, map_inv, t1, inv_one, one_mul, ← mul_assoc] at h
    rw [map_mul]
    exact (mul_mem_cancel_right (ArtinGaloisProofs.TestFunctionFactorization.component_conjugate_mem_integralGL hc g w _ (by rw [t2]; exact one_mem _))).1 h
  exact ⟨z, hz, key _ t1 t2 z1, key _ t2 (by rw [ArtinGaloisProofs.g1true.conjOf_conjOf]; exact t1) z2⟩

theorem allS_mono {P} (hP : ForallGlobalChoices P) {Q : type_of% P} (h : ∀ (k : Fld) [NumberField k] [IsCMField k] (k' L K : Fld) [NumberField K] [NumberField L]
    hS T gc g n O, P k k' L K hS T gc g n O → Q k k' L K hS T gc g n O) : ForallGlobalChoices Q := by
  unfold ForallGlobalChoices ForallTwistData at *
  beta_reduce at *
  intros
  apply h
  apply hP <;> assumption

theorem hilbert90CutoffProduct_of (hy : Hyps) (hw : ArtinGalois.AutomorphicHeckeAnalysis.Wl.WeilCut) (hM : ArtinGalois.AutomorphicHeckeAnalysis.FlickerPeriodIntegral₂.MemberLocalComponentsExist) : Hilbert90CutoffProduct := by
  intro _ _ hc
  refine allS_mono (hM hy) ?_
  intro k _ _ k' L K _ _ hS T gc g n O hM κ Tw hN S hW νH hν μw hμ
  have loc (v) : ∃ (β : RamanujanSelberg.G k (2 * n + 1) → ℝ) (c : ℂ), LocCut g v β ∧ ∀ i (τ : ArtinGalois.PW.Mem Tw i) Wf,
      InMod g (E0 S) τ Wf → v ∈ E0 S →
      productMeasureIntegralAbovePlace μw v (fun y => (β y : ℂ) * locΦ S i v (g.act 1 y) * conj (locPhi g v Wf (g.act 1 y))) =
        c * locInt g v (DsW S i 0).Φs (DsW S i 0).Φi Wf := by
    by_cases h : (places k).split v
    · obtain ⟨β, c, hβ, e⟩ := split_cut g hc hμ v h
      refine ⟨β, c, hβ, fun i τ Wf hI hv => ?_⟩
      obtain ⟨φ, σ₁, σ₂, a, b, d⟩ := (hM Tw hN i τ v).1 h
      obtain ⟨f, -, -, hP, -⟩ := sysY_std hW i
      obtain ⟨ω, -, ht, -⟩ := hP.2.2.1 v h
      simp only [locΦ, locPhi, locInt, dif_pos h]
      exact e ω _ ht σ₂ _ _ ((hI.2 v hv).1 h φ σ₁ σ₂ a b d).2
    · obtain ⟨β, c, hβ, e⟩ := inert_cut g hc hw hμ v h
      refine ⟨β, c, hβ, fun i τ Wf _ _ => ?_⟩
      simp only [locΦ, locPhi, locInt, dif_neg h, mul_assoc]
      exact e fun s => (DsW S i 0).Φi v h s * conj ((g.Qi v h).InertTestFunctionOfWhittaker (Wf (g.Qi v h).w) s)
  choose βv c hβ e using loc
  obtain ⟨βI, h⟩ := global_cut g hc hw hν (E0 S) βv fun v _ => hβ v
  obtain ⟨h1, h2, h3, h4⟩ := h _ rfl
  exact ⟨βI, βv, c, fun v _ => (hβ v).loc, ⟨h1, h2, h3, fun i y hy => h4 y (exists_integralOffPlacesIndicator_eq_one hc hW i y hy)⟩,
    fun i τ Wf hI v hv => e v i τ Wf hI hv⟩

end ArtinSoluble.X.A12.Loc
