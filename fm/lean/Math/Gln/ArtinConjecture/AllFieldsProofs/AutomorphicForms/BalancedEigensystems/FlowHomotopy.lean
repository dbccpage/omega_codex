import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BalancedEigensystems.AnnihilationStatements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.HomotopyLimit
set_option autoImplicit false
open scoped Matrix Topology Classical Kronecker
open MeasureTheory Filter Set
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps OpenLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinAllFieldsLemmas.FlowHomotopyAnnihilation
open AutomorphicCohomology AutomorphicCohomology.HomotopyLimitLocality AutomorphicCohomology.ParabolicFormGluing AutomorphicCohomology.FlowTailVanishing
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} {w : S.CoefficientSystem δ}

theorem hi_phiModuleDegree {p : ParabolicData S} {D : ℝ → Matrix ι ι ℝ} {Gd : ℕ → G × Gf → Prop} {c : Frm G Gf ι δ} {k : ℕ}
    (h : ∀ t : ℝ, HasFormDegree k (htpy w p D t c)) : HasFormDegree k (hi w p D Gd c) :=
  fun x q hq => h _ x q hq

theorem phiModuleDegree_smul_add {k : ℕ} {c c' : Frm G Gf ι δ} (s : ℂ) (h : HasFormDegree k c) (h' : HasFormDegree k c') : HasFormDegree k (s • c + c') :=
  fun x q hq => by simp [h x q hq, h' x q hq]

theorem gradedCuspRegionAnnihilation_holds : ArtinAllFieldsProofs.P3_11.GradedCuspRegionAnnihilation := by
  unfold ArtinAllFieldsProofs.P3_11.GradedCuspRegionAnnihilation ArtinAllFieldsProofs.P3_11.MakesClosedFormsExactInDegree ArtinAllFieldsProofs.P3_11.AnnihilatesInDegree
  intro hCalc hFlow hCut G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S w hLG Γ L Kf m C F σ τ hτ j hLK hOL hσ hKA β T hβ hdeg hcl
  have hR := RegionCutoff.invariantRegionFamily_par C F σ hσ
  have hle : parabolicRationalPoints Γ (F.par σ) ≤ Γ := inf_le_left
  have hP : ∀ γ ∈ parabolicRationalPoints Γ (F.par σ), γ.1 ∈ (F.par σ).P := fun γ hγ => Subgroup.mem_comap.1 (Subgroup.mem_inf.1 hγ).2
  have hU : ∀ γ ∈ Γ, ∀ x, (∀ i ∈ σ, (0 : ℝ) < C.b i x) → (∀ i ∈ σ, (0 : ℝ) < C.b i (γ * x)) → γ ∈ parabolicRationalPoints Γ (F.par σ) :=
    fun γ hγ x h h' => Subgroup.mem_inf.2 ⟨hγ, Subgroup.mem_comap.2 ((F.mem σ hσ _).2 fun i hi' => C.uniq i γ hγ x (h i hi') (h' i hi'))⟩
  obtain ⟨D, -, -, -, -, -, hFl⟩ := hFlow G A ι κ Gf δ S w hLG (F.par σ)
  obtain ⟨hF0, hF1⟩ := hFl (parabolicRationalPoints Γ (F.par σ)) L hP
  have hC := hCalc G A ι κ Gf δ S w hLG Γ L
  have hC' := hCalc G A ι κ Gf δ S w hLG (parabolicRationalPoints Γ (F.par σ)) L
  obtain ⟨Fc, -, dd, -, -, hdg, -, hk, -⟩ := hC.2.1 β hβ
  have Fc' := form_res hle Fc
  have Fβ' := form_res hle hβ
  set T₀ := max T 0 with hT₀
  have hT0 : 0 ≤ T₀ := le_max_right _ _
  have hTail := tail_of C F σ (le_max_left T 0) (c := dExt w β) hcl
  have hF0c := hF0 _ ⟨Fc'.1, fun y => (Fc'.2 y).cont⟩
  have h0ctr := hF0c.2.2.1
  have hcont : ∀ x, Continuous fun t => pull w (F.par σ) D t (contractFlowGenerator (F.par σ) (dExt w β)) x := fun x =>
    ((hF0 _ h0ctr).1 x.2 |>.comp (continuous_id.prodMk continuous_const) : _)
  have hFh : ∀ t : ℝ, Form w (parabolicRationalPoints Γ (F.par σ)) L (htpy w (F.par σ) D t (dExt w β)) := fun t => (hF1 _ t Fc').2.1
  have hdh := fun t : ℝ => (hF1 _ t Fc').2.2.2
  have hiF := hi_form hTail hcont hFh
  have hid := hi_d hTail hcont hdh dd
  set hh := AutomorphicCohomology.HomotopyLimitLocality.hi w (F.par σ) D (fun n x => ∀ i ∈ σ, T₀ < C.b i x + n) (dExt w β) with hhh
  have hhd : HasFormDegree j hh := hi_phiModuleDegree fun t => (hF0c.2.2.2 (j + 1) t (hdg j hdeg).1).2.1
  obtain ⟨Fb, db, -⟩ := (hC'.1 β hh 1 Fβ' hiF)
  have cl' : dExt w ((1 : ℂ) • β + hh) = 0 := by
    rw [db]
    funext x
    simp [hid x]
  obtain ⟨η', hη', hd⟩ := hKA _ Fb (phiModuleDegree_smul_add 1 hdeg hhd) cl'
  obtain ⟨Cl, hCl0, hn⟩ := near_of hR
  obtain ⟨c₀, hc₀, hcut⟩ := CutoffConvolution.cut_fn hR
  obtain ⟨f, fsm, finv, frt, fb, fsup, fone⟩ := hcut (T₀ + Cl + Cl)
  have hv : Form w (parabolicRationalPoints Γ (F.par σ)) L (fun x => f x • η' x) := by
    refine ⟨⟨fun k hk' x => ?_, fun γ hγ x => ?_, fun u x => ?_⟩, fun y => (fsm y).smul (hη'.2 y)⟩
    · have e : f (x.1 * k, x.2) = f x := by simpa using frt k hk' 1 Kf.one_mem x
      simp only [e, Matrix.mulVec_smul, hη'.1.eqK k hk' x]
    · simp only [hη'.1.inv γ hγ x, finv γ hγ x]
    · have e : f (x.1, x.2 * u) = f x := by simpa using frt 1 S.K.one_mem u (hLK u.2) x
      simp only [e, hη'.1.lev u x]
      exact smul_comm _ _ _
  have hs : ∀ x, f x • η' x ≠ 0 → ∀ i ∈ σ, T₀ + Cl + Cl < C.b i x := fun x h =>
    fsup x fun h0 => h (by simp [h0])
  have hη := form_glue hR hU hLK hCl0 hn (by linarith) hv hs
  obtain ⟨s, hsf⟩ := transl_fin (Finset ι × δ → ℂ) τ
  obtain ⟨Cτ, hCτ⟩ := C.lip (({1} : Set G) ×ˢ (s : Set Gf)) (isCompact_singleton.prod s.finite_toSet.isCompact)
  refine ⟨_, T₀ + Cl + Cl + c₀ + Cl + |Cτ|, hη, fun x hx => ?_⟩
  obtain ⟨γ, hγ, hb⟩ := F.flag σ _ x (by positivity) hx
  have eH : heckeActionForm τ β (γ * x) = heckeActionForm τ β x := (hk τ hτ).1.1.inv γ hγ x
  have eD := ((hC.2.1 _ hη).1.1.inv γ hγ x)
  rw [← eH, ← eD]
  have e1 := d_loc (w := w) (f := gluing₂ Γ (fun x => ∀ i ∈ σ, (0 : ℝ) < C.b i x) fun x => f x • η' x) (g := η') 1 (γ * x) (by
    filter_upwards [hn (γ * x)] with z hz
    have hz1 := (hz 1 (T₀ + Cl + Cl + c₀)).1 (by
      rw [one_mul]
      intro i hi'
      linarith [hb i hi', abs_nonneg Cτ])
    rw [one_mul] at hz1 ⊢
    have hz0 : ∀ i ∈ σ, (0 : ℝ) < C.b i (z, (γ * x).2) := fun i hi' => by
      linarith [hz1 i hi']
    have := glue_eq_of_mem (Γ' := parabolicRationalPoints Γ (F.par σ)) (v := fun x => f x • η' x) hU hv.1.inv (x := (z, (γ * x).2)) Γ.one_mem (by rwa [one_mul])
    rw [one_mul] at this
    rw [this]
    simp only [fone _ hz1, one_smul])
  rw [one_mul] at e1
  rw [e1, hd]
  unfold heckeActionForm
  refine hsf _ _ _ fun a ha => ?_
  have hz : (∀ i ∈ σ, T₀ < C.b i ((γ * x).1, (γ * x).2 * a) + ((0 : ℕ) : ℝ)) := fun i hi' => by
    have l := (abs_le.1 (hCτ i (γ * x) (1, a) ⟨rfl, ha⟩)).1
    have e : γ * x * (1, a) = ((γ * x).1, (γ * x).2 * a) := by
      ext <;> simp
    rw [e] at l
    have := hb i hi'
    have := le_abs_self Cτ
    push_cast
    linarith
  have := hi_zero hTail hcont hz
  show β _ = ((1 : ℂ) • β + hh) _
  simp only [Pi.add_apply, one_smul]
  rw [show hh ((γ * x).1, (γ * x).2 * a) = 0 from this, add_zero]

end ArtinAllFieldsLemmas.FlowHomotopyAnnihilation

theorem ArtinAllFieldsProofs.P3_11.gradedCuspRegionAnnihilation_holds₂ : ArtinAllFieldsProofs.P3_11.GradedCuspRegionAnnihilation := ArtinAllFieldsLemmas.FlowHomotopyAnnihilation.gradedCuspRegionAnnihilation_holds
