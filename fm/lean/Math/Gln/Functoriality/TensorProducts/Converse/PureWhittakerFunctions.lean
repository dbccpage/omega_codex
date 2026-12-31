import Gln.Functoriality.TensorProducts.Statements.IntermediateStatements
import Gln.Functoriality.TensorProducts.Converse.WhittakerSpaces
import Gln.Functoriality.SmallRank.LFunctions.EntireConverseTheorem.Main
section
open NumberField Filter MeasureTheory Complex Matrix
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FontaineMazurTheory.Cp
open UnitaryConverseTheorem UnitaryConverseTheorem.Cp
open CyclicBaseChange.C (IAb NiceX ArchEntireContinuation)
open AutomorphicRepresentationsGL hiding WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (jG)
open RankinSelbergTheory (em iT ad χb PartialWhittakerCoefficient pW IsRationalFundamentalDomain Au IsSmoothBoundedCuspidal Fix Adm Fac)
section gen
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
abbrev G (K : Type) [Field K] [NumberField K] (n : ℕ) := RankinSelbergTheory.G K n
end gen
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (supp)
variable {k : Fld} [NumberField k] {n : ℕ}
def _root_.FontaineMazurTheory.ConverseTheoremStandardData.f (D : ConverseTheoremStandardData k n) : AutomorphicTensorProduct.Pl k → ℤ := D.nice.choose_spec.choose
abbrev _root_.FontaineMazurTheory.ConverseTheoremStandardData.L (D : ConverseTheoremStandardData k n) := ∀ u : AutomorphicTensorProduct.Pl k, RamifiedLocalData (D.t u) (lch D.ω u) (D.f u)
def GlobalPureWhittaker {D : ConverseTheoremStandardData k n} (L : D.L) (b : Bool) (W : RankinSelbergTheory.ArchimedeanGL₃ k (n + 1) → ℂ) (ξ : GLFiniteAdeles k (n + 1) → ℂ) (g : G k (n + 1)) : ℂ :=
  W g.1 * ξ g.2 * ∏ u ∈ D.S, (L u).w b (cp u g.2)
def MemLocalCompactSubgroups {D : ConverseTheoremStandardData k n} (L : D.L) (g : G k (n + 1)) : Prop := ∀ u ∈ D.S, cp u g.2 ∈ (L u).K'
def ForAllConverseData₂ (P : ∀ (k : Fld) [NumberField k] (n : ℕ) (D : ConverseTheoremStandardData k n), D.L → Prop) : Prop :=
  In → ∀ (k : Fld) [NumberField k] (n : ℕ) (D : ConverseTheoremStandardData k n) (L : D.L), P k n D L
structure LF (D : ConverseTheoremStandardData k n) : Prop where
  lf : LocFam D.d.P
  ws : ∀ v ∉ D.S, LocalHarmonicAnalysis.WhittakerTypeLFactors.HasWhittakerTypeFunctional (D.d.LocalStandardModule v) (ψv v)
  cc : ∀ v ∉ D.S, IsLocalCentralCharacter (D.d.LocalStandardModule v) (lch D.ω v)
def LocalFactsForAllData : Prop := In → ∀ (k : Fld) [NumberField k] (n : ℕ) (D : ConverseTheoremStandardData k n), LF D
def WhittakerGaugeBounds₄ : Prop := ForAllConverseData₂ fun _ _ _ D L => ∀ W ∈ D.𝒲, ∀ ξ ∈ Pif D.d.P, ∀ b, IsGaugeBounded true (GlobalPureWhittaker L b W ξ) ∧ IsGaugeBounded false (dualWhittaker₃ (GlobalPureWhittaker L b W ξ))
def Eul : Prop := ForAllConverseData₂ fun k _ n D L => ∃ C : ℂ, ∀ (μ : Measure (G k n)) DN, μ.IsHaarMeasure → IsRationalFundamentalDomain 0 μ DN →
  ∀ π : Cusp k (Fin n), π.Unitary → ∃ w : RankinSelbergTheory.ArchimedeanGL₃ k n → ℂ, w ≠ 0 ∧ Fac false π w ∧ ∀ W ∈ D.𝒲, ∀ ξ, Pure D.d.P ξ →
    ∀ W', Adm false π W' → ∃ (I : ℂ → ℂ) (x₁ : ℝ), Differentiable ℂ I ∧ RankinSelbergTheory.Poly I ∧ ∀ s : ℂ, x₁ < s.re →
      I s = ∫ h in DN, GlobalPureWhittaker L true W (productOutside ξ) (em n.le_succ h) * pW w W' h * (ad h : ℂ) ^ (s - 1 / 2) ∂μ ∧
      I (1 - s) = C * ∫ h in DN, dualWhittaker₃ (GlobalPureWhittaker L false W (productOutside ξ)) (em n.le_succ h) * dualWhittaker₃ (pW w W') h * (ad h : ℂ) ^ (s - 1 / 2) ∂μ
def UV : Prop := ForAllConverseData₂ fun _ _ _ D L => ∃ C : ℂ, ∀ W ∈ D.𝒲, ∀ ξ ∈ Pif D.d.P, ∀ g, MemLocalCompactSubgroups L g →
  ser (GlobalPureWhittaker L true W ξ) g = C * ser (dualWhittaker₃ (GlobalPureWhittaker L false W ξ)) (iT g)
def GaugeBoundsOfLocalFacts : Prop := LocalFactsForAllData → WhittakerGaugeBounds₄
def EulerProductOfInputs : Prop := SimpleTraceFormula.SimpleSupercuspidalProperties → LocalFactsForAllData → WhittakerGaugeBounds₄ → Unfolding₂ → Eul
def SeriesEqualityOfInputs : Prop := LocalFactsForAllData → WhittakerGaugeBounds₄ → UnitaryConverseTheorem.Cp.Conv → Unfolding₂ → MellinInversion → Spec → Eul → UV
theorem unr_dat {S : Finset (AutomorphicTensorProduct.Pl k)} {N : ℕ} (d : StandardModuleDatum S N) {v} (hv : v ∉ S) {b : ℝ}
    (hb : ∀ a ∈ d.φ.D v, ∃ z : ℂ, |z.re| ≤ b ∧ a = ch (nu _ z)) : ∃ z : Fin N → ℂ, (∀ a, |(z a).re| ≤ b) ∧
    d.φ.D v = (Finset.univ.val.map fun a => ch (nu (ptV k v) (z a))) ∧ HeckeM (d.LocalStandardModule v) fun a => (SymplecticTransfer.qv v : ℂ) ^ (-z a) := by
  choose w h1 h2 using fun i => hb (LocalHarmonicAnalysis.LinkedSegments.cl (x := ptV k v) (d.Δ v i)) (by
    rw [d.cls v hv]; exact Multiset.mem_map.2 ⟨i, Finset.mem_univ_val _, rfl⟩)
  obtain ⟨hr, H⟩ := FontaineMazurTheory.D.hecke_std (x := ptV k v) (FontaineMazurTheory.D.lt_good (x := ptV k v) (d.lt v hv)) h2
  refine ⟨fun a => w (a.cast hr), fun a => h1 _, ?_, H⟩
  rw [d.cls v hv, Fin.univ_val_map, Fin.univ_val_map, List.ofFn_congr hr.symm]
  exact congrArg _ (congrArg List.ofFn (funext fun a => h2 _))
theorem wt_St {S : Finset (AutomorphicTensorProduct.Pl k)} {N : ℕ} (d : StandardModuleDatum S N) {v} (hv : v ∉ S) : LocalHarmonicAnalysis.WhittakerTypeLFactors.HasWhittakerTypeFunctional (d.LocalStandardModule v) (ψv v) :=
  FontaineMazurTheory.D.lt_wt (x := ptV k v) (BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good v) (d.lt v hv)
theorem locFam (h : SupercuspidalCorrespondenceExists) {S : Finset (AutomorphicTensorProduct.Pl k)} {N : ℕ} (d : StandardModuleDatum S N) : LocFam d.P := by
  refine ⟨fun v => FontaineMazurTheory.D.span_whittaker_rightInvariant _ _, fun v W hW => ?_, fun v => ?_, ?_⟩
  · obtain ⟨Λ, Sw⟩ := wt_St d v.2
    obtain ⟨y, rfl⟩ := FontaineMazurTheory.D.wf_of_mem Sw hW
    exact FontaineMazurTheory.D.whittakerFunction_smooth Sw.s y
  · obtain ⟨Λ, Sw⟩ := wt_St d v.2
    obtain ⟨y, hy⟩ := Sw.one
    exact ⟨_, FontaineMazurTheory.D.wf_mem Sw y, by simp [LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf, hy]⟩
  · obtain ⟨b, hb⟩ := d.φ.unr
    have hu : ∀ᶠ v : SymplecticTransfer.Pf k S in cofinite, SymplecticTransfer.Unram v.1 (ψv v.1) ∧
        ∀ a ∈ d.φ.D v.1, ∃ z : ℂ, |z.re| ≤ b ∧ a = ch (nu _ z) :=
      Subtype.val_injective.tendsto_cofinite.eventually ((RankinSelbergTheory.psi_unr k).and hb)
    filter_upwards [hu] with v ⟨un, hv⟩
    obtain ⟨Λ, Sw⟩ := wt_St d v.2
    obtain ⟨z, -, -, H⟩ := unr_dat d v.2 hv
    choose w h1 h2 using fun i => hv (LocalHarmonicAnalysis.LinkedSegments.cl (x := ptV k v.1) (d.Δ v.1 i)) (by
      rw [d.cls v.1 v.2]; exact Multiset.mem_map.2 ⟨i, Finset.mem_univ_val _, rfl⟩)
    exact FontaineMazurTheory.D.exists_spherical_whittaker_apply_one Sw H un (FontaineMazurTheory.D.isGeneratedBySphericalVectors_standard (x := ptV k v.1) h (d.lt v.1 v.2) h2)
theorem localFactsForAllData_of (h : SupercuspidalCorrespondenceExists) : LocalFactsForAllData := fun _ k _ n D => ⟨locFam h D.d, fun v hv => wt_St D.d hv, fun v hv => by
  rw [← D.cc v hv, D.d.cls v hv]
  exact FontaineMazurTheory.D.cc_std (x := ptV k v) (FontaineMazurTheory.D.lt_good (x := ptV k v) (D.d.lt v hv))⟩
theorem LF.wh {D : ConverseTheoremStandardData k n} (F : LF D) {v} (hv : v ∉ D.S) {W} (h : W ∈ D.d.P ⟨v, hv⟩) : W ∈ Wh (D.d.LocalStandardModule v) (ψv v) :=
  let ⟨_, Sw⟩ := F.ws v hv; FontaineMazurTheory.D.span_whittaker Sw ▸ h
end FontaineMazurTheory.Cp
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FontaineMazurTheory.Cp.WhittakerGauges₂
open UnitaryConverseTheorem UnitaryConverseTheorem.Cp UnitaryConverseTheorem.Cp.LocalGauges
open CyclicBaseChange.C (IAb NiceX ArchEntireContinuation)
open AutomorphicRepresentationsGL hiding WBC
open AutomorphicRepresentationsGL.Loc (cp continuous_localComponent₂ eventually_localComponent_mem_integral₂)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass ClassSubquotientOfProduct)
open SymplecticTransfer (qv IntegralGLSubgroup tμ dg UniT supA)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (Wf)
open LocalHarmonicAnalysis.WhittakerTypeLFactors (WhittakerTypeFunctional)
variable {k : Fld} [NumberField k] {n : ℕ} {D : ConverseTheoremStandardData k n}
theorem exists_gauge_bound_whittakerFunction {v : AutomorphicTensorProduct.Pl k} {ρ : AutomorphicComparison.Rp (LocalGL₆ (n + 1) v)} {ψ Λ} (Sw : WhittakerTypeFunctional ρ.π ψ Λ) (y) :
    ∃ (c : ℕ) (C : ℝ) (B : ℕ), 0 ≤ C ∧ TorusExponentBound c C B (Wf ρ.π Λ y) := by
  obtain ⟨c, C, A₁, h1, h⟩ := Sw.gauge y
  have C0 : 0 ≤ C := by
    have := (h 0 1 (one_mem _)).2
    simp only [Pi.zero_apply, Int.natAbs_zero, Finset.sum_const_zero, pow_zero, mul_one] at this
    exact (norm_nonneg _).trans this
  obtain ⟨B, hB⟩ := pow_unbounded_of_one_lt A₁ (one_lt_two : (1 : ℝ) < 2)
  refine ⟨c, C, B, C0, fun μ k hk => ⟨fun e i => (h μ k hk).1 e i.castSucc i.succ (by simp), (h μ k hk).2.trans ?_⟩⟩
  refine mul_le_mul_of_nonneg_left ?_ C0
  rw [pow_mul]
  exact pow_le_pow_left₀ (by linarith) (hB.le.trans (pow_le_pow_left₀ (by norm_num) (SymplecticTransfer.two_le_residueCard₃ v) B)) _
theorem norm_whittakerFunction_unipotent_mul {v : AutomorphicTensorProduct.Pl k} {ρ : AutomorphicComparison.Rp (LocalGL₆ (n + 1) v)} {ψ Λ} (Sw : WhittakerTypeFunctional ρ.π ψ Λ) (y) (u) (hu : UniT u) (g) :
    ‖Wf ρ.π Λ y (u * g)‖ = ‖Wf ρ.π Λ y g‖ := by
  rw [Sw.uni hu, norm_mul, Circle.norm_coe, one_mul]
theorem loc_gen {v : AutomorphicTensorProduct.Pl k} {ρ : AutomorphicComparison.Rp (LocalGL₆ (n + 1) v)} {ψ Λ ω} (Sw : WhittakerTypeFunctional ρ.π ψ Λ) (hc : IsLocalCentralCharacter ρ ω) (hω : ∀ z, ‖(ω z : ℂ)‖ = 1) (y) :
    ∃ A₀ : ℕ, ∀ A, A₀ ≤ A → ∀ g, ∃ (c : ℕ) (C : ℝ), 0 ≤ C ∧ LocalGaugeBoundAt A c C (Wf ρ.π Λ y) g := by
  obtain ⟨c, C, B, C0, h⟩ := exists_gauge_bound_whittakerFunction Sw y
  have q0 := SymplecticTransfer.residueCard_pos₃ v
  exact ⟨(n + 1) * B, fun A hA g => exists_LH_of_LK (norm_whittakerFunction_unipotent_mul Sw y) (LK_of_Gb_of_le (norm_whittaker_scalar_mul hc hω y) h C0 hA) (by positivity) g⟩
theorem pure_apply_mem_whittakerModel (hl : LF D) {W : LocalFunctionFamily₃ D.S (n + 1)} (hW : Pure D.d.P W) (v : SymplecticTransfer.Pf k D.S) :
    W v ∈ Wh (D.d.LocalStandardModule v.1) (ψv v.1) := hl.wh v.2 (hW.1 v)
theorem exists_whittakerFunctional_of_notMem₃ (hl : LF D) (v) (hv : v ∉ D.S) : ∃ Λ, WhittakerTypeFunctional (D.d.LocalStandardModule v).π (ψv v) Λ := hl.ws v hv
theorem ω_nrm (D : ConverseTheoremStandardData k n) (v) (z) : ‖(lch D.ω v z : ℂ)‖ = 1 := by
  rw [BaseChangeAndInduction.localCharacter_apply]; exact D.uh _
theorem nrm (hl : LF D) {W : LocalFunctionFamily₃ D.S (n + 1)} (hW : Pure D.d.P W) (v : SymplecticTransfer.Pf k D.S) (u) (hu : UniT u) (g) :
    ‖W v (u * g)‖ = ‖W v g‖ := by
  obtain ⟨Λ, Sw⟩ := exists_whittakerFunctional_of_notMem₃ hl v.1 v.2
  obtain ⟨y, hy⟩ := Sw.wh.1 (pure_apply_mem_whittakerModel hl hW v)
  rw [hy]; exact norm_whittakerFunction_unipotent_mul Sw y u hu g
theorem pure_apply_unipotent_mul (hl : LF D) {W : LocalFunctionFamily₃ D.S (n + 1)} (hW : Pure D.d.P W) (v : SymplecticTransfer.Pf k D.S) (u) (hu : UniT u) (g) :
    W v (u * g) = ((LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v.1 (supA u.val) : Circle) : ℂ) * W v g := by
  obtain ⟨Λ, Sw⟩ := exists_whittakerFunctional_of_notMem₃ hl v.1 v.2
  obtain ⟨y, hy⟩ := Sw.wh.1 (pure_apply_mem_whittakerModel hl hW v)
  rw [hy, Sw.uni hu]
  have : ψv v.1 = LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v.1 := UnitaryLift.PsiM.std_eq (ptV k v.1)
  rw [this]
theorem exists_local_bound_of_pure (hl : LF D) {W : LocalFunctionFamily₃ D.S (n + 1)} (hW : Pure D.d.P W) (v : SymplecticTransfer.Pf k D.S) :
    ∃ A₀ : ℕ, ∀ A, A₀ ≤ A → ∀ g, ∃ (c : ℕ) (C : ℝ), 0 ≤ C ∧ LocalGaugeBoundAt A c C (W v) g := by
  obtain ⟨Λ, Sw⟩ := exists_whittakerFunctional_of_notMem₃ hl v.1 v.2
  obtain ⟨y, hy⟩ := Sw.wh.1 (pure_apply_mem_whittakerModel hl hW v)
  rw [hy]
  exact loc_gen Sw (hl.cc v.1 v.2) (ω_nrm D v.1) y
theorem loc_good (hl : LF D) {W : LocalFunctionFamily₃ D.S (n + 1)} (hW : Pure D.d.P W) (v : SymplecticTransfer.Pf k D.S) (hs : SymplecticTransfer.IsNormalizedSphericalGL (W v))
    (hu : SymplecticTransfer.Unram v.1 (ψv v.1)) {b : ℝ} (hb : ∀ a ∈ D.d.φ.D v.1, ∃ z : ℂ, |z.re| ≤ b ∧ a = ch (nu _ z)) {A : ℕ}
    (hA : (n + 1) * SphericalGaugeExponent n b ≤ A) : GaugeBoundOnTorusTimesIntegral A 0 1 (W v) := by
  obtain ⟨Λ, Sw⟩ := exists_whittakerFunctional_of_notMem₃ hl v.1 v.2
  obtain ⟨z, hz, -, H⟩ := unr_dat D.d v.2 hb
  have cs := FontaineMazurTheory.D.sph_cs Sw H hu (pure_apply_mem_whittakerModel hl hW v) hs
  have gb : TorusExponentBound 0 1 (SphericalGaugeExponent n b) (W v) := torusExponentBound_of_whittakerBound (SymplecticTransfer.LF.WBd_of_isCasselmanShalika (WhittakerFunctionals.inSchurBd _) cs (fun a => (z a).re) (fun a => by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (SymplecticTransfer.residueCard_pos₃ _)]; simp) hz)
  obtain ⟨y, hy⟩ := Sw.wh.1 (pure_apply_mem_whittakerModel hl hW v)
  rw [hy] at gb ⊢
  simpa using LK_of_Gb_of_le (norm_whittaker_scalar_mul (hl.cc v.1 v.2) (ω_nrm D v.1) y) gb zero_le_one hA
def φW (L : D.L) (b : Bool) (W : LocalFunctionFamily₃ D.S (n + 1)) (v : AutomorphicTensorProduct.Pl k) : LocalGL₆ (n + 1) v → ℂ :=
  if h : v ∈ D.S then (L v).w b else W ⟨v, h⟩
theorem φW_S (L : D.L) (b) (W : LocalFunctionFamily₃ D.S (n + 1)) {v} (h : v ∈ D.S) : φW L b W v = (L v).w b := dif_pos h
theorem φW_N (L : D.L) (b) (W : LocalFunctionFamily₃ D.S (n + 1)) {v} (h : v ∉ D.S) : φW L b W v = W ⟨v, h⟩ := dif_neg h
def fL (L : D.L) (b : Bool) (ξ : GLFiniteAdeles k (n + 1) → ℂ) (a : GLFiniteAdeles k (n + 1)) : ℂ := ξ a * ∏ u ∈ D.S, (L u).w b (cp u a)
theorem fL_prodW_eq_finprod (L : D.L) (b) {W : LocalFunctionFamily₃ D.S (n + 1)} (hW : Pure D.d.P W) :
    fL L b (productOutside W) = fun a => ∏ᶠ v, φW L b W v (cp v a) := funext fun a => by
  have fin : (Function.mulSupport fun v => φW L b W v (cp v a)).Finite := by
    refine (((finite_mulSupport_local_factors hW.2 a).image Subtype.val).union D.S.finite_toSet).subset fun v hv => ?_
    by_cases h : v ∈ D.S
    · exact Or.inr h
    · refine Or.inl ⟨⟨v, h⟩, ?_, rfl⟩
      show W ⟨v, h⟩ (cp v a) ≠ 1
      have : φW L b W v (cp v a) ≠ 1 := hv
      rwa [φW_N L b W h] at this
  rw [finprod_split D.S fin, fL, productOutside_def]
  congr 1
  · exact finprod_congr fun v => by rw [φW_N L b W v.2]
  · exact Finset.prod_congr rfl fun u hu => by rw [φW_S L b W hu]
theorem pure_fg (hl : LF D) (L : D.L) (b) {W : LocalFunctionFamily₃ D.S (n + 1)} (hW : Pure D.d.P W) :
    ∃ A₀ : ℕ, ∀ A, A₀ ≤ A → HasFiniteGauge A (fL L b (productOutside W)) := by
  obtain ⟨b₀, hb⟩ := D.d.φ.unr
  have good : ∀ᶠ v : SymplecticTransfer.Pf k D.S in cofinite, SymplecticTransfer.IsNormalizedSphericalGL (W v) ∧ SymplecticTransfer.Unram v.1 (ψv v.1) ∧
      ∀ a ∈ D.d.φ.D v.1, ∃ z : ℂ, |z.re| ≤ b₀ ∧ a = ch (nu _ z) :=
    hW.2.and (Subtype.val_injective.tendsto_cofinite.eventually ((RankinSelbergTheory.psi_unr k).and hb))
  let T : Finset (SymplecticTransfer.Pf k D.S) := (eventually_cofinite.1 good).toFinset
  have gv : ∀ v, v ∉ T → SymplecticTransfer.IsNormalizedSphericalGL (W v) ∧ SymplecticTransfer.Unram v.1 (ψv v.1) ∧
      ∀ a ∈ D.d.φ.D v.1, ∃ z : ℂ, |z.re| ≤ b₀ ∧ a = ch (nu _ z) := fun v h => by
    by_contra e; exact h ((eventually_cofinite.1 good).mem_toFinset.2 e)
  choose Av hAv using fun v : SymplecticTransfer.Pf k D.S => exists_local_bound_of_pure hl hW v
  refine ⟨(n + 1) * SphericalGaugeExponent n b₀ + ∑ v ∈ T, Av v, fun A hA => ?_⟩
  have h1 : (n + 1) * SphericalGaugeExponent n b₀ ≤ A := le_trans (Nat.le_add_right _ _) hA
  have h2 : ∀ v ∈ T, Av v ≤ A := fun v hv =>
    le_trans (Finset.single_le_sum (f := Av) (fun _ _ => Nat.zero_le _) hv) (le_trans (Nat.le_add_left _ _) hA)
  rw [fL_prodW_eq_finprod L b hW]
  refine fg_prod _ A ?_ fun v g => ?_
  · have : ∀ᶠ v : AutomorphicTensorProduct.Pl k in cofinite, v ∉ (T.image Subtype.val ∪ D.S) :=
      (Finset.finite_toSet _).eventually_cofinite_notMem
    filter_upwards [this] with v hv
    have hS : v ∉ D.S := fun h => hv (Finset.mem_union_right _ h)
    have hT : (⟨v, hS⟩ : SymplecticTransfer.Pf k D.S) ∉ T := fun h => hv (Finset.mem_union_left _ (Finset.mem_image.2 ⟨_, h, rfl⟩))
    obtain ⟨s, u, bb⟩ := gv _ hT
    rw [φW_N L b W hS]
    exact ⟨s, loc_good hl hW _ s u bb h1⟩
  · by_cases hS : v ∈ D.S
    · rw [φW_S L b W hS]; exact exists_localGaugeBoundAt_ramified (L v) b A g
    · rw [φW_N L b W hS]
      by_cases hT : (⟨v, hS⟩ : SymplecticTransfer.Pf k D.S) ∈ T
      · exact hAv _ A (h2 _ hT) g
      · obtain ⟨s, u, bb⟩ := gv _ hT
        exact exists_LH_of_LK (nrm hl hW _) (loc_good hl hW _ s u bb h1) zero_le_one g
theorem auxLinearMap_add (L : D.L) (b) (x y) : fL L b (x + y) = fL L b x + fL L b y := funext fun a => by simp [fL, add_mul]
theorem auxLinearMap_smul (L : D.L) (b) (c : ℂ) (x) : fL L b (c • x) = c • fL L b x := funext fun a => by simp [fL, mul_assoc]
theorem auxLinearMap_zero (L : D.L) (b) : fL L b 0 = 0 := funext fun a => by simp [fL]
theorem eventually_fg_fL (hl : LF D) (L : D.L) (b) {ξ} (hξ : ξ ∈ Pif D.d.P) : ∃ A₀ : ℕ, ∀ A, A₀ ≤ A → HasFiniteGauge A (fL L b ξ) :=
  Pif_ind (p := fun ξ => ∃ A₀ : ℕ, ∀ A, A₀ ≤ A → HasFiniteGauge A (fL L b ξ)) (fun W hW => pure_fg hl L b hW)
    ⟨0, fun A _ => by rw [auxLinearMap_zero]; exact HasFiniteGauge.zero A⟩
    (fun x _ y _ ⟨a, ha⟩ ⟨c, hc⟩ => ⟨max a c, fun A hA => by
      rw [auxLinearMap_add]; exact (ha A (le_trans (le_max_left _ _) hA)).add (hc A (le_trans (le_max_right _ _) hA))⟩)
    (fun c x _ ⟨a, ha⟩ => ⟨a, fun A hA => by rw [auxLinearMap_smul]; exact (ha A hA).smul c⟩) hξ
end FontaineMazurTheory.Cp.WhittakerGauges₂
end
end
section
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FontaineMazurTheory.Cp
open UnitaryConverseTheorem UnitaryConverseTheorem.Cp
open CyclicBaseChange.C (IAb NiceX ArchEntireContinuation)
namespace WhittakerGauges₂
open UnitaryConverseTheorem.Cp.LocalGauges
open AutomorphicRepresentationsGL hiding WBC
open AutomorphicRepresentationsGL.Loc (cp continuous_localComponent₂ eventually_localComponent_mem_integral₂)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.FlathNumberField (jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular genericUnipotentCharacter χK finiteAdeleAddChar psi)
open SymplecticTransfer (rt rightTranslate_apply₂ FSmooth UniT supA)
variable {k : Fld} [NumberField k] {n : ℕ} {D : ConverseTheoremStandardData k n}
theorem fs_prod (L : D.L) (b) (T : Finset (AutomorphicTensorProduct.Pl k)) : FSmooth fun a : GLFiniteAdeles k (n + 1) => ∏ u ∈ T, (L u).w b (cp u a) := by
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact (SymplecticTransfer.FSmooth.zero (H := GLFiniteAdeles k (n + 1)) (X := ℂ)).comp (fun _ => (1 : ℂ))
  | insert v T hv ih =>
    have := fs_mul (fs_w ((L v).sm b)) ih
    simp only [Finset.prod_insert hv]
    exact this
theorem auxLinearMap_smooth (hl : LF D) (L : D.L) (b) {ξ} (hξ : ξ ∈ Pif D.d.P) : FSmooth (fL L b ξ) :=
  fs_mul (fsmooth_Pif hl.lf hξ) (fs_prod L b D.S)
theorem apply_unipotent_mul_of_mem_pif (hl : LF D) {ξ} (hξ : ξ ∈ Pif D.d.P) {u : GLFiniteAdeles k (n + 1)} (hu : UniT u) (g) :
    ξ (u * g) = ph D.S (supA u.val) * ξ g := by
  refine Pif_ind (p := fun ξ => ξ (u * g) = ph D.S (supA u.val) * ξ g) (fun W hW => ?_) (by simp)
    (fun x _ y _ a b => by simp only [Pi.add_apply, a, b, mul_add])
    (fun c x _ a => by simp only [Pi.smul_apply, a, smul_eq_mul]; ring) hξ
  have f1 : (Function.mulSupport fun v : SymplecticTransfer.Pf k D.S => pv (supA u.val) v.1).Finite :=
    (finite_mulSupport_localAddChar _).preimage Subtype.val_injective.injOn
  rw [productOutside_def, productOutside_def, ph, ← finprod_mul_distrib f1 (finite_mulSupport_local_factors hW.2 g)]
  refine finprod_congr fun v => ?_
  rw [map_mul, pure_apply_unipotent_mul hl hW v _ (uniT_cp₂ hu v.1), superdiagonalSum_localComponent]; rfl
theorem fL_unipotent_mul (hl : LF D) (L : D.L) (b) {ξ} (hξ : ξ ∈ Pif D.d.P) {u : GLFiniteAdeles k (n + 1)} (hu : UniT u) (g) :
    fL L b ξ (u * g) = ((finiteAdeleAddChar (supA u.val) : Circle) : ℂ) * fL L b ξ g := by
  have e : ∏ w ∈ D.S, (L w).w b (cp w (u * g)) = (∏ w ∈ D.S, pv (supA u.val) w) * ∏ w ∈ D.S, (L w).w b (cp w g) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [map_mul, (L w).wh b _ (uniT_cp₂ hu w), superdiagonalSum_localComponent]; rfl
  rw [fL, fL, apply_unipotent_mul_of_mem_pif hl hξ hu, e, finiteAddChar_eq_finprod, finprod_split D.S (finite_mulSupport_localAddChar _), ph]
  ring
theorem globalPureWhittaker_apply (L : D.L) (b W ξ) (g : G k (n + 1)) : GlobalPureWhittaker L b W ξ g = W g.1 * fL L b ξ g.2 := by
  rw [GlobalPureWhittaker, fL, mul_assoc]
theorem gauge_globalPureWhittaker (hl : LF D) (L : D.L) {W} (hW : W ∈ D.𝒲) {ξ} (hξ : ξ ∈ Pif D.d.P) (b) : IsGaugeBounded true (GlobalPureWhittaker L b W ξ) := by
  have hs := auxLinearMap_smooth hl L b hξ
  refine ⟨?_, fun u hu g => ?_, ?_, ?_⟩
  · have : GlobalPureWhittaker L b W ξ = fun g => W g.1 * fL L b ξ g.2 := funext (globalPureWhittaker_apply L b W ξ)
    rw [this]
    exact ((D.fam.cont W hW).comp continuous_fst).mul (hs.isLocallyConstant.continuous.comp continuous_snd)
  · obtain ⟨h1, h2⟩ := uni_parts hu
    rw [globalPureWhittaker_apply, globalPureWhittaker_apply, Prod.fst_mul, Prod.snd_mul, D.fam.wh W hW _ h1, fL_unipotent_mul hl L b hξ h2]
    have : RankinSelbergTheory.χb k true (supA (jG u).val) = genericUnipotentCharacter u.1 * finiteAdeleAddChar (supA u.2.val) := chi_split u
    rw [this, RankinSelbergTheory.cb, if_pos rfl]
    ring
  · refine ⟨SymplecticTransfer.stab (fL L b ξ), SymplecticTransfer.iff_stab.1 hs, fun u hu g => ?_⟩
    rw [globalPureWhittaker_apply, globalPureWhittaker_apply, Prod.fst_mul, Prod.snd_mul]
    have := congrFun hu g.2
    rw [rightTranslate_apply₂] at this
    simp only [mul_one]
    rw [this]
  · obtain ⟨A₁, hA₁⟩ := D.fam.bd W hW
    obtain ⟨A₀, hF⟩ := eventually_fg_fL hl L b hξ
    refine ⟨max A₁ A₀, fun Ω hΩ => ?_⟩
    obtain ⟨Lf, Cf, p, c0, hf⟩ := fg_cpt hs (hF _ (le_max_right _ _)) hΩ
    refine ⟨Lf, p, fun M => ?_⟩
    obtain ⟨C, B, h⟩ := hA₁ (M + (max A₁ A₀ - A₁))
    refine ⟨C * Cf, B, fun t g ht hd hg e => ?_⟩
    rw [globalPureWhittaker_apply, Prod.fst_mul, Prod.snd_mul] at e
    obtain ⟨m1, m2⟩ := hf t.2 hd g.2 hg (right_ne_zero_of_mul e)
    refine ⟨m1, ?_⟩
    have l1 := h t.1 g.1 ht
    have l2 : ‖W (t.1 * g.1)‖ * TotallyRealFunctoriality.gau (max A₁ A₀) M t.1 ≤ C * hI (K := k) g ^ B :=
      (mul_le_mul_of_nonneg_left (gauge_le_gauge_of_le (le_max_left _ _) M t.1) (norm_nonneg _)).trans l1
    rw [globalPureWhittaker_apply, Prod.fst_mul, Prod.snd_mul, norm_mul]
    have X : 0 ≤ (∏ i, af (rtF t.2 i)) ^ max A₁ A₀ := pow_nonneg (Finset.prod_nonneg fun _ _ => zero_le_af _) _
    calc ‖W (t.1 * g.1)‖ * ‖fL L b ξ (t.2 * g.2)‖ * TotallyRealFunctoriality.gau (max A₁ A₀) M t.1 * (∏ i, af (rtF t.2 i)) ^ max A₁ A₀
        = (‖W (t.1 * g.1)‖ * TotallyRealFunctoriality.gau (max A₁ A₀) M t.1) * (‖fL L b ξ (t.2 * g.2)‖ * (∏ i, af (rtF t.2 i)) ^ max A₁ A₀) := by ring
      _ ≤ (C * hI (K := k) g ^ B) * Cf := mul_le_mul l2 m2 (mul_nonneg (norm_nonneg _) X)
          ((mul_nonneg (norm_nonneg _) (gauge_nonneg₂ _ _ _)).trans l2)
      _ = C * Cf * hI (K := k) g ^ B := by ring
end WhittakerGauges₂
theorem gaugeBoundsOfLocalFacts_holds : GaugeBoundsOfLocalFacts := fun hLF hIn k _ n D L W hW ξ hξ b => by
  have hl : LF D := hLF hIn k n D
  have h := WhittakerGauges₂.gauge_globalPureWhittaker hl L hW hξ b
  exact ⟨h, LocalGauges.isGaugeBounded_dualWhittaker h⟩
end FontaineMazurTheory.Cp
end
end
