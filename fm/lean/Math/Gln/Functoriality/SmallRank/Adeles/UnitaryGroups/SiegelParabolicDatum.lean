import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.IntegrationFormulasAbstract
import Gln.Functoriality.SmallRank.AutomorphicForms.SiegelEisenstein.ConditionalContinuation
import Gln.Functoriality.SmallRank.LFunctions.UnitaryUnfolding.FourierExpansionStatement
open NumberField Matrix MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.ParabolicIntegrationFormulas
open UnitaryLift Hh
open SymplecticTransfer (IsQ)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG tG jG_tG_eq_self tG_jG_eq_self)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem leviConjOnUnipotent_mul (a b : LA E n) (u : AdelicSiegelRadical E n) : cU (a * b) u = cU a (cU b u) :=
  Subtype.ext (by simp only [leviConjRadical_val, map_mul]; group)
theorem measurable_cU (a : LA E n) : Measurable (cU a : AdelicSiegelRadical E n → AdelicSiegelRadical E n) := (cU a).continuous.measurable
theorem map_conj_eq_modulus_smul {ν : Measure (AdelicSiegelRadical E n)} {F} (hq : IsQ (ΓH E n) (SiegelUnipotentRadical n (AdeleRingProduct E)) ν F) (a : LA E n) :
    ν.map (cU a) = ENNReal.ofReal (adL a ^ (-(n : ℝ))) • ν := by
  have := hq.1
  let μ1 : Measure (L1 E n) := Measure.haar
  obtain ⟨D1, -, fd⟩ := LocalHarmonicAnalysis.exists_fd (AutomorphicRepresentationsGL.Γ1 E (Fin n))
  have fin := (LocalHarmonicAnalysis.reductionTheoryStatement_numberField E n μ1 D1 inferInstance (fd μ1)).1
  have : μ1.IsMulRightInvariant := WhittakerFunctionals.right_of_lattice μ1 (fd μ1) fin
  have h1 := map_leviConjRadical_normOne hq (fd μ1) fin (AutomorphicRepresentationsGL.pj a)
  obtain ⟨V, hV, v, v0, v1, hv⟩ := scale ν
  have := (cU (realScalarCentralElement n (AutomorphicRepresentationsGL.tG a))).isHaarMeasure_map ν
  obtain ⟨c, hc, e⟩ := SymplecticTransfer.haar_eq_smul (ν.map (cU (realScalarCentralElement n (AutomorphicRepresentationsGL.tG a)))) ν
  have a0 := hv 0
  have a1 := hv (-AutomorphicRepresentationsGL.tG a)
  rw [neg_neg, ← Measure.map_apply (measurable_cU _) hV.measurableSet, e] at a1
  have e0 : cU (realScalarCentralElement n (-0) : LA E n) ⁻¹' V = V := by
    ext u; rw [neg_zero, centralElement_zero₂, Set.mem_preimage, show cU (1 : LA E n) u = u from Subtype.ext (by simp [leviConjRadical_val])]
  rw [e0] at a0
  simp only [mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul] at a0
  rw [Measure.smul_apply, a0, ENNReal.smul_def, smul_eq_mul, ENNReal.mul_left_inj v0 v1] at a1
  have e2 : (cU a : AdelicSiegelRadical E n → AdelicSiegelRadical E n) = cU (realScalarCentralElement n (AutomorphicRepresentationsGL.tG a)) ∘ cU (AutomorphicRepresentationsGL.pj a).1 := funext fun u => by
    rw [Function.comp, ← leviConjOnUnipotent_mul, realScalarCentralElement, AutomorphicRepresentationsGL.adelicScalar_mul_normOneProj]
  rw [e2, ← Measure.map_map (measurable_cU _) (measurable_cU _), h1, e, ENNReal.smul_def, a1]
  congr 2
  rw [adL, ← AutomorphicRepresentationsGL.exp_logNormDet, ← Real.exp_mul, Fintype.card_fin]; congr 1; ring
theorem lQ_mA_mul (a : LA E n) {u : AdelicUnitaryNN E n} (hu : u ∈ SiegelUnipotentRadical n (AdeleRingProduct E)) (h) : lQ ⟨mA a * u, h⟩ = jG a := by
  obtain ⟨B, hB⟩ := mat_mA_mul_eq_fromBlocks a hu
  exact Units.ext (by show (UnitaryLift.mat (mA a * u)).toBlocks₁₁ = _; rw [hB]; rfl)
theorem um (a : LA E n) (u : AdelicSiegelRadical E n) : u.1 * mA a = mA a * (cU a⁻¹ u).1 := by rw [leviConjRadical_val, map_inv]; group
theorem dat (hI : HasIwasawaDecomposition₂ (unitaryDatumH E n)) {ν : Measure (AdelicSiegelRadical E n)} {F} (hq : IsQ (ΓH E n) (SiegelUnipotentRadical n (AdeleRingProduct E)) ν F) :
    Dat (SiegelUnipotentRadical n (AdeleRingProduct E)) (AdelicSiegelParabolic E n) (AdelicMaximalCompactH E n) mA (fun a => adL a ^ (-(n : ℝ))) ν where
  Uc := isClosed_unipotentRadical _
  IsClosedParabolicSubgroup := isClosed_adelicSiegelParabolic
  Kc := hI.1
  mc := continuous_adelicSiegelLevi₂
  dc := AutomorphicRepresentationsGL.abDet_cont.rpow_const fun a => .inl (leviAbsDet_pos a).ne'
  dp a := Real.rpow_pos_of_pos (leviAbsDet_pos a) _
  dm a b := by rw [leviAbsDet_mul, Real.mul_rpow (leviAbsDet_pos a).le (leviAbsDet_pos b).le]
  hom := by
    have mem : ∀ q : AdelicSiegelParabolic E n, q.1 * (mA (tG (lQ q)))⁻¹ ∈ SiegelUnipotentRadical n (AdeleRingProduct E) := fun ⟨q, hq⟩ => by
      obtain ⟨a, u, hu, rfl⟩ := par hq
      rw [lQ_mA_mul a hu, tG_jG_eq_self]; exact mA_conj_mem_UH a hu
    have pm : ∀ p : AdelicSiegelRadical E n × LA E n, p.1.1 * mA p.2 ∈ AdelicSiegelParabolic E n := fun p => by rw [um]; exact P_mem _ (cU _ _).2
    have l : ∀ p : AdelicSiegelRadical E n × LA E n, tG (lQ ⟨_, pm p⟩) = p.2 := fun p => by
      have : (⟨_, pm p⟩ : AdelicSiegelParabolic E n) = ⟨mA p.2 * (cU p.2⁻¹ p.1).1, P_mem _ (cU _ _).2⟩ := Subtype.ext (um _ _)
      rw [this, lQ_mA_mul _ (cU _ _).2, tG_jG_eq_self]
    have c1 : Continuous fun q : AdelicSiegelParabolic E n => tG (lQ q) := continuous_toLevi₂.comp continuous_siegelLeviProjection
    refine ⟨⟨⟨fun p => ⟨_, pm p⟩, fun q => (⟨_, mem q⟩, tG (lQ q)), fun p => ?_, fun q => ?_⟩, ?_, ?_⟩, fun _ => rfl⟩
    · exact Prod.ext (Subtype.ext (by simp only [l]; group)) (l p)
    · exact Subtype.ext (by simp)
    · exact ((continuous_subtype_val.comp continuous_fst).mul (continuous_adelicSiegelLevi₂.comp continuous_snd)).subtype_mk _
    · exact ((continuous_subtype_val.mul (continuous_adelicSiegelLevi₂.comp c1).inv).subtype_mk _).prodMk c1
  iwasawa₃ g := by
    obtain ⟨a, u, hu, k, hk, rfl⟩ := Hh.exists_siegel_iwasawa_decomposition hI g
    exact ⟨_, P_mem a hu, k, hk, rfl⟩
  mod a f hf := by
    have := lintegral_map (μ := ν) (f := fun u : AdelicSiegelRadical E n => f u.1) (hf.comp measurable_subtype_coe) (measurable_cU a)
    rw [map_conj_eq_modulus_smul hq, lintegral_smul_measure, smul_eq_mul] at this
    exact this.symm
theorem ΓR_rat {k : ℕ} {l : LA E n} (h : l ∈ RankinSelbergTheory.ΓR E n k) : ∃ γ ∈ CellEstimates.MirabolicSeriesAndConstantTerms.rowGrp n k E, AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ = l := h
theorem adL_rational_eq_one (γ : GL (Fin n) E) : adL (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E (Fin n) γ) = 1 := AutomorphicRepresentationsGL.mem_normOneSubgroup.1 (AutomorphicRepresentationsGL.rat_mem γ)
theorem mA_rational_mem_rational_points {k : ℕ} (l : RankinSelbergTheory.ΓR E n k) : mA l.1 ∈ ΓH E n := by
  obtain ⟨γ, -, e⟩ := ΓR_rat l.2
  rw [← e]; exact mem_ΓU.2 (adelicLevi_rational₃ γ)
abbrev ΓUH (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) := (ΓH E n).subgroupOf (SiegelUnipotentRadical n (AdeleRingProduct E))
theorem mu_inj {a a' : LA E n} {u u' : AdelicUnitaryNN E n} (hu : u ∈ SiegelUnipotentRadical n (AdeleRingProduct E)) (hu' : u' ∈ SiegelUnipotentRadical n (AdeleRingProduct E)) (e : mA a * u = mA a' * u') :
    a = a' ∧ u = u' := by
  have : a = a' := LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.injective (by
    rw [← lQ_mA_mul a hu (P_mem a hu), ← lQ_mA_mul a' hu' (P_mem a' hu')]; congr 2)
  subst this; exact ⟨rfl, mul_left_cancel e⟩
theorem par_rat {g : AdelicUnitaryNN E n} (hg : g ∈ ΓH E n) (hq : g ∈ AdelicSiegelParabolic E n) : ∃ (γ : GL (Fin n) E) (u : ΓUH E n),
    g = mA (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ) * u.1.1 ∧ (GeneralLinearGroup.map (φK E) γ).val = (UnitaryLift.mat g).toBlocks₁₁ := by
  obtain ⟨a, u, hu, rfl⟩ := par hq
  obtain ⟨δ, hδ⟩ := mem_ΓU.1 hg
  obtain ⟨δ', hδ'⟩ := mem_ΓU.1 (inv_mem hg)
  obtain ⟨B, hB⟩ := mat_mA_mul_eq_fromBlocks a hu
  have inj : Function.Injective (φK E) := (φK E).injective
  have e1 : (δ.val.toBlocks₁₁).map (φK E) = (jG a).val := by
    have : δ.val.map (φK E) = UnitaryLift.mat (mA a * u) := congrArg Units.val hδ
    have := congrArg toBlocks₁₁ (this.trans hB); exact this
  have e2 : (δ'.val.toBlocks₁₁).map (φK E) = ((jG a)⁻¹).val := by
    have h : δ'.val.map (φK E) = UnitaryLift.mat (mA a * u)⁻¹ := congrArg Units.val hδ'
    have := congrArg toBlocks₁₁ (h.trans (inv_block hB))
    rw [toBlocks_fromBlocks₁₁, conjTranspose_conjTranspose] at this; exact this
  have e3 : δ.val.toBlocks₁₁ * δ'.val.toBlocks₁₁ = 1 := Matrix.map_injective inj (by
    show (_ * _ : Matrix _ _ E).map _ = (1 : Matrix _ _ E).map _
    rw [Matrix.map_mul, e1, e2, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)])
  let γ : GL (Fin n) E := ⟨_, _, e3, mul_eq_one_comm.1 e3⟩
  have e4 : AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ = a := LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.injective (by rw [LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map]; exact Units.ext e1)
  refine ⟨γ, ⟨⟨u, hu⟩, ?_⟩, by rw [e4], by rw [hB]; exact e1⟩
  have := mul_mem (inv_mem (mem_ΓU.2 (adelicLevi_rational₃ γ))) hg
  rw [e4, inv_mul_cancel_left] at this; exact this
end UnitaryWhittaker.ParabolicIntegrationFormulas
