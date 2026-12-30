import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.Traces
import Gln.Functoriality.SmallRank.LFunctions.DedekindConjecture.LocalStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalSpectrum.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalSpectrum.SiegelSets
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.Basic
import Gln.Functoriality.SmallRank.PadicGroups.Iwahori.SimpleSupercuspidals
import Gln.Functoriality.SmallRank.PadicGroups.Characters.TraceFactorisation
import Gln.Functoriality.SmallRank.TraceFormula.SpectralSeparation.TraceCalculus
import Gln.Functoriality.SmallRank.PadicGroups.Characters.GeneralLinearGroup
import Gln.Functoriality.SmallRank.TraceFormula.Globalisation.RationalPointsInSupport
section
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
open MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture.typ
open LocalHarmonicAnalysis SymplecticTransfer EisensteinContinuation.N SimpleTraceFormula UnitaryTraceComparison.Tr SimpleTraceFormulaKernel WhittakerL2Bounds
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] [μ.IsInvInvariant] {D : Set H}
  {𝒩 : Set (Subgroup H)} (hD : IsFundamentalDomain Γ D μ)
theorem adj_cont {a : H → ℂ} (ca : Continuous a) : Continuous (adj a) :=
  Complex.continuous_conj.comp (ca.comp continuous_inv)
theorem adj_cs {a : H → ℂ} (sa : HasCompactSupport a) : HasCompactSupport (adj a) :=
  (sa.comp_homeomorph (Homeomorph.inv H)).comp_left (g := starRingEnd ℂ) (map_zero _)
include hD in
theorem op_embedding_eq_embedding_conv {a : H → ℂ} (ca : Continuous a) (sa : HasCompactSupport a) (f : C2S Γ μ D 𝒩) :
    ∃ h : conv μ id a f.1 ∈ C2S Γ μ D 𝒩, Op (LC 𝒩 hD) μ a (jH (cuspidalL2Space_closed_invariant hD) f) = jH (cuspidalL2Space_closed_invariant hD) ⟨_, h⟩ := by
  obtain ⟨h, e⟩ := integral_smul_rep_jH_eq_jH_conv (cuspidalL2Space_closed_invariant hD) hD μ continuous_id ca sa f
  refine ⟨h, ?_⟩
  rw [Op_eq _ (ca.integrable_of_hasCompactSupport sa)]
  exact e
include hD in
theorem ex_psi {σ : Submodule ℂ (H → ℂ)} (hσ : ClosedInv Γ 𝒩 μ D σ) {a : H → ℂ} (ca : Continuous a)
    (sa : HasCompactSupport a) {φ : H → ℂ} (hφ : φ ∈ σ) (ne : conv μ id a φ ≠ 0) :
    ∃ ψ ∈ σ, ψ ≠ 0 ∧ ∀ h c, (∀ x, a (x * h) = c * a x) → rt h ψ = conj c • ψ := by
  have ia := ca.integrable_of_hasCompactSupport (μ := μ) sa
  have m1 : conv μ id a φ ∈ σ := (integral_smul_rep_jH_eq_jH_conv hσ hD μ continuous_id ca sa ⟨φ, hφ⟩).1
  have m2 : conv μ id (adj a) (conv μ id a φ) ∈ σ :=
    (integral_smul_rep_jH_eq_jH_conv hσ hD μ continuous_id (adj_cont ca) (adj_cs sa) ⟨_, m1⟩).1
  refine ⟨_, m2, fun e => ne ?_, fun h c hc => funext fun g => ?_⟩
  · obtain ⟨h1, e1⟩ := op_embedding_eq_embedding_conv (𝒩 := 𝒩) hD ca sa ⟨φ, hσ.1 hφ⟩
    obtain ⟨h2, e2⟩ := op_embedding_eq_embedding_conv (𝒩 := 𝒩) hD (adj_cont ca) (adj_cs sa) ⟨_, h1⟩
    have z : (⟨_, h2⟩ : C2S Γ μ D 𝒩) = 0 := Subtype.ext e
    rw [z, map_zero, ← e1, Op_adj _ ia] at e2
    have : Op (LC 𝒩 hD) μ a (jH (cuspidalL2Space_closed_invariant hD) ⟨φ, hσ.1 hφ⟩) = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_left,
        ← ContinuousLinearMap.star_eq_adjoint, e2, inner_zero_left]
    rw [e1] at this
    have y := hilbertEmbedding_injective (cuspidalL2Space_closed_invariant hD) hD (this.trans (map_zero _).symm)
    exact congrArg Subtype.val y
  · show conv μ id (adj a) (conv μ id a φ) (g * h) = conj c * conv μ id (adj a) (conv μ id a φ) g
    simp only [WhittakerL2Bounds.conv, id]
    rw [← integral_mul_left_eq_self _ h⁻¹, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [adj, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left, hc, map_mul]
end DedekindConjecture.typ
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate SimpleTraceFormula
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ finitePlaceEmbeddingGL jR Cusp scA aI UnitaryMaximalCompact)
open SimpleTraceFormula (cp SimpleSupercuspidalType IsLocallyConstantCompactSupport₂ SmI Gam AdelicUnipotentRadicals Triv CuspFn AutomorphicKernel cv adj Op LC IsTwoSidedHaarMeasure LG)
open LocalHarmonicAnalysis (fwd cuspidalL2Space_closed_invariant C2S)
open EisensteinContinuation.N (jH hilbertEmbedding_injective π0_j rtL)
open RankinSelbergTheory (G ArchimedeanGL₃ GF)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture.typ
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem ex_triv (π : Cusp K (Fin n)) (h : π.Unitary) : ∃ c > (0 : ℝ), Triv c π := by
  obtain ⟨s, s0, hs⟩ := h
  by_cases e : s.im = 0
  · exact ⟨1, one_pos, s, hs, by
      rw [show s = 0 from Complex.ext s0 e]; simp⟩
  have y0 : 0 < |s.im| := abs_pos.2 e
  have es : s = s.im * Complex.I := Complex.ext (by simp [s0]) (by simp)
  refine ⟨2 * Real.pi / |s.im|, by positivity, s, hs, ?_⟩
  rw [Complex.exp_eq_one_iff]
  rcases lt_or_gt_of_ne e with l | l
  · refine ⟨-1, ?_⟩
    rw [abs_of_neg l] at *
    rw [es]
    have : (s.im : ℂ) ≠ 0 := by exact_mod_cast e
    push_cast
    simp only [Complex.I_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, mul_one, mul_zero, add_zero]
    field_simp
  · refine ⟨1, ?_⟩
    rw [abs_of_pos l] at *
    rw [es]
    have : (s.im : ℂ) ≠ 0 := by exact_mod_cast e
    push_cast
    simp only [Complex.I_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, mul_one, mul_zero, add_zero]
    field_simp
theorem rightTranslate_mul₃ (a b : G K n) (ψ : G K n → ℂ) : SymplecticTransfer.rt (a * b) ψ = SymplecticTransfer.rt a (SymplecticTransfer.rt b ψ) :=
  funext fun g => congrArg ψ (mul_assoc g a b).symm
theorem components_mem_of_mem_maximalCompact {k : GA K (Fin n)} (hk : k ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n) : (∀ w, k.1.1 w ∈ UnitaryMaximalCompact ℝ (Fin n)) ∧ (∀ w, k.1.2 w ∈ UnitaryMaximalCompact ℂ (Fin n)) ∧
    ∀ v, cp v k.2 ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n) := by
  induction hk using Subgroup.closure_induction with
  | mem x hx => exact hx
  | one => exact ⟨fun _ => one_mem _, fun _ => one_mem _, fun v => by rw [Prod.snd_one, map_one]; exact one_mem _⟩
  | mul a b _ _ ha hb => exact ⟨fun w => mul_mem (ha.1 w) (hb.1 w), fun w => mul_mem (ha.2.1 w) (hb.2.1 w), fun v => by
      rw [Prod.snd_mul, map_mul]; exact mul_mem (ha.2.2 v) (hb.2.2 v)⟩
  | inv a _ ha => exact ⟨fun w => inv_mem (ha.1 w), fun w => inv_mem (ha.2.1 w), fun v => by
      rw [Prod.snd_inv, map_inv]; exact inv_mem (ha.2.2 v)⟩
theorem fin_of (sf : SimpleTraceFormula.Soft K n) {w : RP K} (hw : One w) {ψ : G K n → ℂ} {U : Subgroup (GF K n)} (oU : IsOpen (U : Set (GF K n)))
    (h1 : ∀ k ∈ UnitaryMaximalCompact ℝ (Fin n), SymplecticTransfer.rt (jR w k) ψ = ψ) (h2 : ∀ u ∈ U, SymplecticTransfer.rt (((1, u)) : G K n) ψ = ψ) : AutomorphicRepresentationsGL.IsRightTranslationFinite (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n) ψ := by
  have lF := sf.lgF
  have cC : IsCompact {g : GF K n | ∀ v, cp v g ∈ (SymplecticTransfer.IntegralGLSubgroup v (Fin n) : Set _)} :=
    sf.cptS ∅ (fun v => (SymplecticTransfer.IntegralGLSubgroup v (Fin n) : Set _)) (fun v => SymplecticTransfer.integralGLSubgroup_compact) (fun v _ => subset_rfl)
  obtain ⟨t, -, ht⟩ := cC.elim_nhds_subcover (fun c => {x | c⁻¹ * x ∈ U}) fun c _ =>
    ((oU.preimage (continuous_const_mul c⁻¹)).mem_nhds (by simp [one_mem]))
  have key : ∀ k ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n, SymplecticTransfer.rt k ψ ∈ (fun c : GF K n => SymplecticTransfer.rt (((1, c)) : G K n) ψ) '' (t : Set (GF K n)) := fun k hk => by
    obtain ⟨p1, p2, p3⟩ := components_mem_of_mem_maximalCompact hk
    obtain ⟨c, hc, hu⟩ := Set.mem_iUnion₂.1 (ht p3)
    have e : k = ((1, c) : G K n) * ((1, c⁻¹ * k.2) : G K n) * jR w (k.1.1 w) := by
      refine Prod.ext (Prod.ext (funext fun w' => ?_) (funext fun w' => (hw.2.false w').elim)) ?_
      · rw [hw.1 w']; simp [jR]
      · simp [jR]
    refine ⟨c, hc, ?_⟩
    show SymplecticTransfer.rt ((1, c) : G K n) ψ = SymplecticTransfer.rt k ψ
    rw [e, rightTranslate_mul₃, rightTranslate_mul₃, h1 _ (p1 w), h2 _ hu]
  have := FiniteDimensional.span_of_finite ℂ (t.finite_toSet.image (fun c : GF K n => SymplecticTransfer.rt (((1, c)) : G K n) ψ))
  exact Submodule.finiteDimensional_of_le (Submodule.span_mono (by rintro _ ⟨k, hk, rfl⟩; exact key k hk))
end DedekindConjecture.typ
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate SimpleTraceFormula
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ finitePlaceEmbeddingGL jR Cusp scA aI UnitaryMaximalCompact)
open SimpleTraceFormula (cp SimpleSupercuspidalType IsLocallyConstantCompactSupport₂ SmI Gam AdelicUnipotentRadicals Triv CuspFn AutomorphicKernel cv adj Op LC IsTwoSidedHaarMeasure LG)
open LocalHarmonicAnalysis (fwd cuspidalL2Space_closed_invariant C2S)
open EisensteinContinuation.N (jH hilbertEmbedding_injective π0_j rtL π0)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture.typ
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem supercuspidal_loc_of_simple_type_vector (sf : SimpleTraceFormula.Soft K n) (hn : 0 < n) {c : ℝ} (hc : 0 < c) [LG (GA K (Fin n))] [Countable (Gam K n c)]
    (μ : Measure (GA K (Fin n))) [IsTwoSidedHaarMeasure μ] {D : Set (GA K (Fin n))} (hD : IsFundamentalDomain (Gam K n c) D μ)
    (π : Cusp K (Fin n)) (tr : Triv c π) (v : Pl K) (t : SimpleSupercuspidalType v n) {ψ : GA K (Fin n) → ℂ} (hψ : ψ ∈ π.1) (h0 : ψ ≠ 0)
    (hχ : ∀ j ∈ t.J, SymplecticTransfer.rt (finitePlaceEmbeddingGL v j) ψ = t.χ j • ψ) : AutomorphicRepresentationsGL.SCusp (π.loc v) := by
  have := sf.lgI
  have := sf.lgF
  have lv := sf.hasCompactOpenSubgroupBasis_local v
  have lS := sf.lgS {v}
  have b := SimpleTraceFormula.cuspidalSpectrumComparison_of_adelicGroupProperties SimpleTraceFormula.soft (SimpleTraceFormula.smoothedCuspFormsBounded_of_adelicGroupProperties SimpleTraceFormula.soft) K n c μ D hD hn hc
  obtain ⟨il, φ, φ0, iφ, it⟩ := b.2.2.2.2.2.2.1 π tr v
  have hZ : (LC (AdelicUnipotentRadicals K n) hD).IrrSub (fwd (cuspidalL2Space_closed_invariant hD) π.1) := (b.2.2.1 _).2 ⟨π, tr, rfl⟩
  have hσ := ((b.1 π.1).2 ⟨π, rfl, tr⟩).1
  obtain ⟨E, e1, e2, e3, e4⟩ := SimpleTraceFormula.Glob.ex_E sf v
  have j2 : ∀ g, SimpleTraceFormula.TensorTestFunction.j2 E g = finitePlaceEmbeddingGL v g := fun g => by
    show E.symm (1, g) = _
    rw [e4]; exact one_mul _
  obtain ⟨μv, uμv⟩ : ∃ μv : Measure (GLv (Fin n) v), IsTwoSidedHaarMeasure μv := ⟨Measure.haar, sf.localHaarTwoSided v _ inferInstance⟩
  have St := (SimpleTraceFormula.simpleSupercuspidal_types K v n μv hn).2 t
  have lh : IsLocallyConstantCompactSupport₂ (t.f 0) := (St.2.1 0).1
  have F := ((SimpleTraceFormula.fac SimpleTraceFormula.traceCalculus_holds) _ _ _ μv (SimpleTraceFormula.TensorTestFunction.j1 E) (SimpleTraceFormula.TensorTestFunction.j2 E) (SimpleTraceFormula.TensorTestFunction.generates_factorInclusions E) SimpleTraceFormula.lGrp_GLv (LC (AdelicUnipotentRadicals K n) hD) _ hZ
    (π.loc v) φ il.1 (SimpleTraceFormula.adm_gl il.1) φ0 iφ (fun g y => by rw [j2]; exact it g y)).2.1 (t.f 0) lh
  rcases (St.2.2 (π.loc v) il.1).1 with ⟨l, hl⟩ | z
  · exact SimpleTraceFormula.SimpleSupercuspidalType.supercuspidal_of_contains_simple_type t il.1.2 hl
  exfalso
  let f : C2S (Gam K n c) μ D (AdelicUnipotentRadicals K n) := ⟨ψ, hσ.1 hψ⟩
  have um : jH (cuspidalL2Space_closed_invariant hD) f ∈ fwd (cuspidalL2Space_closed_invariant hD) π.1 := Submodule.le_topologicalClosure _ ⟨f, hψ, rfl⟩
  have u0 : jH (cuspidalL2Space_closed_invariant hD) f ≠ 0 := fun e =>
    h0 (congrArg Subtype.val (hilbertEmbedding_injective (cuspidalL2Space_closed_invariant hD) hD (e.trans (map_zero _).symm)))
  have hρ : ∀ x ∈ t.J, (LC (AdelicUnipotentRadicals K n) hD).ρ (finitePlaceEmbeddingGL v x) (jH (cuspidalL2Space_closed_invariant hD) f) = t.χ x • jH (cuspidalL2Space_closed_invariant hD) f :=
    fun x hx => by
    show π0 _ (finitePlaceEmbeddingGL v x) (jH _ f) = _
    rw [π0_j _ hD, ← map_smul]
    congr 1
    exact Subtype.ext (hχ x hx)
  have n1 : ∀ x ∈ t.J, conj (t.χ x) * t.χ x = 1 := fun x hx => by
    have h := LinearIsometryEquiv.norm_map ((LC (AdelicUnipotentRadicals K n) hD).ρ (finitePlaceEmbeddingGL v x)) (jH (cuspidalL2Space_closed_invariant hD) f)
    rw [hρ x hx, norm_smul] at h
    have h1 : ‖t.χ x‖ = 1 := mul_right_cancel₀ (norm_ne_zero_iff.2 u0) (h.trans (one_mul _).symm)
    rw [Complex.conj_mul', h1]; simp
  have : SecondCountableTopology (GLv (Fin n) v) := lv.toSecondCountableTopology
  have : LocallyCompactSpace (GLv (Fin n) v) := lv.toLocallyCompactSpace
  have : T2Space (GLv (Fin n) v) := lv.toT2Space
  have : BorelSpace (GLv (Fin n) v) := lv.toBorelSpace
  have : IsTopologicalGroup (GLv (Fin n) v) := lv.toIsTopologicalGroup
  have ih : Integrable (t.f 0) μv := lh.1.continuous.integrable_of_hasCompactSupport lh.2
  have o := F.1 (z 0) _ um
  rw [SimpleTraceFormula.SimpleTraceFormulaKernel.Op_eq _ ih] at o
  have e : (fun x => t.f 0 x • ((LC (AdelicUnipotentRadicals K n) hD).comp (SimpleTraceFormula.TensorTestFunction.j2 E) (SimpleTraceFormula.TensorTestFunction.generates_factorInclusions E).c2).ρ x (jH (cuspidalL2Space_closed_invariant hD) f)) =
      (t.J : Set (GLv (Fin n) v)).indicator (fun _ => jH (cuspidalL2Space_closed_invariant hD) f) := funext fun x => by
    by_cases hx : x ∈ t.J
    · rw [Set.indicator_of_mem hx]
      show t.f 0 x • (LC (AdelicUnipotentRadicals K n) hD).ρ (SimpleTraceFormula.TensorTestFunction.j2 E x) (jH (cuspidalL2Space_closed_invariant hD) f) = _
      rw [j2, hρ x hx, smul_smul]
      simp only [SimpleSupercuspidalType.f, zpow_zero, inv_one, one_mul, if_pos hx]
      rw [n1 x hx, one_smul]
    · rw [Set.indicator_of_notMem hx]
      simp only [SimpleSupercuspidalType.f, zpow_zero, inv_one, one_mul, if_neg hx, zero_smul]
  rw [e, integral_indicator_const _ t.op.measurableSet] at o
  have pos : μv.real t.J ≠ 0 :=
    ENNReal.toReal_ne_zero.2 ⟨(t.op.measure_pos μv ⟨1, one_mem _⟩).ne', t.cpt.measure_lt_top.ne⟩
  exact u0 ((smul_eq_zero.1 o).resolve_left pos)
end DedekindConjecture.typ
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate SimpleTraceFormula
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ finitePlaceEmbeddingGL jR Cusp scA aI UnitaryMaximalCompact)
open SimpleTraceFormula (cp SimpleSupercuspidalType IsLocallyConstantCompactSupport₂ SmI Gam AdelicUnipotentRadicals Triv IsTwoSidedHaarMeasure LG)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture
open typ in
theorem typ : OccurringRepresentations := by
  intro K _ _ n μ π w v t α A hn hw hμ tr0 sα lA hα hA ⟨φ, hφ, ne⟩
  have sf := SimpleTraceFormula.soft K n
  have := sf.lgA
  have := sf.lgI
  have := sf.lgF
  have uμ : IsTwoSidedHaarMeasure μ := sf.uhA μ hμ
  obtain ⟨c, hc, tr⟩ := ex_triv π tr0
  have := sf.cnt c
  obtain ⟨⟨D, hD⟩, -⟩ := sf.fd hn c hc μ hμ
  have b := SimpleTraceFormula.cuspidalSpectrumComparison_of_adelicGroupProperties SimpleTraceFormula.soft (SimpleTraceFormula.smoothedCuspFormsBounded_of_adelicGroupProperties SimpleTraceFormula.soft) K n c μ D hD hn hc
  have hσ := ((b.1 π.1).2 ⟨π, rfl, tr⟩).1
  let e0 : GA K (Fin n) ≃ₜ* SimpleTraceFormula.ArchimedeanGL₄ K n × SimpleTraceFormula.GF K n := ContinuousMulEquiv.refl _
  have ca : Continuous (tf α A) := SimpleTraceFormula.TensorTestFunction.continuous_tensorTestFunction e0 (sf.smoothInverse α sα).1 lA.1.continuous
  have sa : HasCompactSupport (tf α A) := SimpleTraceFormula.TensorTestFunction.hasCompactSupport_tensorTestFunction e0 sα.1 lA.2
  obtain ⟨ψ, m, ψ0, hψ⟩ := ex_psi hD hσ ca sa hφ ne
  obtain ⟨μF, uF⟩ : ∃ m : Measure (SimpleTraceFormula.GF K n), IsTwoSidedHaarMeasure m := ⟨Measure.haar, sf.uhF _ inferInstance⟩
  obtain ⟨U, oU, -, biU⟩ := (SimpleTraceFormula.operatorDatum _ μF sf.tdF).1 A lA
  have kf : ∀ k ∈ UnitaryMaximalCompact ℝ (Fin n), SymplecticTransfer.rt (jR w k) ψ = ψ := fun k hk => by
    rw [hψ _ 1 fun x => ?_, map_one, one_smul]
    show α (x.1 * (jR w k).1) * A (x.2 * 1) = _
    rw [hα k hk, mul_one, one_mul]; rfl
  refine ⟨supercuspidal_loc_of_simple_type_vector sf hn hc μ hD π tr v t m ψ0 fun j hj => ?_,
    ψ, ⟨m, fin_of sf hw oU kf fun u hu => ?_⟩, ψ0, kf⟩
  · rw [hψ (finitePlaceEmbeddingGL v j) (conj (t.χ j)) fun x => ?_, Complex.conj_conj]
    show α (x.1 * 1) * A (x.2 * (finitePlaceEmbeddingGL v j).2) = _
    rw [mul_one, hA j hj]; simp only [tf]; ring
  · rw [hψ _ 1 fun x => ?_, map_one, one_smul]
    show α (x.1 * 1) * A (x.2 * u) = _
    rw [mul_one, (biU u hu x.2).2, one_mul]; rfl
end DedekindConjecture
end
end
