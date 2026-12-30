import Gln.Functoriality.SmallRank.TraceFormula.UnitaryLatticeDatum.Abstract
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryWhittakerModels.ArchimedeanWhittakerComponent
import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.LocalEmbeddings
section
open scoped NumberField Matrix Topology Classical ENNReal NNReal
open NumberField MeasureTheory Matrix
open UnitaryLift (V OddUnitaryIndex OddFormMatrix ixE)
open LocalHarmonicAnalysis SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.LatticeDatumSpectrum
section split
variable {H G F : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H] [Group G] [TopologicalSpace G]
  [MeasurableSpace G] [LG G] [Group F] [TopologicalSpace F] [MeasurableSpace F] [LG F]
theorem unimodularHaar_map_equiv {G' : Type} [Group G'] [TopologicalSpace G'] [MeasurableSpace G'] [LG G'] (e : H ≃ₜ* G')
    (μ : Measure H) [IsTwoSidedHaarMeasure μ] : IsTwoSidedHaarMeasure (μ.map e) := by
  have me : Measurable e := e.continuous.measurable
  have h1 : (μ.map e).IsHaarMeasure := e.isHaarMeasure_map μ
  have h2 : (μ.map e).IsMulRightInvariant := ⟨fun g => by
    rw [Measure.map_map (measurable_mul_const g) me,
      show (· * g) ∘ (e : H → G') = e ∘ (· * e.symm g) from funext fun x => by simp,
      ← Measure.map_map me (measurable_mul_const _), map_mul_right_eq_self]⟩
  have h3 : (μ.map e).IsInvInvariant := ⟨by
    rw [Measure.inv_def, Measure.map_map measurable_inv me,
      show (·⁻¹) ∘ (e : H → G') = e ∘ (·⁻¹) from funext fun x => by simp,
      ← Measure.map_map me measurable_inv, ← Measure.inv_def, Measure.inv_eq_self]⟩
  exact { toIsHaarMeasure := h1, toIsMulRightInvariant := h2, toIsInvInvariant := h3 }
instance lgP : LG (G × F) := {}
theorem ex_pos (X : Type) [Group X] [TopologicalSpace X] [MeasurableSpace X] [LG X] (μ : Measure X) [μ.IsHaarMeasure] :
    ∃ K : Set X, MeasurableSet K ∧ μ K ≠ 0 ∧ μ K ≠ ⊤ := by
  obtain ⟨K, hK, hn⟩ := exists_compact_mem_nhds (1 : X)
  obtain ⟨U, hU, Uo, h1⟩ := mem_nhds_iff.1 hn
  refine ⟨U, Uo.measurableSet, (Uo.measure_pos μ ⟨1, h1⟩).ne', ?_⟩
  exact ((measure_mono hU).trans_lt hK.measure_lt_top).ne
theorem left_inv {μG : Measure G} {μF : Measure F} [μG.IsHaarMeasure] [μF.IsHaarMeasure]
    (h : (μG.prod μF).IsMulRightInvariant) : μG.IsMulRightInvariant := ⟨fun a => by
  obtain ⟨K, Km, K0, K1⟩ := ex_pos F μF
  refine Measure.ext fun S Sm => ?_
  rw [Measure.map_apply (measurable_mul_const a) Sm]
  have e := measure_preimage_mul_right (μG.prod μF) (a, (1 : F)) (S ×ˢ K)
  have e2 : (fun x : G × F => x * (a, (1 : F))) ⁻¹' (S ×ˢ K) = ((· * a) ⁻¹' S) ×ˢ K := by
    ext x; simp
  rw [e2, Measure.prod_prod, Measure.prod_prod] at e
  exact (ENNReal.mul_left_inj K0 K1).1 e⟩
theorem right_inv' {μG : Measure G} {μF : Measure F} [μG.IsHaarMeasure] [μF.IsHaarMeasure]
    (h : (μG.prod μF).IsMulRightInvariant) : μF.IsMulRightInvariant := ⟨fun a => by
  obtain ⟨K, Km, K0, K1⟩ := ex_pos G μG
  refine Measure.ext fun S Sm => ?_
  rw [Measure.map_apply (measurable_mul_const a) Sm]
  have e := measure_preimage_mul_right (μG.prod μF) ((1 : G), a) (K ×ˢ S)
  have e2 : (fun x : G × F => x * ((1 : G), a)) ⁻¹' (K ×ˢ S) = K ×ˢ ((· * a) ⁻¹' S) := by
    ext x; simp
  rw [e2, Measure.prod_prod, Measure.prod_prod] at e
  exact (ENNReal.mul_right_inj K0 K1).1 e⟩
theorem unimodularHaar_of_isMulRightInvariant {X : Type} [Group X] [TopologicalSpace X] [MeasurableSpace X] [LG X] (μ : Measure X) [μ.IsHaarMeasure]
    [μ.IsMulRightInvariant] : IsTwoSidedHaarMeasure μ :=
  { toIsHaarMeasure := inferInstance, toIsMulRightInvariant := inferInstance, toIsInvInvariant := SymplecticTransfer.haar_inv_of_right μ }
theorem split_meas (e : H ≃ₜ* G × F) (μ : Measure H) [IsTwoSidedHaarMeasure μ] :
    ∃ (μG : Measure G) (μF : Measure F), IsTwoSidedHaarMeasure μG ∧ IsTwoSidedHaarMeasure μF ∧ μ.map e = μG.prod μF := by
  have : IsTwoSidedHaarMeasure (μ.map e) := unimodularHaar_map_equiv e μ
  let μ0 : Measure G := Measure.haar
  let μ1 : Measure F := Measure.haar
  obtain ⟨r, r0, hr⟩ := UnitaryTraceIdentity.haar_eq (μ.map e) (μ0.prod μ1)
  have rr : ((r⁻¹ : ℝ≥0) : ℝ≥0∞) * (r : ℝ≥0∞) = 1 := by
    rw [← ENNReal.coe_mul, inv_mul_cancel₀ r0]; rfl
  have hm : μ.map e = (((r⁻¹ : ℝ≥0) : ℝ≥0∞) • μ0).prod μ1 := by
    rw [Measure.prod_smul_left, hr, smul_smul, rr, one_smul]
  have hG : (((r⁻¹ : ℝ≥0) : ℝ≥0∞) • μ0).IsHaarMeasure := Measure.IsHaarMeasure.smul _ (by simpa using r0) (by simp)
  have hR : ((((r⁻¹ : ℝ≥0) : ℝ≥0∞) • μ0).prod μ1).IsMulRightInvariant := hm ▸ inferInstance
  have a1 := left_inv hR
  have a2 := right_inv' hR
  exact ⟨_, μ1, unimodularHaar_of_isMulRightInvariant _, unimodularHaar_of_isMulRightInvariant _, hm⟩
end split
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
section lat
open UnitaryWhittaker UnitaryLift EisensteinContinuation.N
instance locallyCompactGroup_adelicUnitary : LG (UnitaryLift.AdelicOddUnitary E n) := {}
variable (m : UnitaryLift.BorelRadicalQuotientMeasure E n) (hM : UnitaryWhittaker.StMeas (UnitaryWhittaker.unitaryDatumG E n)) (hDc : UnitaryWhittaker.StDec (UnitaryWhittaker.unitaryDatumG E n))
include hM in
theorem rinv : m.μ.IsMulRightInvariant := (hM.2.2.2.1 m.μ m.haar).1
include hM in
theorem measure_isUnimodularHaar : IsTwoSidedHaarMeasure m.μ := by
  have := m.haar
  have := rinv m hM
  exact unimodularHaar_of_isMulRightInvariant m.μ
include hM in
theorem Γfin : ∀ K : Set (UnitaryLift.AdelicOddUnitary E n), IsCompact K → (K ∩ (ΓG E n : Set (UnitaryLift.AdelicOddUnitary E n))).Finite := by
  rw [Pl.ΓG_eq]; exact hM.2.2.1
include hM in
theorem measure_fundamentalDomain_lt_top : m.μ m.D < ⊤ := (hM.2.2.2.1 m.μ m.haar).2.2 m.D (by rw [← Pl.ΓG_eq]; exact m.fd)
include hDc in
theorem smoother : LocalHarmonicAnalysis.Smoother (ΓG E n) (𝒩G E n) m.μ m.D := by
  have := ((hDc m.μ m.haar).2.2.2 m.D (by rw [← Pl.ΓG_eq]; exact m.fd)).1
  rwa [← Pl.ΓG_eq, ← Pl.𝒩G_eq] at this
theorem closedN : ∀ U ∈ 𝒩G E n, IsClosed (U : Set (UnitaryLift.AdelicOddUnitary E n)) := by
  rw [Pl.𝒩G_eq]
  rintro _ ⟨j, -, -, rfl⟩
  exact UnitaryLift.isClosed_unitaryUnipotentRadical _
end lat
variable {A : Arc (E := E) (MatrixAlgebraWithInvolution₂ n E) (2 * n + 1)} (c : A.I → GL (Fin (2 * n + 1)) ℂ)
  (hc : ∀ i, (c i).valᴴ * (c i).val = 1) (hS : ∀ i, A.S i = (c i).val * MatrixAlgebraFrames.Rx n ℂ (OddFormMatrix n ℂ) * ((c i)⁻¹).val)
def eU : UnitaryLift.AdelicOddUnitary E n ≃ₜ* A.ArchimedeanUnitaryProduct × FiniteAdelicUnitaryGroup₃ E (MatrixAlgebraWithInvolution₂ n E) := (AdelicUnitarySplitting.eS E n).trans (AdelicUnitarySplitting.pc (archimedeanProductEquiv c hc hS) (ContinuousMulEquiv.refl _))
theorem eU_fst_apply (x : UnitaryLift.AdelicOddUnitary E n) (i : A.I) : (eU c hc hS x).1 i = cM (hc i) (hS i) (UnitaryLift.archimedeanProjection (UnitaryCoefficientWeight.pl (A.φ i)) x) := by
  show cM (hc i) (hS i) ((AdelicUnitarySplitting.eS E n x).1 (UnitaryCoefficientWeight.pl (A.φ i))) = _
  rw [AdelicUnitarySplitting.eS_fst_eq_pC]
theorem eU_snd_eq_eS_snd (x : UnitaryLift.AdelicOddUnitary E n) : (eU c hc hS x).2 = (AdelicUnitarySplitting.eS E n x).2 := rfl
variable [LG A.ArchimedeanUnitaryProduct] [LG (FiniteAdelicUnitaryGroup₃ E (MatrixAlgebraWithInvolution₂ n E))] (m : UnitaryLift.BorelRadicalQuotientMeasure E n) (hM : UnitaryWhittaker.StMeas (UnitaryWhittaker.unitaryDatumG E n)) (hDc : UnitaryWhittaker.StDec (UnitaryWhittaker.unitaryDatumG E n))
def gU : Glob A.ArchimedeanUnitaryProduct (FiniteAdelicUnitaryGroup₃ E (MatrixAlgebraWithInvolution₂ n E)) :=
  have uh := measure_isUnimodularHaar m hM
  have sp := split_meas (eU c hc hS) m.μ
  { H := UnitaryLift.AdelicOddUnitary E n
    Γ := UnitaryLift.ΓG E n
    μ := m.μ
    D := m.D
    𝒩 := UnitaryLift.𝒩G E n
    hD := m.fd
    vol := measure_fundamentalDomain_lt_top m hM
    disc := Γfin hM
    closed := closedN
    e := eU c hc hS
    μG := sp.choose
    μf := sp.choose_spec.choose
    hG := sp.choose_spec.choose_spec.1
    hf := sp.choose_spec.choose_spec.2.1
    prod := sp.choose_spec.choose_spec.2.2
    θ := ContinuousMulEquiv.refl _
    aut := ⟨Measure.map_id, fun _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩
    θθ := fun _ => rfl
    compactApproximateIdentity₂ := LocalHarmonicAnalysis.compactApproximateIdentity_of_smoother _ m.fd (Γfin hM) (measure_fundamentalDomain_lt_top m hM) (smoother m hDc) }
end UnitaryBaseChange.LatticeDatumSpectrum
end
end
section
open scoped NumberField Matrix Topology Classical TensorProduct
open NumberField MeasureTheory Matrix
open UnitaryLift (V OddUnitaryIndex OddFormMatrix ixE)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct φK)
open LocalHarmonicAnalysis SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.LatticeDatumSpectrum
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem mem_unitarySubgroupOfUnits_iff (b : (MatrixAlgebraWithInvolution₂ n E)ˣ) : b ∈ UnitarySubgroupOfUnits (MatrixAlgebraWithInvolution₂ n E) ↔ (show GL (OddUnitaryIndex n) E from b) ∈ UnitaryLift.UG (OddFormMatrix n E) := by
  have hS : OddFormMatrix n E * OddFormMatrix n E = 1 := UnitaryLift.oddFormMatrix_mul_self
  set M : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) E := b.val with hM
  have e : b ∈ UnitarySubgroupOfUnits (MatrixAlgebraWithInvolution₂ n E) ↔ OddFormMatrix n E * Mᴴ * OddFormMatrix n E * M = 1 :=
    ⟨fun h => by have := congrArg Units.val (show star b * b = 1 from h); exact this,
      fun h => show star b * b = 1 from Units.ext h⟩
  rw [e]
  show _ ↔ M * OddFormMatrix n E * Mᴴ = OddFormMatrix n E
  constructor
  · intro h
    have h' := mul_eq_one_comm.1 h
    calc M * OddFormMatrix n E * Mᴴ = M * (OddFormMatrix n E * Mᴴ * OddFormMatrix n E) * OddFormMatrix n E := by
          simp only [Matrix.mul_assoc, hS, Matrix.mul_one]
      _ = OddFormMatrix n E := by rw [h', Matrix.one_mul]
  · intro h
    refine mul_eq_one_comm.1 ?_
    calc M * (OddFormMatrix n E * Mᴴ * OddFormMatrix n E) = (M * OddFormMatrix n E * Mᴴ) * OddFormMatrix n E := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h, hS]
def toG (b : UnitarySubgroupOfUnits (MatrixAlgebraWithInvolution₂ n E)) : UnitaryLift.GG n E := ⟨(b.1 : GL (OddUnitaryIndex n) E), (mem_unitarySubgroupOfUnits_iff _).1 b.2⟩
def ofG (b : UnitaryLift.GG n E) : UnitarySubgroupOfUnits (MatrixAlgebraWithInvolution₂ n E) := ⟨(b.1 : (MatrixAlgebraWithInvolution₂ n E)ˣ), (mem_unitarySubgroupOfUnits_iff _).2 b.2⟩
theorem adelicSplitting_rational_snd (b : UnitarySubgroupOfUnits (MatrixAlgebraWithInvolution₂ n E)) (b' : UnitaryLift.GG n E) (h : b'.1.val = b.1.val) : (AdelicUnitarySplitting.eS E n (UnitaryLift.rationalPointsToAdelic₂ b')).2 = rationalUnitaryInclusion b := by
  refine Subtype.ext ((AdelicUnitarySplitting.hM E n).injective ?_)
  rw [AdelicUnitarySplitting.hM_eS_snd_eq_fS]
  refine Units.ext ?_
  rw [AdelicUnitarySplitting.fS_val, AdelicUnitarySplitting.finiteAdelicMatrixHom_val]
  show _ = MatrixAlgebraFrames.TensorMatrixAlgEquiv₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) ((1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ⊗ₜ b.1.val)
  rw [MatrixAlgebraFrames.tensorMatrixAlgEquiv_tmul₂, one_smul, ← h]
  rfl
variable {A : Arc (E := E) (MatrixAlgebraWithInvolution₂ n E) (2 * n + 1)} {Z : Fr E n (MatrixAlgebraWithInvolution₂ n E)} (q : MatFr A Z)
  (hc : ∀ i, (q.gi i).valᴴ * (q.gi i).val = 1)
  (hS : ∀ i, A.S i = (q.gi i).val * MatrixAlgebraFrames.Rx n ℂ (OddFormMatrix n ℂ) * ((q.gi i)⁻¹).val)
  (hα : ∀ b, q.α b = Matrix.reindex (ixE n) (ixE n) b) (hφ : ∀ i, A.φ i = AutomorphicRepresentationsGL.coE (UnitaryCoefficientWeight.pl (A.φ i)))
include hα hφ
theorem unitarySplitting_rational_fst (b : UnitaryLift.GG n E) (i : A.I) : ((eU q.gi hc hS (UnitaryLift.rationalPointsToAdelic₂ b)).1 i).1 = A.gl i (ofG b).1 := by
  refine Units.ext ?_
  rw [eU_fst_apply]
  have e : A.ψ i (ofG b).1.val = _ := q.arc i (ofG b).1.val
  have e2 : (A.gl i (ofG b).1).val = A.ψ i (ofG b).1.val := rfl
  rw [e2, e, hα]
  show (q.gi i).val * MatrixAlgebraFrames.Rx n ℂ (UnitaryLift.archimedeanProjection (UnitaryCoefficientWeight.pl (A.φ i)) (UnitaryLift.rationalPointsToAdelic₂ b)).1.val * ((q.gi i)⁻¹).val = _
  congr 2
  conv_rhs => rw [hφ i]
  ext a c
  rfl
theorem mem_aux (x : UnitaryLift.AdelicOddUnitary E n) : x ∈ UnitaryLift.ΓG E n ↔ ∃ b : UnitarySubgroupOfUnits (MatrixAlgebraWithInvolution₂ n E),
    (∀ i, ((eU q.gi hc hS x).1 i).1 = A.gl i b.1) ∧ (eU q.gi hc hS x).2 = rationalUnitaryInclusion b := by
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨ofG b, fun i => unitarySplitting_rational_fst q hc hS hα hφ b i, adelicSplitting_rational_snd _ _ rfl⟩
  · rintro ⟨b, h1, h2⟩
    refine ⟨toG b, (eU q.gi hc hS).injective (Prod.ext (funext fun i => Subtype.ext ?_) ?_)⟩
    · exact (unitarySplitting_rational_fst q hc hS hα hφ (toG b) i).trans (h1 i).symm
    · exact (adelicSplitting_rational_snd b (toG b) rfl).trans h2.symm
variable [LG A.ArchimedeanUnitaryProduct] [LG (FiniteAdelicUnitaryGroup₃ E (MatrixAlgebraWithInvolution₂ n E))] (m : UnitaryLift.BorelRadicalQuotientMeasure E n) (hM : UnitaryWhittaker.StMeas (UnitaryWhittaker.unitaryDatumG E n)) (hDc : UnitaryWhittaker.StDec (UnitaryWhittaker.unitaryDatumG E n))
  {A' ι κ δ : Type} [NormedRing A'] [NormedAlgebra ℝ A'] [FiniteDimensional ℝ A'] [Fintype ι] [LinearOrder ι]
  [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ] {S : Sym A.ArchimedeanUnitaryProduct A' ι κ} {w : S.CoefficientSystem δ} (l : AlgebraicWeight A)
theorem unitaryTraceSetup_of_symmetricSpaceAlgebraic (h : UnitarySymmetricSpaceAlgebraic A.sg l.ξ S w) : UnitarySetting A (gU q.gi hc hS m hM hDc) S w fun i x => (l.ξ i x).trace where
  mem x := mem_aux q hc hS hα hφ x
  th := ⟨fun x => Prod.ext ((show ∀ y : A.ArchimedeanUnitaryProduct, y = 1 * S.θ y * 1⁻¹ from fun y => by
      have e : S.θ y = y := h.θ y
      rw [e]; simp) _) rfl, S.K.one_mem, one_mul 1⟩
  K := h.K
  θ := h.θ
  ell := h.ell
  cls i x y := by rw [map_mul, map_mul, Matrix.trace_mul_comm]
  tr := h.tr
end UnitaryBaseChange.LatticeDatumSpectrum
end
end
section
open scoped Topology Classical InnerProductSpace
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula SymplecticTransfer EisensteinContinuation.N
open ContinuousLinearMap (adjoint)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.LatticeDatumSpectrum
section hs
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
  {𝒩 : Set (Subgroup H)} {σ : Submodule ℂ (H → ℂ)} (hσ : ClosedInv Γ 𝒩 μ D σ) (hD : IsFundamentalDomain Γ D μ)
def up (φ : σ) : C2S Γ μ D 𝒩 := ⟨φ.1, hσ.1 φ.2⟩
theorem range_le : (LinearMap.range (closedInvariantToLp hσ) : Set (Lp ℂ 2 (μ.restrict D))) ⊆ LinearMap.range (closedInvariantToLp (cuspidalL2Space_closed_invariant (𝒩 := 𝒩) hD)) := by
  rintro _ ⟨φ, rfl⟩; exact ⟨up hσ φ, rfl⟩
def inc : HS hσ →ₗᵢ[ℂ] HS (cuspidalL2Space_closed_invariant (𝒩 := 𝒩) hD) where
  toFun x := ⟨x.1, closure_mono (range_le hσ hD) x.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl
theorem inc_j (φ : σ) : inc hσ hD (jH hσ φ) = jH (cuspidalL2Space_closed_invariant hD) (up hσ φ) := rfl
theorem inc_ρ (g : H) (x : HS hσ) : inc hσ hD (π0 hσ g x) = π0 (cuspidalL2Space_closed_invariant hD) g (inc hσ hD x) := by
  refine (denseRange_jH hσ).induction_on x (isClosed_eq ((inc hσ hD).continuous.comp (by fun_prop))
    ((π0 (cuspidalL2Space_closed_invariant hD) g).continuous.comp (inc hσ hD).continuous)) fun φ => ?_
  rw [π0_j hσ hD, inc_j, inc_j, π0_j (cuspidalL2Space_closed_invariant hD) hD]
  rfl
theorem inc_mem (x : HS hσ) : inc hσ hD x ∈ fwd (cuspidalL2Space_closed_invariant (𝒩 := 𝒩) hD) σ := by
  refine (denseRange_jH hσ).induction_on x (((Submodule.isClosed_topologicalClosure _).preimage (inc hσ hD).continuous)) fun φ => ?_
  exact Submodule.le_topologicalClosure _ ⟨up hσ φ, φ.2, rfl⟩
theorem fwd_range {z} (hz : z ∈ fwd (cuspidalL2Space_closed_invariant (𝒩 := 𝒩) hD) σ) : ∃ x, inc hσ hD x = z := by
  have hcl : IsClosed (LinearMap.range (inc hσ hD).toLinearMap : Set (HS (cuspidalL2Space_closed_invariant (𝒩 := 𝒩) hD))) := by
    rw [LinearMap.coe_range]; exact (inc hσ hD).isometry.isClosedEmbedding.isClosed_range
  have : fwd (cuspidalL2Space_closed_invariant (𝒩 := 𝒩) hD) σ ≤ LinearMap.range (inc hσ hD).toLinearMap :=
    Submodule.topologicalClosure_minimal _ (by
      rintro _ ⟨φ, hφ, rfl⟩
      exact ⟨jH hσ ⟨φ.1, hφ⟩, rfl⟩) hcl
  exact this hz
end hs
section irr
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
  {𝒩 : Set (Subgroup H)} {σ : Submodule ℂ (H → ℂ)}
theorem fwd_irr (hσ : CuspRep Γ 𝒩 μ D σ) (hD : IsFundamentalDomain Γ D μ) (hΓ : ∀ K : Set H, IsCompact K → (K ∩ Γ).Finite) :
    (lTwoClosureRep (cuspidalL2Space_closed_invariant (𝒩 := 𝒩) hD) hD).IrrSub (fwd (cuspidalL2Space_closed_invariant (𝒩 := 𝒩) hD) σ) := by
  set hC := cuspidalL2Space_closed_invariant (𝒩 := 𝒩) hD
  have le : σ ≤ C2S Γ μ D 𝒩 := hσ.1.1
  have bf := back_fwd hC le hσ.1
  have b0 : fwd hC ⊥ = ⊥ := by
    refine eq_bot_iff.2 (Submodule.topologicalClosure_minimal _ ?_ (by simp))
    rintro _ ⟨φ, hφ, rfl⟩
    rw [show φ = 0 from Subtype.ext hφ, map_zero]; exact zero_mem _
  have ci := fwd_ci hC hD hσ.1.2.1
  refine ⟨ci, fun e => hσ.2.1 ?_, fun W le' hW => ?_⟩
  · rw [← bf, e]
    exact eq_bot_iff.2 fun φ hφ => by
      obtain ⟨x, hx, e⟩ := hφ
      have : x = 0 := hilbertEmbedding_injective hC hD (hx.trans (map_zero _).symm)
      rw [← e, this]; exact zero_mem _
  have hb : back hC W ≤ σ := fun φ hφ => by
    have m := back_le hC W hφ
    have h1 := (mem_back hC ⟨φ, m⟩).1 hφ
    have := (mem_back hC ⟨φ, m⟩).2 (le' h1)
    rwa [bf] at this
  have fb := fwd_back hC hD hΓ hW
  rcases hσ.2.2 _ hb (back_closed hC hD hW) with e | e
  · exact .inl (by rw [← fb, e, b0])
  · exact .inr (by rw [← fb, e])
end irr
end UnitaryBaseChange.LatticeDatumSpectrum
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.LatticeDatumSpectrum
open SymplecticTransfer UnitaryLift EisensteinContinuation.N UnitaryWhittaker UnitaryWhittaker.FlathDecomposition
open LocalHarmonicAnalysis (UnitaryContinuousRep ur Fl Gen2 JSp UnitaryMultiplicityRepresentation FlathSmoothTensorDecomposition OpenFixedVectors BoundedIntertwiners)
open LocalHarmonicAnalysis.GlobalFlathSymplectic (Lam Good lam_ap multiplicityRep_apply)
section abs
variable {I : Type} {G : I → Type} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)] [∀ v, IsTopologicalGroup (G v)]
  [∀ v, T2Space (G v)] {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (R : LocalHarmonicAnalysis.RestrictedProductData I G H)
  {Y : Type} [AddCommGroup Y] [Module ℂ Y] {τ : Representation ℂ H Y} {ip : Y →ₗ⋆[ℂ] Y →ₗ[ℂ] ℂ}
theorem abs_map (adm : Admis τ) (irr : Irred τ) (pd : LocalHarmonicAnalysis.PD ip) (inv : ∀ g x y, ip (τ g x) (τ g y) = ip x y)
    {Λ : Y →ₗ[ℂ] ℂ} (h0 : Λ ≠ 0) (v : I) {𝒰 : Submodule ℂ (G v → ℂ)} (hirr : IrrAdmFn 𝒰)
    (hF : ∀ y, AbstractRestrictedProduct.LocalMatrixCoefficientMap τ Λ R v y ∈ 𝒰) (h : IsRightInvariantSpace 𝒰) : ∃ J : 𝒰 →ₗ[ℂ] Y, J ≠ 0 ∧ ∀ (s : G v) y,
      J ((AutomorphicComparison.invariantSubrepresentation 𝒰 h).π s y) = τ (R.emb v s) (J y) := by
  set F := AbstractRestrictedProduct.LocalMatrixCoefficientMap τ Λ R v with hFd
  have eqF : ∀ g y, F (τ (R.emb v g) y) = rt g (F y) := fun g y => funext fun x => by
    show Λ (τ (R.emb v x) (τ (R.emb v g) y)) = Λ (τ (R.emb v (x * g)) y)
    rw [map_mul, map_mul, Module.End.mul_apply]
  obtain ⟨y0, hy0⟩ : ∃ y, Λ y ≠ 0 := by
    by_contra! e; exact h0 (LinearMap.ext e)
  have F0 : F y0 ≠ 0 := fun e => hy0 (by
    have := congrFun e 1
    simpa [hFd, AbstractRestrictedProduct.LocalMatrixCoefficientMap] using this)
  obtain ⟨⟨U, _, _, υ, u1, u2⟩, h2⟩ := LocalHarmonicAnalysis.smoothFlathProperty_holds _ _ _ _ (R.fl2 v) _ τ ip adm irr pd inv
  obtain ⟨ipU, ipH, pk⟩ := h2 U υ u1 u2
  obtain ⟨m', ι, q, -, -, -, -, s⟩ := pk.split {y0}
  obtain ⟨a, ha⟩ : ∃ a, F ∘ₗ (ι a).1 ≠ 0 := by
    by_contra! e
    apply F0
    rw [← s y0 (Finset.mem_singleton_self _), map_sum]
    exact Finset.sum_eq_zero fun a _ => LinearMap.congr_fun (e a) _
  set B := F ∘ₗ (ι a).1 with hB
  have eqB : ∀ g x, B (υ g x) = rt g (B x) := fun g x => by
    show F ((ι a).1 (υ g x)) = _
    rw [(ι a).2]; exact eqF g _
  have inj : Function.Injective B := LinearMap.ker_eq_bot.1 ((u1.2 _ fun g x hx => by
    rw [LinearMap.mem_ker] at hx ⊢; rw [eqB, hx]; rfl).resolve_right fun t => ha (LinearMap.ker_eq_top.1 t))
  have rng : LinearMap.range B = 𝒰 := by
    rcases hirr.2.2.2.1 (LinearMap.range B) (by rintro _ ⟨x, rfl⟩; exact hF _)
      (by rintro g _ ⟨x, rfl⟩; exact ⟨_, eqB g x⟩) with e | e
    · exact absurd (LinearMap.range_eq_bot.1 e) ha
    · exact e
  let L : U ≃ₗ[ℂ] 𝒰 := LinearEquiv.ofBijective (B.codRestrict 𝒰 fun x => hF _)
    ⟨fun x y e => inj (congrArg Subtype.val e), fun y => by
      obtain ⟨x, hx⟩ := (rng ▸ y.2 : y.1 ∈ LinearMap.range B)
      exact ⟨x, Subtype.ext hx⟩⟩
  refine ⟨(ι a).1 ∘ₗ L.symm.toLinearMap, fun e => ?_, fun s y => ?_⟩
  · obtain ⟨x, hx⟩ : ∃ x, B x ≠ 0 := by
      by_contra! e'; exact ha (LinearMap.ext e')
    have := LinearMap.congr_fun e (L x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, LinearMap.zero_apply] at this
    exact hx (by rw [hB, LinearMap.comp_apply, this, map_zero])
  · obtain ⟨x, rfl⟩ := L.surjective y
    have e : (AutomorphicComparison.invariantSubrepresentation 𝒰 h).π s (L x) = L (υ s x) := Subtype.ext (eqB s x).symm
    rw [e]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact (ι a).2 s x
end abs
end UnitaryBaseChange.LatticeDatumSpectrum
namespace UnitaryWhittaker
namespace FlathDecomposition
open SymplecticTransfer UnitaryLift EisensteinContinuation.N
open LocalHarmonicAnalysis (UnitaryContinuousRep ur Fl Gen2 JSp UnitaryMultiplicityRepresentation FlathSmoothTensorDecomposition OpenFixedVectors BoundedIntertwiners)
open LocalHarmonicAnalysis.GlobalFlathSymplectic (Lam Good lam_ap multiplicityRep_apply)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eV eR)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n}
variable [m.μ.IsHaarMeasure] [m.μ.IsMulRightInvariant] {σ : Submodule ℂ (AdelicOddUnitary E n → ℂ)} (H : Hyp ψ m) (hσ : IsCusp m σ)
variable {R : LocalHarmonicAnalysis.RestrictedProductData (V E) (fun v => LocalOddUnitary n v) (FiniteAdelicSubgroup E n)} (hR : ∀ v h, R.ev v h = pV v h.1)
  (hK : ∀ v, R.Kc v 0 = UnitaryLift.OddUnitaryIntegralPoints n v) {E' : URep (ArchimedeanUnitarySubgroup E n)}
  {ip : JSp E' (ur (piS H hσ)) j1 j2 →ₗ⋆[ℂ] JSp E' (ur (piS H hσ)) j1 j2 →ₗ[ℂ] ℂ}
  (P : FlathSmoothTensorDecomposition H.fl.toGen2 (ur (piS H hσ)) E' ip)
include hR hK P in
theorem _root_.UnitaryBaseChange.LatticeDatumSpectrum.loc_map (hg : Generic ψ m σ) {𝒲 : UnitaryLift.WMs E n} (hc : UnitaryLift.IsComp ψ m σ 𝒲) (v : V E) (h : IsRightInvariantSpace (𝒲 v)) :
    ∃ J : 𝒲 v →ₗ[ℂ] JSp E' (ur (piS H hσ)) j1 j2, J ≠ 0 ∧ ∀ (s : LocalOddUnitary n v) y,
      J ((AutomorphicComparison.invariantSubrepresentation (𝒲 v) h).π s y) = UnitaryMultiplicityRepresentation H.fl.toGen2 E' (ur (piS H hσ)) (R.emb v s) (J y) := by
  refine (exU H hσ P hg).elim fun u hu0 => ?_
  have hu := hu0.1
  have h0 := hu0.2
  have hF : ∀ y, AbstractRestrictedProduct.LocalMatrixCoefficientMap (UnitaryMultiplicityRepresentation H.fl.toGen2 E' (ur (piS H hσ))) (Lam j1 j2 (W0 (ψ := ψ) H hσ) u) R v y ∈ 𝒲 v := fun y =>
    AbstractRestrictedProduct.span_emb v (lam_span H hσ hR hK P hu hc y)
  exact UnitaryBaseChange.LatticeDatumSpectrum.abs_map R (τ := UnitaryMultiplicityRepresentation H.fl.toGen2 E' (ur (piS H hσ))) (ip := ip) (Λ := Lam j1 j2 (W0 (ψ := ψ) H hσ) u)
    P.adm P.irr P.pd P.inv h0 v (hc.1 v).1 hF h
end FlathDecomposition
end UnitaryWhittaker
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.LatticeDatumSpectrum
open SymplecticTransfer
section abs
variable {Hh Gf : Type} [Group Hh] [TopologicalSpace Hh] [Group Gf] [TopologicalSpace Gf] (bb : Hh →* Gf)
  (bs : Function.Surjective bb) (bc : Continuous bb) {M : AutomorphicComparison.Rp Gf} {N : Submodule ℂ M.Y} (hN : IsIrreducibleSubrepresentation M N)
def subspacePullbackRep : Representation ℂ Hh N where
  toFun h := (M.π (bb h)).restrict fun y hy => hN.2.1 _ y hy
  map_one' := LinearMap.ext fun y => Subtype.ext (by simp)
  map_mul' a b := LinearMap.ext fun y => Subtype.ext (by simp)
theorem subspacePullbackRep_val (h : Hh) (y : N) : (subspacePullbackRep bb hN h y).1 = M.π (bb h) y.1 := rfl
include bs in
theorem subspacePullbackRep_irreducible : Irred (subspacePullbackRep bb hN) := by
  have : Nontrivial N := Submodule.nontrivial_iff_ne_bot.2 hN.1
  refine ⟨this, fun W hW => ?_⟩
  rcases hN.2.2 (W.map N.subtype) (Submodule.map_subtype_le N W) (fun g y hy => by
      obtain ⟨h, rfl⟩ := bs g
      obtain ⟨y', hy', rfl⟩ := hy
      exact ⟨_, hW h _ hy', rfl⟩) with e | e
  · refine .inl (eq_bot_iff.2 fun y hy => ?_)
    have : y.1 ∈ W.map N.subtype := ⟨y, hy, rfl⟩
    rw [e] at this
    exact (Submodule.mem_bot ℂ).2 (Subtype.ext ((Submodule.mem_bot ℂ).1 this))
  · refine .inr (eq_top_iff.2 fun y _ => ?_)
    have : y.1 ∈ W.map N.subtype := by rw [e]; exact y.2
    obtain ⟨y', hy', e'⟩ := this
    have e2 : y' = y := Subtype.ext e'
    rwa [← e2]
theorem subspacePullbackRep_smooth (hsm : Smooth M.π) (bc : Continuous bb) : Smooth (subspacePullbackRep bb hN) := fun ξ => by
  have e : {h | subspacePullbackRep bb hN h ξ = ξ} = bb ⁻¹' {x | M.π x ξ.1 = ξ.1} := Set.ext fun h =>
    ⟨fun e => congrArg Subtype.val e, fun e => Subtype.ext e⟩
  rw [e]
  exact (hsm ξ.1).preimage bc
include bs bc in
theorem fin_abs {Pi : Type} [AddCommGroup Pi] [Module ℂ Pi] (ρ : Hh → Pi → Pi) {JJ : Type} [AddCommGroup JJ] [Module ℂ JJ]
    (τ : Representation ℂ Hh JJ)
    (iso : ∀ (Y : Type) [AddCommGroup Y] [Module ℂ Y] (τ' : Representation ℂ Hh Y), Smooth τ' → Irred τ' →
      ∀ φ : Y →ₗ[ℂ] Pi, φ ≠ 0 → (∀ h y, φ (τ' h y) = ρ h (φ y)) → LocalHarmonicAnalysis.AreIsomorphicRepresentations τ' τ)
    (hsm : Smooth M.π) (c : N →ₗ[ℂ] Pi) (c0 : c ≠ 0) (hc : ∀ h y, c (subspacePullbackRep bb hN h y) = ρ h (c y)) :
    ∃ e₁ : JJ ≃ₗ[ℂ] N, ∀ h y, e₁ (τ h y) = subspacePullbackRep bb hN h (e₁ y) := by
  obtain ⟨e, he⟩ := iso N (subspacePullbackRep bb hN) (subspacePullbackRep_smooth bb hN hsm bc) (subspacePullbackRep_irreducible bb bs hN) c c0 hc
  refine ⟨e.symm, fun h y => ?_⟩
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [← he, e.symm_apply_apply, e.symm_apply_apply]
end abs
theorem fin_gen {Gf : Type} [Group Gf] [TopologicalSpace Gf] {H G1 G2 : Type} [Group H] [TopologicalSpace H] [Group G1] [TopologicalSpace G1] [Group G2]
    [TopologicalSpace G2] [IsTopologicalGroup G2] {j1 : G1 →* H} {j2 : G2 →* H} {f : LocalHarmonicAnalysis.Gen2 j1 j2} {π : LocalHarmonicAnalysis.UnitaryContinuousRep H}
    {E' : URep G1} {ip} (P : LocalHarmonicAnalysis.FlathSmoothTensorDecomposition f π E' ip) {bb : G2 →* Gf} (bs : Function.Surjective bb) (bc : Continuous bb)
    {M : AutomorphicComparison.Rp Gf} {N : Submodule ℂ M.Y} (hN : IsIrreducibleSubrepresentation M N) (hsm : Smooth M.π)
    (c : N →ₗ[ℂ] π.E) (c0 : c ≠ 0) (hc : ∀ h y, c (subspacePullbackRep bb hN h y) = π.ρ (j2 h) (c y)) :
    ∃ e₁ : LocalHarmonicAnalysis.JSp E' π j1 j2 ≃ₗ[ℂ] N, ∀ h y, e₁ (LocalHarmonicAnalysis.UnitaryMultiplicityRepresentation f E' π h y) = subspacePullbackRep bb hN h (e₁ y) :=
  fin_abs bb bs bc hN (fun h x => π.ρ (j2 h) x) (LocalHarmonicAnalysis.UnitaryMultiplicityRepresentation f E' π) P.iso hsm c c0 hc
end UnitaryBaseChange.LatticeDatumSpectrum
namespace UnitaryWhittaker
namespace FlathDecomposition
open SymplecticTransfer UnitaryLift EisensteinContinuation.N
open LocalHarmonicAnalysis (UnitaryContinuousRep ur Fl Gen2 JSp UnitaryMultiplicityRepresentation FlathSmoothTensorDecomposition OpenFixedVectors BoundedIntertwiners)
open LocalHarmonicAnalysis.GlobalFlathSymplectic (Lam Good lam_ap multiplicityRep_apply)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eV eR)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n}
variable [m.μ.IsHaarMeasure] [m.μ.IsMulRightInvariant] {σ : Submodule ℂ (AdelicOddUnitary E n → ℂ)} (H : Hyp ψ m) (hσ : IsCusp m σ)
variable {R : LocalHarmonicAnalysis.RestrictedProductData (V E) (fun v => LocalOddUnitary n v) (FiniteAdelicSubgroup E n)} (hR : ∀ v h, R.ev v h = pV v h.1)
  (hK : ∀ v, R.Kc v 0 = UnitaryLift.OddUnitaryIntegralPoints n v)
  {Gf : Type} [Group Gf] [TopologicalSpace Gf] (bb : FiniteAdelicSubgroup E n →* Gf) (bs : Function.Surjective bb) (bc : Continuous bb)
  {M : AutomorphicComparison.Rp Gf} {N : Submodule ℂ M.Y} (hN : UnitaryBaseChange.IsIrreducibleSubrepresentation M N)
include hR hK bs bc in
theorem _root_.UnitaryBaseChange.LatticeDatumSpectrum.fin_all (hsm : Smooth M.π) (hg : Generic ψ m σ) {𝒲 : UnitaryLift.WMs E n} (hc : UnitaryLift.IsComp ψ m σ 𝒲)
    (c : N →ₗ[ℂ] (ur (piS H hσ)).E) (c0 : c ≠ 0)
    (hc' : ∀ h y, c (UnitaryBaseChange.LatticeDatumSpectrum.subspacePullbackRep bb hN h y) = (ur (piS H hσ)).ρ (j2 h) (c y)) (v : V E) (h : IsRightInvariantSpace (𝒲 v)) :
    ∃ j : 𝒲 v →ₗ[ℂ] M.Y, j ≠ 0 ∧ (∀ y, j y ∈ N) ∧ ∀ s y, j ((AutomorphicComparison.invariantSubrepresentation (𝒲 v) h).π s y) = M.π (bb (R.emb v s)) (j y) := by
  refine (exR H hσ).1.elim fun E' hE => ?_
  refine ((exR H hσ).2 E' (LocalHarmonicAnalysis.GlobalFlathSymplectic.hom_ne_bot_of_multiplicitySpace_ne_bot hE)).elim fun ip P => ?_
  refine (UnitaryBaseChange.LatticeDatumSpectrum.fin_gen P bs bc hN hsm c c0 hc').elim fun e₁ he => ?_
  refine (UnitaryBaseChange.LatticeDatumSpectrum.loc_map H hσ hR hK P hg hc v h).elim fun J hJ => ?_
  refine ⟨N.subtype ∘ₗ e₁.toLinearMap ∘ₗ J, fun e => hJ.1 (LinearMap.ext fun y => ?_), fun y => (e₁ (J y)).2, fun s y => ?_⟩
  · have : (e₁ (J y)).1 = 0 := LinearMap.congr_fun e y
    exact e₁.injective (Subtype.ext (this.trans (by simp)))
  · exact (congrArg (fun t => (e₁ t).1) (hJ.2 s y)).trans (congrArg Subtype.val (he (R.emb v s) (J y)))
end FlathDecomposition
end UnitaryWhittaker
end
end
section
open scoped NumberField Matrix Topology Classical
open NumberField MeasureTheory Matrix
open UnitaryLift (V OddUnitaryIndex OddFormMatrix ixE Ov Split)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.LatticeDatumSpectrum
open LocalHarmonicAnalysis SimpleTraceFormula
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {A : Arc (E := E) (MatrixAlgebraWithInvolution₂ n E) (2 * n + 1)}
  (c : A.I → GL (Fin (2 * n + 1)) ℂ) (hc : ∀ i, (c i).valᴴ * (c i).val = 1)
  (hS : ∀ i, A.S i = (c i).val * MatrixAlgebraFrames.Rx n ℂ (OddFormMatrix n ℂ) * ((c i)⁻¹).val) [LG A.ArchimedeanUnitaryProduct] [LG (FiniteAdelicUnitaryGroup₃ E (MatrixAlgebraWithInvolution₂ n E))]
  (m : UnitaryLift.BorelRadicalQuotientMeasure E n) (hM : UnitaryWhittaker.StMeas (UnitaryWhittaker.unitaryDatumG E n)) (hDc : UnitaryWhittaker.StDec (UnitaryWhittaker.unitaryDatumG E n))
def IrreducibleSubspaceOfRep (σ : UnitaryLift.Rep E n) : Submodule ℂ (gU c hc hS m hM hDc).π.E :=
  LocalHarmonicAnalysis.fwd (cuspidalL2Space_closed_invariant (gU c hc hS m hM hDc).hD) σ
end UnitaryBaseChange.LatticeDatumSpectrum
namespace UnitaryBaseChange.LatticeDatumSpectrum
variable (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ)
def finiteAdelicToUnitaryHom : UnitaryLift.FiniteAdelicSubgroup E n →* FiniteAdelicUnitaryGroup₃ E (MatrixAlgebraWithInvolution₂ n E) :=
  (MonoidHom.snd _ _).comp ((AdelicUnitarySplitting.eS E n).toMulEquiv.toMonoidHom.comp (UnitaryLift.FiniteAdelicSubgroup E n).subtype)
end UnitaryBaseChange.LatticeDatumSpectrum
namespace UnitaryBaseChange
open LocalHarmonicAnalysis SimpleTraceFormula LatticeDatumSpectrum
open UnitaryLift (V OddUnitaryIndex OddFormMatrix ixE Ov Split)
def LocalComponentOfMap : Prop := Soft → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ)
  (A : Arc (E := E) (MatrixAlgebraWithInvolution₂ n E) (2 * n + 1)) (Z : Fr E n (MatrixAlgebraWithInvolution₂ n E)) (q : MatFr A Z), UnitaryLift.Unr E → 1 ≤ n →
  (∀ v hv x, (Z.pr v hv x).val.m = (MatrixAlgebraFrames.TensorMatrixAlgEquiv₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x.val).map (UnitaryLift.prf v)) →
  ∀ (R : LocalHarmonicAnalysis.RestrictedProductData (V E) (fun v => UnitaryLift.LocalOddUnitary n v) (UnitaryLift.FiniteAdelicSubgroup E n)), (∀ v h, R.ev v h = UnitaryLift.pV v h.1) →
  ∀ (v : V E) (𝒲 : Submodule ℂ (UnitaryLift.LocalOddUnitary n v → ℂ)) (hI : SymplecticTransfer.IrrAdmFn 𝒲) (M : AutomorphicComparison.Rp (FiniteAdelicUnitaryGroup₃ E (MatrixAlgebraWithInvolution₂ n E))) (N : Submodule ℂ M.Y)
    (j : 𝒲 →ₗ[ℂ] M.Y), j ≠ 0 → (∀ y, j y ∈ N) →
    (∀ s y, j ((AutomorphicComparison.invariantSubrepresentation 𝒲 hI.1).π s y) = M.π (finiteAdelicToUnitaryHom E n (R.emb v s)) (j y)) →
    (Split v → ∀ (w : Ov v) hw, ∃ ρ, UnitaryLift.IsIsomorphicViaPlace w 𝒲 ρ ∧ IsSplitLocalComponent₂ M N w.1 (Z.pull hw ρ)) ∧
    ∀ (hv : ¬ Split v) (h : SymplecticTransfer.IsRightInvariantSpace 𝒲), IsInertLocalComponent Z M N hv (AutomorphicComparison.invariantSubrepresentation 𝒲 h)
def ArchComponentFactors : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (m : UnitaryLift.BorelRadicalQuotientMeasure E n)
  (A : Arc (E := E) (MatrixAlgebraWithInvolution₂ n E) (2 * n + 1)) (c : A.I → GL (Fin (2 * n + 1)) ℂ) (hc : ∀ i, (c i).valᴴ * (c i).val = 1)
  (hS : ∀ i, A.S i = (c i).val * MatrixAlgebraFrames.Rx n ℂ (OddFormMatrix n ℂ) * ((c i)⁻¹).val) [LG A.ArchimedeanUnitaryProduct] [LG (FiniteAdelicUnitaryGroup₃ E (MatrixAlgebraWithInvolution₂ n E))]
  (hM : UnitaryWhittaker.StMeas (UnitaryWhittaker.unitaryDatumG E n)) (hDc : UnitaryWhittaker.StDec (UnitaryWhittaker.unitaryDatumG E n)), HasCompactOpenSubgroupBasis (FiniteAdelicUnitaryGroup₃ E (MatrixAlgebraWithInvolution₂ n E)) → UnitaryLift.Unr E → 1 ≤ n →
  (∀ i, A.φ i = AutomorphicRepresentationsGL.coE (UnitaryCoefficientWeight.pl (A.φ i))) →
  ∀ (κ : ℝ) (ψ : UnitaryLift.UnramifiedTraceCharacter E) (σ0 : UnitaryLift.Sigma0 ψ n κ) σ 𝒲 z, UnitaryLift.InT m σ0 σ 𝒲 z →
  ∀ X, IsIrreducibleUnitaryRep X → IsArchComponent (gU c hc hS m hM hDc) X (IrreducibleSubspaceOfRep c hc hS m hM hDc σ) → ∀ j Y, IsIrreducibleUnitaryRep Y → IsIsotypicOnFactor X j Y →
    ∀ lam : Fin (2 * n + 1) → ℂ, UnitaryWhittaker.InfChar (σ0.re (UnitaryCoefficientWeight.pl (A.φ j))) (fun t => lam (ixE n t)) → UnitaryWhittaker.InfChar Y lam
end UnitaryBaseChange
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped InnerProductSpace Classical
open ContinuousLinearMap (adjoint)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.LatticeDatumSpectrum
open SymplecticTransfer UnitaryLift EisensteinContinuation.N UnitaryWhittaker
open LocalHarmonicAnalysis SimpleTraceFormula
open UnitaryWhittaker.FlathDecomposition (Hyp piS)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {A : Arc (E := E) (MatrixAlgebraWithInvolution₂ n E) (2 * n + 1)}
  (c : A.I → GL (Fin (2 * n + 1)) ℂ) (hc : ∀ i, (c i).valᴴ * (c i).val = 1)
  (hS : ∀ i, A.S i = (c i).val * MatrixAlgebraFrames.Rx n ℂ (OddFormMatrix n ℂ) * ((c i)⁻¹).val)
theorem continuous_finiteAdelicToUnitaryHom : Continuous (finiteAdelicToUnitaryHom E n) :=
  continuous_snd.comp ((AdelicUnitarySplitting.eS E n).continuous.comp continuous_subtype_val)
theorem eU_finiteAdelic_eq (h : FiniteAdelicSubgroup E n) : eU c hc hS h.1 = (1, finiteAdelicToUnitaryHom E n h) := by
  refine Prod.ext (funext fun i => ?_) rfl
  rw [eU_fst_apply, UnitaryWhittaker.Pl.mem_finiteAdelicSubgroup.1 h.2, map_one]
  rfl
include hc hS in
theorem finiteAdelicToUnitaryHom_surjective : Function.Surjective (finiteAdelicToUnitaryHom E n) := fun x => by
  have hm : (eU c hc hS).symm (1, x) ∈ FiniteAdelicSubgroup E n := UnitaryWhittaker.Pl.mem_finiteAdelicSubgroup.2 fun w => by
    have e := congrArg (fun p => p.1 (ixA A w)) ((eU c hc hS).apply_symm_apply (1, x))
    simp only [eU_fst_apply, ixA_place_eq_self] at e
    exact (cM (hc _) (hS _)).injective (e.trans (map_one _).symm)
  refine ⟨⟨_, hm⟩, ?_⟩
  have := eU_finiteAdelic_eq c hc hS ⟨_, hm⟩
  rw [ContinuousMulEquiv.apply_symm_apply] at this
  exact (congrArg Prod.snd this).symm
variable [LG A.ArchimedeanUnitaryProduct] [LG (FiniteAdelicUnitaryGroup₃ E (MatrixAlgebraWithInvolution₂ n E))] (m : UnitaryLift.BorelRadicalQuotientMeasure E n) (hM : UnitaryWhittaker.StMeas (UnitaryWhittaker.unitaryDatumG E n)) (hDc : UnitaryWhittaker.StDec (UnitaryWhittaker.unitaryDatumG E n))
theorem finiteInclusion_finiteAdelicToUnitaryHom (h : FiniteAdelicSubgroup E n) : (gU c hc hS m hM hDc).j2 (finiteAdelicToUnitaryHom E n h) = h.1 :=
  (eU c hc hS).symm_apply_eq.2 (eU_finiteAdelic_eq c hc hS h).symm
variable {ψ : UnitaryLift.UnramifiedTraceCharacter E} {σ : UnitaryLift.Rep E n} {𝒲 : UnitaryLift.WMs E n}
  {A' ι κ δ : Type} [NormedRing A'] [NormedAlgebra ℝ A'] [FiniteDimensional ℝ A'] [Fintype ι] [LinearOrder ι]
  [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ] {S : Sym A.ArchimedeanUnitaryProduct A' ι κ} {w : S.CoefficientSystem δ}
  {M : AutomorphicComparison.Rp (FiniteAdelicUnitaryGroup₃ E (MatrixAlgebraWithInvolution₂ n E))} {i : M.Y →ₗ[ℂ] (Finset ι × δ → (gU c hc hS m hM hDc).π.E)} {I : Module.End ℂ M.Y}
  {N : Submodule ℂ M.Y} {R : LocalHarmonicAnalysis.RestrictedProductData (V E) (fun v => LocalOddUnitary n v) (FiniteAdelicSubgroup E n)}
theorem j_exists (H : Hyp ψ m) (hσ : UnitaryLift.IsCusp m σ) (hg : UnitaryLift.Generic ψ m σ) (hco : UnitaryLift.IsComp ψ m σ 𝒲)
    (hH : IsHarm (gU c hc hS m hM hDc) w 1 M i I) (hN : IsIrreducibleSubrepresentation M N)
    (hE : EmbedsInCochains₂ (gU c hc hS m hM hDc) M i N (IrreducibleSubspaceOfRep c hc hS m hM hDc σ)) (hR : ∀ v h, R.ev v h = pV v h.1)
    (hK : ∀ v, R.Kc v 0 = UnitaryLift.OddUnitaryIntegralPoints n v) (v : V E) (hv : IsRightInvariantSpace (𝒲 v)) :
    ∃ j : 𝒲 v →ₗ[ℂ] M.Y, j ≠ 0 ∧ (∀ y, j y ∈ N) ∧
      ∀ s y, j ((AutomorphicComparison.invariantSubrepresentation (𝒲 v) hv).π s y) = M.π (finiteAdelicToUnitaryHom E n (R.emb v s)) (j y) := by
  haveI := m.haar
  haveI := rinv m hM
  obtain ⟨e, he⟩ := hE
  obtain ⟨y0, hy0, y00⟩ := (Submodule.ne_bot_iff _).1 hN.1
  have hz := he y0 hy0
  have nz : i (e y0) ≠ 0 := fun z => y00 (hz.2.1 (hH.inj (z.trans (map_zero _).symm)))
  obtain ⟨p, hp⟩ := Function.ne_iff.1 nz
  let T : HS hσ.1 →L[ℂ] HS (cuspidalL2Space_closed_invariant (𝒩 := 𝒩G E n) m.fd) := (inc hσ.1 m.fd).toContinuousLinearMap
  have hback : ∀ x, adjoint T (T x) = x := fun x => ext_inner_left ℂ fun u => by
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact (inc hσ.1 m.fd).inner_map_map u x
  let cc : N →ₗ[ℂ] HS hσ.1 := (adjoint T).toLinearMap ∘ₗ LinearMap.proj p ∘ₗ i ∘ₗ e ∘ₗ N.subtype
  have c0 : cc ≠ 0 := fun e0 => by
    have h1 := LinearMap.congr_fun e0 ⟨y0, hy0⟩
    have hmem : i (e y0) p ∈ fwd (cuspidalL2Space_closed_invariant (𝒩 := 𝒩G E n) m.fd) σ := (FlathDecompositionLemmas.mem_part _).1 hz.1 p
    obtain ⟨x, hx⟩ := fwd_range hσ.1 m.fd hmem
    have hx' : T x = i (e y0) p := hx
    have h2 : cc ⟨y0, hy0⟩ = x := (congrArg (adjoint T) hx'.symm).trans (hback x)
    have h3 : x = 0 := h2.symm.trans h1
    exact hp (hx'.symm.trans ((congrArg T h3).trans (map_zero T)))
  have hcc : ∀ h y, cc (subspacePullbackRep (finiteAdelicToUnitaryHom E n) hN h y) = π0 hσ.1 h.1 (cc y) := fun h y => by
    have e1 : e (M.π (finiteAdelicToUnitaryHom E n h) y.1) = M.π (finiteAdelicToUnitaryHom E n h) (e y.1) := (he y.1 y.2).2.2 _
    have e2 := hH.eqv (finiteAdelicToUnitaryHom E n h) (e y.1) p
    have e3 : i (e (M.π (finiteAdelicToUnitaryHom E n h) y.1)) p = LocalHarmonicAnalysis.hsρ (cuspidalL2Space_closed_invariant (𝒩 := 𝒩G E n) m.fd) m.fd h.1 (i (e y.1) p) :=
      (congrArg (fun t => i t p) e1).trans (e2.trans (congrArg (fun t => (gU c hc hS m hM hDc).π.ρ t (i (e y.1) p))
        (finiteInclusion_finiteAdelicToUnitaryHom c hc hS m hM hDc h)))
    exact (congrArg (adjoint T) e3).trans (LocalHarmonicAnalysis.adj_tw T (LocalHarmonicAnalysis.hsρ hσ.1 m.fd h.1) (LocalHarmonicAnalysis.hsρ (cuspidalL2Space_closed_invariant (𝒩 := 𝒩G E n) m.fd) m.fd h.1)
      (fun x => inc_ρ hσ.1 m.fd h.1 x) _)
  exact fin_all H hσ hR hK (finiteAdelicToUnitaryHom E n) (finiteAdelicToUnitaryHom_surjective c hc hS) continuous_finiteAdelicToUnitaryHom hN hH.hm.1 hg hco cc c0 hcc v hv
end UnitaryBaseChange.LatticeDatumSpectrum
end
end
section
open scoped Topology Classical InnerProductSpace
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula SymplecticTransfer EisensteinContinuation.N
open ContinuousLinearMap (adjoint)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.ArchFactorIntertwining
open UnitaryBaseChange.FlathDecompositionLemmas UnitaryBaseChange.LatticeDatumSpectrum
open LocalHarmonicAnalysis.GlobalFlathSymplectic (hom_down hom_gns)
section
variable {G Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] (g : Glob G Gf)
theorem hom_coef (lg : HasCompactOpenSubgroupBasis Gf) {σ : Submodule ℂ (g.H → ℂ)} (hσ : CuspRep g.Γ g.𝒩 g.μ g.D σ) {X : URep G}
    (o : IsArchComponent g X (fwd (cuspidalL2Space_closed_invariant (𝒩 := g.𝒩) g.hD) σ)) {G' : Type} [Group G'] [TopologicalSpace G'] (Y : URep G')
    (ι : G' →* G) {φ : g.H → ℂ} (hφ : φ ∈ σ) {u : Y.E} (u0 : u ≠ 0)
    (h : ∀ y, ∫ x in g.D, φ (x * g.j1 (ι y)) * starRingEnd ℂ (φ x) ∂g.μ = Y.co u u y) : BoundedIntertwiners Y (ur X) ι ≠ ⊥ := by
  have hZ := fwd_irr hσ g.hD g.disc
  obtain ⟨ip, P⟩ := pk' g lg hZ o
  have hJ : JSp X (ur hZ.irreducibleSubrep) g.j1 g.j2 ≠ ⊥ := by
    have := P.irr.1
    exact Submodule.nontrivial_iff_ne_bot.1 this
  refine hom_down (fl g lg).toGen2 hJ ?_
  let x : hZ.irreducibleSubrep.E := ⟨inc hσ.1 g.hD (jH hσ.1 ⟨φ, hφ⟩), inc_mem hσ.1 g.hD _⟩
  refine hom_gns Y _ _ (x := x) u0 fun y => ?_
  rw [← h]
  show ⟪inc hσ.1 g.hD (jH hσ.1 ⟨φ, hφ⟩), π0 (cuspidalL2Space_closed_invariant g.hD) (g.j1 (ι y)) (inc hσ.1 g.hD (jH hσ.1 ⟨φ, hφ⟩))⟫_ℂ = _
  rw [← inc_ρ, LinearIsometry.inner_map_map, π0_j hσ.1 g.hD, inner_hilbertEmbedding]
  refine integral_congr_ae ?_
  filter_upwards [jH_ae_eq_restrict hσ.1 ⟨φ, hφ⟩] with y' hy
  rw [hy]
  rfl
end
section
variable {H K : Type} [Group H] [TopologicalSpace H] [Group K] [TopologicalSpace K]
theorem unitaryEquiv_of_ne_zero_of_dense_isotypic (X : URep H) (ι : K →* H) (Y Y' : URep K) {R : Y'.E →L[ℂ] X.E} (hR : R ∈ BoundedIntertwiners Y' (ur X) ι) (R0 : R ≠ 0)
    (hd : (⨆ T ∈ BoundedIntertwiners Y (ur X) ι, LinearMap.range T.toLinearMap).topologicalClosure = ⊤) : UEq Y Y' := by
  by_contra ne
  have z : ∀ T ∈ BoundedIntertwiners Y (ur X) ι, ∀ u v, ⟪R v, T u⟫_ℂ = 0 := fun T hT u v => by
    have e : adjoint R ∘L T = 0 := by
      by_contra e
      exact ne (FlathDecompositionLemmas.equiv_of_nonzero_intertwiner e fun a u => (congrArg _ (hT a u)).trans (adj_tw R _ _ (hR a) _))
    rw [← ContinuousLinearMap.adjoint_inner_right, show adjoint R (T u) = 0 from DFunLike.congr_fun e u, inner_zero_right]
  refine R0 (ContinuousLinearMap.ext fun v => ?_)
  have le : (⨆ T ∈ BoundedIntertwiners Y (ur X) ι, LinearMap.range T.toLinearMap).topologicalClosure ≤ (ℂ ∙ R v)ᗮ := by
    refine Submodule.topologicalClosure_minimal _ (iSup₂_le fun T hT => ?_) (Submodule.isClosed_orthogonal _)
    rintro _ ⟨u, rfl⟩
    exact (Submodule.mem_orthogonal_singleton_iff_inner_right).2 (z T hT u v)
  have : R v ∈ (ℂ ∙ R v)ᗮ := le (hd ▸ Submodule.mem_top)
  exact inner_self_eq_zero.1 ((Submodule.mem_orthogonal_singleton_iff_inner_right).1 this)
end
end UnitaryBaseChange.ArchFactorIntertwining
end
end
