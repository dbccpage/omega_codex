import Gln.Functoriality.SmallRank.TraceFormula.DivisionAlgebraLattices.LocalComponents
import Gln.Functoriality.SmallRank.TraceFormula.JacquetLanglands.ApproximateIdentities
import Gln.Functoriality.SmallRank.TraceFormula.GeometricComparison.RegularElements
import Gln.Functoriality.SmallRank.Adeles.AlgebrasWithInvolution.FrameExistence
import Gln.Functoriality.SmallRank.TraceFormula.MatrixLatticeDatum.ArchimedeanCoordinates
import Gln.Functoriality.SmallRank.Adeles.AlgebrasWithInvolution.MatrixFrames
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
section
open scoped NumberField Matrix Topology Classical ENNReal NNReal InnerProductSpace
open NumberField MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.ConjSelfDualComponents
open SimpleTraceFormula LocalHarmonicAnalysis SymplecticTransfer SimpleTraceFormula.GlobalJacquetLanglandsLemmas
section abs
variable {H G Gf : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H] [Group G] [TopologicalSpace G]
  [MeasurableSpace G] [LG G] [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf]
theorem inv_meas (μ : Measure H) [μ.IsHaarMeasure] (θ : H ≃ₜ* H) (θθ : ∀ x, θ (θ x) = x) : μ.map θ = μ := by
  have := θ.isHaarMeasure_map μ
  have m : Measurable θ := θ.continuous.measurable
  obtain ⟨K, hK, hK1⟩ := exists_compact_mem_nhds (1 : H)
  have hs1 : θ ⁻¹' K ∈ 𝓝 (1 : H) := θ.continuous.continuousAt.preimage_mem_nhds (by simpa using hK1)
  refine SymplecticTransfer.haar_unique _ μ (B := K ∩ θ ⁻¹' K) ?_ (Measure.measure_pos_of_mem_nhds μ (Filter.inter_mem hK1 hs1)).ne'
    (ne_top_of_le_ne_top hK.measure_lt_top.ne (measure_mono Set.inter_subset_left))
  rw [Measure.map_apply m (hK.isClosed.measurableSet.inter (hK.isClosed.measurableSet.preimage m))]
  congr 1; ext x; simp [and_comm, θθ]
theorem locallyCompactGroup_prod : LG (G × Gf) := {}
theorem UH_measure_prod (μG : Measure G) (μf : Measure Gf) [IsTwoSidedHaarMeasure μG] [IsTwoSidedHaarMeasure μf] : IsTwoSidedHaarMeasure (μG.prod μf) := {}
def mkG (Γ : Subgroup H) [Countable Γ] (μG : Measure G) (μf : Measure Gf) [hG : IsTwoSidedHaarMeasure μG] [hf : IsTwoSidedHaarMeasure μf] (e : H ≃ₜ* G × Gf)
    (D Q : Set H) (hQ : IsCompact Q) (s : D ⊆ Q) (hD : ∀ μ, IsFundamentalDomain Γ D μ)
    (disc : ∀ Q : Set H, IsCompact Q → (Q ∩ Γ).Finite) (θ : H ≃ₜ* H) (θθ : ∀ x, θ (θ x) = x)
    (lat : ∀ γ ∈ Γ, θ γ ∈ Γ) : Glob G Gf :=
  haveI := locallyCompactGroup_prod (G := G) (Gf := Gf)
  haveI := UH_measure_prod μG μf
  haveI u : IsTwoSidedHaarMeasure ((μG.prod μf).map e.symm) := JacquetLanglandsGeometricSide.isTwoSidedHaarMeasure_map e.symm _
  { H := H, Γ := Γ, μ := (μG.prod μf).map e.symm, D := D, 𝒩 := ∅, hD := hD _
    vol := (measure_mono s).trans_lt hQ.measure_lt_top
    disc := disc, closed := fun _ h => h.elim, e := e, μG := μG, μf := μf, hG := hG, hf := hf
    prod := by
      have m1 : Measurable e := e.continuous.measurable
      have m2 : Measurable e.symm := e.symm.continuous.measurable
      rw [Measure.map_map m1 m2]
      simp [show (e : H → _) ∘ e.symm = id from funext e.apply_symm_apply]
    θ := θ
    aut := ⟨inv_meas _ θ θθ, fun γ => ⟨fun h => θθ γ ▸ lat _ h, lat γ⟩, fun f _ _ => by simp [Cuspidal]⟩
    θθ := θθ
    compactApproximateIdentity₂ := compactApproximateIdentity_of_cocompact _ disc (hD _) hQ s }
variable {A ι κ : Type} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ]
  [DecidableEq κ]
theorem smt_of_subset_isCompact (g : Glob G Gf) (S : Sym G A ι κ) {Q} (hQ : IsCompact Q) (le : g.D ⊆ Q) : g.SmoothedCuspFormsBounded₃ S := by
  intro a f ca sa lf φ hφ
  have ac : Continuous a := continuous_iff_continuousAt.2 fun x => by
    obtain ⟨F, hF, e⟩ := sa x
    exact ((hF.continuous.comp S.emb.continuous).continuousAt).congr (e.mono fun y h => h.symm)
  obtain ⟨M, hM⟩ := hQ.exists_bound_of_continuousOn hφ.1.continuousOn
  have ae : ∀ᵐ x ∂g.μ, ‖φ x‖ ≤ M := g.hD.ae_covers.mono fun x ⟨γ, h⟩ => by
    rw [← hφ.2.1 γ γ.2 x]; exact hM _ (le h)
  have al : ∀ x, ‖φ x‖ ≤ M := fun x => by
    have o : IsOpen {x | M < ‖φ x‖} := isOpen_lt continuous_const hφ.1.norm
    have := (o.measure_eq_zero_iff g.μ).1 (by simpa [ae_iff] using ae)
    exact not_lt.1 fun h => (this.le h :)
  obtain ⟨c1, c2⟩ := JacquetLanglandsIdentity.continuous_and_hasCompactSupport_fst_mul_snd ⟨ac, ca⟩ lf
  have i : Integrable (g.tensorTestFunction₂ a f) g.μ :=
    (c1.comp g.e.continuous).integrable_of_hasCompactSupport (c2.comp_homeomorph g.e.toHomeomorph)
  refine ⟨∫ x, ‖g.tensorTestFunction₂ a f x‖ * M ∂g.μ, fun y => norm_integral_le_of_norm_le (i.norm.mul_const M) (.of_forall fun x => ?_)⟩
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (al _) (norm_nonneg _)
end abs
section arc
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} (A : Arc (E := E) 𝔅 N)
theorem locallyCompactGroup_archLinear : LG A.ArchimedeanGLProduct := { toBorelSpace := ⟨rfl⟩ }
theorem locallyCompactGroup_archUnitary : LG A.ArchimedeanUnitaryProduct :=
  haveI : ∀ i, LocallyCompactSpace (UnitaryWhittaker.UC (A.S i)) := fun i => IsClosed.locallyCompactSpace
    (isClosed_eq ((Units.continuous_val.mul continuous_const).mul Units.continuous_val.matrix_conjTranspose) continuous_const)
  { toBorelSpace := ⟨rfl⟩ }
theorem exists_unimodular_haar_archUnits : ∃ μ : Measure A.ArchimedeanGLProduct, IsTwoSidedHaarMeasure μ :=
  haveI := locallyCompactGroup_archLinear A
  haveI := (SimpleTraceFormula.soft E N).lgI
  haveI := (SimpleTraceFormula.soft E N).uhI Measure.haar inferInstance
  ⟨_, JacquetLanglandsGeometricSide.isTwoSidedHaarMeasure_map (MatrixLatticeDatum.eI A 1) Measure.haar⟩
end arc
end UnitaryBaseChange.ConjSelfDualComponents
end
end
section
open scoped NumberField Matrix Topology Classical ENNReal NNReal InnerProductSpace
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.ConjSelfDualComponents
open SimpleTraceFormula LocalHarmonicAnalysis SymplecticTransfer SimpleTraceFormula.GlobalJacquetLanglandsLemmas
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {B : Type} [DivisionRing B] [Algebra E B] [StarRing B]
  [StarModule E B] [FiniteDimensional E B] {A : Arc (E := E) B (2 * n + 1)} (Z : Fr E n B) (hs : ∀ i p, A.sg i p = 1)
variable {A' ι κ δ : Type} [NormedRing A'] [NormedAlgebra ℝ A'] [FiniteDimensional ℝ A'] [Fintype ι] [LinearOrder ι]
  [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ]

abbrev tr : SimpleTraceFormula.Arch (2 * n + 1) (E := E) B := SimpleTraceFormula.Arch.of (tA hs)
structure AdelicTopologicalFacts : Prop where
  lg : LG (DivisionAlgebraAdelicUnits (tr hs))
  lgw : ∀ w : Pl E, @LG (UnitaryBaseChange.LocalisedAlgebra B w)ˣ _ _ (borel _)
  uh : ∀ μ : Measure (DivisionAlgebraAdelicUnits (tr hs)), μ.IsHaarMeasure → IsTwoSidedHaarMeasure μ
  cnt : Countable (RationalUnitsLattice (tr hs))
  disc : ∀ Q, IsCompact Q → (Q ∩ RationalUnitsLattice (tr hs) : Set (DivisionAlgebraAdelicUnits (tr hs))).Finite
  mem : ∀ g, g ∈ RationalUnitsLattice (tr hs) ↔ ∃! p : Bˣ × ℤ, g = rationalUnits (tr hs) p.1 * two (tr hs) ^ p.2
  fd : ∃ D : Set (DivisionAlgebraAdelicUnits (tr hs)), MeasurableSet D ∧ (∃ Q, IsCompact Q ∧ D ⊆ Q) ∧ ∀ μ, IsFundamentalDomain (RationalUnitsLattice (tr hs)) D μ
include Z in
theorem sf (hn : 1 ≤ n) : AdelicTopologicalFacts hs := by
  obtain ⟨-, a, b, -, -, c, -, d, e, f, g, -⟩ := SimpleTraceFormula.sfb SimpleTraceFormula.soft (2 * n + 1) E B (tr hs) Z.SB (by omega) A.central A.dim
    Z.div fun w hw => ⟨Z.ψ w hw⟩
  exact ⟨a, b, c, d, e, f, g⟩
def eB : DivisionAlgebraAdelicUnits (tr hs) ≃ₜ* A.ArchimedeanGLProduct × UnitaryBaseChange.FiniteAdelicUnits₃ E B := ContinuousMulEquiv.refl _
variable (S : Sym A.ArchimedeanGLProduct A' ι κ)
def θP : A.ArchimedeanGLProduct × UnitaryBaseChange.FiniteAdelicUnits₃ E B ≃ₜ* A.ArchimedeanGLProduct × UnitaryBaseChange.FiniteAdelicUnits₃ E B where
  toFun x := (S.θ x.1, (star x.2)⁻¹)
  invFun x := (S.θ x.1, (star x.2)⁻¹)
  left_inv x := by simp [S.θθ, star_inv]
  right_inv x := by simp [S.θθ, star_inv]
  map_mul' x y := by simp [mul_inv_rev, star_mul]
  continuous_toFun := (S.θ_cont.comp continuous_fst).prodMk (Sf.star_cont_HF.comp continuous_snd).inv
  continuous_invFun := (S.θ_cont.comp continuous_fst).prodMk (Sf.star_cont_HF.comp continuous_snd).inv
theorem θP_θP (x) : θP S (θP S x) = x := (θP S).left_inv x
def θB : DivisionAlgebraAdelicUnits (tr hs) ≃ₜ* DivisionAlgebraAdelicUnits (tr hs) := ((eB hs).trans (θP S)).trans (eB hs).symm
theorem divisionAlgebraSplitting_rational (b : Bˣ) : eB hs (rationalUnits (tr hs) b) = (fun i => A.gl i b, rat b) := rfl
theorem eB_two_eq_scalar : eB hs (two (tr hs)) = (fun _ => Matrix.GeneralLinearGroup.scalar _ (Units.mk0 2 two_ne_zero), 1) := rfl
theorem θ_lat (hθ : ∀ x i, (S.θ x i).val = ((x i)⁻¹).valᴴ) : ∀ γ ∈ RationalUnitsLattice (tr hs), θB hs S γ ∈ RationalUnitsLattice (tr hs) := by
  have h1 : ∀ b, θB hs S (rationalUnits (tr hs) b) = rationalUnits (tr hs) (star b)⁻¹ := fun b => (eB hs).injective (by
    show θP S (eB hs _) = _
    rw [divisionAlgebraSplitting_rational, divisionAlgebraSplitting_rational]
    refine Prod.ext (funext fun i => Units.ext ((hθ _ i).trans ?_)) ?_
    · show (A.ψ i (b⁻¹).val)ᴴ = A.ψ i ((star b)⁻¹).val
      rw [← star_inv]; exact ((tA hs).adj i _).symm
    · have e : star (rat (E := E) b) = rat (star b) := Units.ext (by simp [rat])
      show (star (rat b))⁻¹ = rat (star b)⁻¹
      rw [e, map_inv])
  have h2 : θB hs S (two (tr hs)) = (two (tr hs))⁻¹ := (eB hs).injective (by
    show θP S (eB hs _) = _
    rw [map_inv, eB_two_eq_scalar]
    refine Prod.ext (funext fun i => Units.ext ((hθ _ i).trans ?_)) (by simp [θP])
    rw [Prod.fst_inv, Pi.inv_apply, ← map_inv]
    simp [Matrix.GeneralLinearGroup.scalar, Matrix.diagonal_conjTranspose])
  have : RationalUnitsLattice (tr hs) ≤ (RationalUnitsLattice (tr hs)).comap (θB hs S).toMulEquiv.toMonoidHom := sup_le
    (by rintro _ ⟨b, rfl⟩; show θB hs S (rationalUnits (tr hs) b) ∈ RationalUnitsLattice (tr hs); rw [h1]; exact Subgroup.mem_sup_left ⟨_, rfl⟩)
    ((Subgroup.zpowers_le (H := _)).2 (show θB hs S _ ∈ _ from
      h2.symm ▸ inv_mem (Subgroup.mem_sup_right (Subgroup.mem_zpowers _))))
  exact fun γ h => this h
theorem uhF (f : AdelicTopologicalFacts hs) : ∃ μ : Measure (UnitaryBaseChange.FiniteAdelicUnits₃ E B), IsTwoSidedHaarMeasure μ := by
  haveI := f.lg
  haveI := locallyCompactGroup_archLinear A
  haveI := Sf.locallyCompactGroup_finiteAdelicUnits (E := E) (𝔅 := B)
  obtain ⟨μ, _⟩ := exists_unimodular_haar_archUnits A
  haveI := f.uh Measure.haar inferInstance
  exact JacquetLanglandsIdentity.exists_isTwoSidedHaarMeasure_fst ((eB hs).trans { MulEquiv.prodComm with continuous_toFun := continuous_swap, continuous_invFun := continuous_swap }) Measure.haar μ
variable [LG A.ArchimedeanGLProduct] [LG (UnitaryBaseChange.FiniteAdelicUnits₃ E B)] (f : AdelicTopologicalFacts hs) (hθ : ∀ x i, (S.θ x i).val = ((x i)⁻¹).valᴴ)
def gB : Glob A.ArchimedeanGLProduct (UnitaryBaseChange.FiniteAdelicUnits₃ E B) :=
  haveI := f.lg
  haveI := f.cnt
  mkG (RationalUnitsLattice (tr hs)) (exists_unimodular_haar_archUnits A).choose (uhF hs f).choose (hG := (exists_unimodular_haar_archUnits A).choose_spec) (hf := (uhF hs f).choose_spec) (eB hs)
    f.fd.choose f.fd.choose_spec.2.1.choose f.fd.choose_spec.2.1.choose_spec.1 f.fd.choose_spec.2.1.choose_spec.2
    f.fd.choose_spec.2.2 f.disc (θB hs S) (fun x => congrArg (eB hs).symm (θP_θP S _)) (θ_lat hs S hθ)
theorem smt_gB : (gB hs S f hθ).SmoothedCuspFormsBounded₃ S :=
  smt_of_subset_isCompact _ S f.fd.choose_spec.2.1.choose_spec.1 f.fd.choose_spec.2.1.choose_spec.2
theorem gB_N_eq_empty : (gB hs S f hθ).𝒩 = ∅ := rfl
theorem setH_gB_trace {d : A.I → ℕ} {ξ : ∀ i, GL (Fin (2 * n + 1)) ℂ →* WeilDeligneTheory.Mat (d i) ℂ} {w : S.CoefficientSystem δ} (h : GeneralLinearSymmetricSpaceData ξ S w) :
    TwistedSetting A (gB hs S f hθ) S w 1 fun i x => (ξ i x).trace := by
  refine ⟨fun x => ⟨fun m => ?_, fun ⟨b, k, e⟩ => ?_⟩, fun i => by simp [Arc.S, hs], ⟨fun x => ?_, one_mem _, one_mul _⟩,
    h.K, h.θ, h.ell, fun i x y => by rw [map_mul, map_mul, Matrix.trace_mul_comm], h.tr⟩
  · obtain ⟨p, rfl, -⟩ := (f.mem x).1 m
    refine ⟨p.1, p.2, ?_⟩
    show eB hs _ = _
    rw [map_mul, map_zpow, divisionAlgebraSplitting_rational, eB_two_eq_scalar]
    exact Prod.ext rfl (by simp)
  · have : x = rationalUnits (tr hs) b * two (tr hs) ^ k := (eB hs).injective (by
      rw [map_mul, map_zpow, divisionAlgebraSplitting_rational, eB_two_eq_scalar]
      exact (show eB hs x = _ from e).trans (Prod.ext rfl (by simp)))
    rw [this]
    exact mul_mem (Subgroup.mem_sup_left ⟨_, rfl⟩) (Subgroup.mem_sup_right (Subgroup.zpow_mem_zpowers _ _))
  · rw [one_mul, inv_one, mul_one]; rfl
end UnitaryBaseChange.ConjSelfDualComponents
end
end
section
open scoped NumberField Matrix Topology Classical ENNReal NNReal InnerProductSpace
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.ConjSelfDualComponents
open SimpleTraceFormula LocalHarmonicAnalysis SymplecticTransfer SimpleTraceFormula.GlobalJacquetLanglandsLemmas
section gen
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] (Z : Fr E n 𝔅) {w : Pl E} (hw : w ∉ Z.SB)
def glE : (UnitaryBaseChange.LocalisedAlgebra 𝔅 w)ˣ ≃ₜ* GLv (Fin (2 * n + 1)) w :=
  haveI : IsModuleTopology (Fv E w) (UnitaryBaseChange.LocalisedAlgebra 𝔅 w) := ⟨rfl⟩
  UnitaryBaseChange.MatrixAlgebraFrames.hU (Z.ψ w hw)
theorem good_comp {G G' : Type} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G'] (ρ : Rp G') (f : G →* G')
    (c : Continuous f) (s : Function.Surjective f) (h : ρ.Good) : Rp.Good ⟨ρ.Y, ρ.π.comp f⟩ :=
  ⟨fun y => (h.1 y).preimage c, h.2.1, fun W hW => h.2.2 W fun a y hy => by
    obtain ⟨a, rfl⟩ := s a; exact hW a y hy⟩
theorem good_pull {ρ : Rp (GLv (Fin (2 * n + 1)) w)} : (Z.pull hw ρ).Good ↔ ρ.Good := by
  refine ⟨fun h => ?_, good_comp ρ _ (glE Z hw).continuous (glE Z hw).surjective⟩
  have := good_comp _ (glE Z hw).symm.toMulEquiv.toMonoidHom (glE Z hw).symm.continuous (glE Z hw).symm.surjective h
  refine iso_good ?_ this
  exact ⟨.refl _ _, fun g y => congrArg (fun t => ρ.π t y) ((glE Z hw).apply_symm_apply g)⟩
theorem iso_comp {G G' : Type} [Group G] [Group G'] {ρ ρ' : Rp G'} (h : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') (f : G →* G') :
    AutomorphicRepresentationsGL.IsIsomorphicRep (⟨ρ.Y, ρ.π.comp f⟩ : Rp G) ⟨ρ'.Y, ρ'.π.comp f⟩ := let ⟨e, he⟩ := h; ⟨e, fun g y => he _ y⟩
theorem iso_isoOfPullbackFstId {ρ ρ' : Rp (GLv (Fin (2 * n + 1)) w)} (h : AutomorphicRepresentationsGL.IsIsomorphicRep (Z.pull hw ρ) (Z.pull hw ρ')) : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ' :=
  let ⟨e, he⟩ := h; ⟨e, fun g y => by obtain ⟨g, rfl⟩ := (glE Z hw).surjective g; exact he g y⟩
theorem EmbedsEquivariantly.iso {H G : Type} [Group H] [Group G] [TopologicalSpace G] {i : G →* H} {σ} {ρ ρ' : Rp G} (a : EmbedsEquivariantly i σ ρ)
    (q : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') : EmbedsEquivariantly i σ ρ' := by
  obtain ⟨gd, j, j0, jm, je⟩ := a
  obtain ⟨j', j0', k⟩ := iso_map q j j0
  refine ⟨iso_good q gd, j', j0', fun y => ?_, fun g y => ?_⟩
  · obtain ⟨y, e, -⟩ := k y; rw [e]; exact jm y
  · obtain ⟨y, e, e'⟩ := k y; rw [e, e', je]
section
open WeilDeligneTheory (Mat)
theorem matrixRepOnFin_apply {G : Type} [Group G] {d : ℕ} (r : G →* Mat d ℂ) (g : G) (y : Fin d → ℂ) :
    (matrixRepOnFin r).π g y = r g *ᵥ y := rfl
theorem good_matrixRepOnFin {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {d : ℕ} {r : G →* Mat d ℂ}
    (ho : IsOpen {g | r g = 1}) (hi : WeilDeligneTheory.Irred r) : SymplecticTransfer.Smooth (matrixRepOnFin r).π ∧ SymplecticTransfer.Irred (matrixRepOnFin r).π := by
  refine ⟨fun ξ => isOpen_iff_mem_nhds.2 fun h hh => ?_, ?_, fun W hW => hi.2 W hW⟩
  · have h1 : {g | r g = 1} ∈ 𝓝 (h⁻¹ * h) := by
      rw [inv_mul_cancel]; exact ho.mem_nhds (by simp)
    have h2 : Filter.Tendsto (fun x => h⁻¹ * x) (𝓝 h) (𝓝 (h⁻¹ * h)) := (continuous_const.mul continuous_id).tendsto h
    refine Filter.mem_of_superset (h2 h1) fun x hx => ?_
    have e : r x = r h := by
      have e1 : r (h⁻¹ * x) = 1 := hx
      rw [map_mul] at e1
      have e2 := congrArg (r h * ·) e1
      simp only [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul, mul_one] at e2
      exact e2
    show r x *ᵥ ξ = ξ
    rw [e]; exact hh
  · have : Nonempty (Fin d) := ⟨⟨0, hi.1⟩⟩
    show Nontrivial (Fin d → ℂ)
    exact Function.nontrivial
theorem isOpen_ker_and_irred_of_smooth_irred {G : Type} [Group G] [TopologicalSpace G] {d : ℕ} {r : G →* Mat d ℂ}
    (hg : SymplecticTransfer.Smooth (matrixRepOnFin r).π ∧ SymplecticTransfer.Irred (matrixRepOnFin r).π) : IsOpen {g | r g = 1} ∧ WeilDeligneTheory.Irred r := by
  refine ⟨?_, ?_, fun W hW => hg.2.2 W hW⟩
  · have : {g | r g = 1} = ⋂ j : Fin d, {g | (matrixRepOnFin r).π g (Pi.single j 1) = Pi.single j 1} := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, matrixRepOnFin_apply]
      refine ⟨fun e j => by rw [e, Matrix.one_mulVec], fun h => ?_⟩
      ext a b
      have := congrFun (h b) a
      simpa [Matrix.one_apply, Pi.single_apply] using this
    rw [this]
    exact isOpen_iInter_of_finite fun j => hg.1 _
  · refine Nat.pos_of_ne_zero fun e => ?_
    subst e
    have : Nontrivial (Fin 0 → ℂ) := hg.2.1
    exact not_subsingleton (Fin 0 → ℂ) inferInstance
end
end gen
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {B : Type} [DivisionRing B] [Algebra E B] [StarRing B]
  [StarModule E B] [FiniteDimensional E B] {A : Arc (E := E) B (2 * n + 1)} (Z : Fr E n B) (hs : ∀ i p, A.sg i p = 1)
variable {A' ι κ δ : Type} [NormedRing A'] [NormedAlgebra ℝ A'] [FiniteDimensional ℝ A'] [Fintype ι] [LinearOrder ι]
  [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ]
def localUnitsInclusion (w : Pl E) : (UnitaryBaseChange.LocalisedAlgebra B w)ˣ →* DivisionAlgebraAdelicUnits (tr hs) := (MonoidHom.inr _ _).comp (Z.inc w)
variable {σ : Submodule ℂ (DivisionAlgebraAdelicUnits (tr hs) → ℂ)}
theorem finiteEquivariant_iff_exists_intertwiner {w : Pl E} {ρ : Rp (UnitaryBaseChange.LocalisedAlgebra B w)ˣ} : EmbedsEquivariantly (localUnitsInclusion Z hs w) σ ρ ↔ ρ.Good ∧ ∃ j : ρ.Y →ₗ[ℂ] (DivisionAlgebraAdelicUnits (tr hs) → ℂ), j ≠ 0 ∧
    (∀ y, j y ∈ σ) ∧ ∀ x : UnitaryBaseChange.FiniteAdelicUnits₃ E B, (∀ u, u ≠ w → prW u x = 1) → ∀ y, j (ρ.π (prW w x) y) = rt ((1, x) : DivisionAlgebraAdelicUnits (tr hs)) (j y) := by
  constructor
  · rintro ⟨s, j, j0, jN, jh⟩
    refine ⟨s, j, j0, jN, fun x hx y => ?_⟩
    rw [jh]
    exact congrArg (fun t => rt ((1, t) : DivisionAlgebraAdelicUnits (tr hs)) (j y)) (placeInclusion_placeProj Z hx)
  · rintro ⟨s, j, j0, jN, jh⟩
    refine ⟨s, j, j0, jN, fun a y => ?_⟩
    have := jh (Z.inc w a) (fun u hu => Z.inc_ne w a u hu) y
    rw [Z.inc_self] at this
    exact this
theorem localComponent_iff_of_not_mem_ramified {w : Pl E} (hw : w ∉ Z.SB) {ρ : Rp (GLv (Fin (2 * n + 1)) w)} :
    IsLocalComponentSplit (A := tr hs) σ (Z.ψ w hw) ρ ↔ EmbedsEquivariantly (localUnitsInclusion Z hs w) σ (Z.pull hw ρ) := by
  rw [finiteEquivariant_iff_exists_intertwiner, good_pull]; rfl
theorem jacquetLanglandsComponent_iff {w : Pl E} {π : Rp (GLv (Fin (2 * n + 1)) w)} [IsTopologicalGroup (UnitaryBaseChange.LocalisedAlgebra B w)ˣ] :
    IsJacquetLanglandsComponent (A := tr hs) σ w π ↔ ∃ ρ, EmbedsEquivariantly (localUnitsInclusion Z hs w) σ ρ ∧ IsJacquetLanglandsSupercuspidal (n := n) ρ π := by
  constructor
  · rintro ⟨sc, d, r, ⟨ro, ri, j⟩, jl⟩
    exact ⟨matrixRepOnFin r, (finiteEquivariant_iff_exists_intertwiner Z hs).2 ⟨good_matrixRepOnFin ro ri, j⟩, sc, d, r, ⟨.refl _ _, fun _ _ => rfl⟩, jl⟩
  · rintro ⟨ρ, a, sc, d, r, q, jl⟩
    obtain ⟨gd, j⟩ := (finiteEquivariant_iff_exists_intertwiner Z hs).1 (a.iso q)
    obtain ⟨ro, ri⟩ := isOpen_ker_and_irred_of_smooth_irred gd
    exact ⟨sc, d, r, ⟨ro, ri, j⟩, jl⟩
variable (S : Sym A.ArchimedeanGLProduct A' ι κ) [LG A.ArchimedeanGLProduct] [LG (UnitaryBaseChange.FiniteAdelicUnits₃ E B)] (f : AdelicTopologicalFacts hs) (hθ : ∀ x i, (S.θ x i).val = ((x i)⁻¹).valᴴ)
theorem dic (hJ : SimpleTraceFormula.GlobalJacquetLanglandsTransfer) (hS : AutomorphicRepresentationsGL.StrongMultiplicityOne₃) (hne : Z.SB.Nonempty) (hn : 1 ≤ n) : Dic Z hs (gB hs S f hθ) := by
  set g := gB hs S f hθ with hg
  have card : 2 ≤ Z.SB.card := by
    obtain ⟨w, hw⟩ := hne
    exact Finset.one_lt_card.2 ⟨_, (Z.Conj_ne_and_conj_mem w hw).2, w, hw, (Z.Conj_ne_and_conj_mem w hw).1⟩
  obtain ⟨J1, J2, J3⟩ := hJ (2 * n + 1) E B (tr hs) Z.SB (by omega) A.central A.dim Z.div (fun w hw => ⟨Z.ψ w hw⟩) card
    g.μ g.D g.uh.toIsHaarMeasure g.hD
  have tg : ∀ w : Pl E, IsTopologicalGroup (UnitaryBaseChange.LocalisedAlgebra B w)ˣ := fun w => @LG.toIsTopologicalGroup _ _ _ (borel _) (f.lgw w)
  have lz : ∀ σ, CuspRep g.Γ g.𝒩 g.μ g.D σ → ∀ w (ρ : Rp (UnitaryBaseChange.LocalisedAlgebra B w)ˣ),
      IsL2LocalComponent g (fwd (cuspidalL2Space_closed_invariant g.hD) σ) w ρ ↔ EmbedsEquivariantly (localUnitsInclusion Z hs w) σ ρ := fun σ h w ρ => by
    letI : MeasurableSpace (UnitaryBaseChange.LocalisedAlgebra B w)ˣ := borel _
    haveI := f.lgw w
    rw [isL2LocalComponent_iff Z]
    exact ⟨fun a => a.eqF g.hD h g.disc g.compactApproximateIdentity₂ (localUnits_placeDecomposition Z g w), fun a => EmbedsEquivariantly.eqv (i := jw Z g w) g.hD h g.disc a⟩
  have bk : ∀ Y, g.π.IrrSub Y → ∃ σ, CuspRep g.Γ g.𝒩 g.μ g.D σ ∧ fwd (cuspidalL2Space_closed_invariant g.hD) σ = Y := fun Y h =>
    ⟨_, back_cusp _ g.hD g.disc h, fwd_back _ g.hD g.disc h.1⟩
  have rel1 : ∀ σ, CuspRep g.Γ g.𝒩 g.μ g.D σ → ∀ Pi, Off (A := tr hs) g.μ g.D σ Pi → ∀ w hw,
      IsL2LocalComponent g (fwd (cuspidalL2Space_closed_invariant g.hD) σ) w (Z.pull hw (Pi.loc w)) := by
    rintro σ h Pi ⟨o1, -⟩ w hw
    obtain ⟨ρ, a, b⟩ := o1 w (Z.ψ w hw)
    exact (lz σ h w _).2 (((localComponent_iff_of_not_mem_ramified Z hs hw).1 a).iso (iso_comp ((LocalHarmonicAnalysis.locAll.1 _ _ Pi w).2.2.1 ρ b) _))
  have rel : ∀ σ, CuspRep g.Γ g.𝒩 g.μ g.D σ → ∀ Pi, Off (A := tr hs) g.μ g.D σ Pi →
      (∀ w ∈ Z.SB, ∀ π, IsJacquetLanglandsComponent (A := tr hs) σ w π → Pi.IsLoc w π) → HasSameLocalComponents Z hs g (fwd (cuspidalL2Space_closed_invariant g.hD) σ) Pi := by
    rintro σ h Pi ⟨o1, X, o2, o3⟩ k
    refine ⟨rel1 σ h Pi ⟨o1, X, o2, o3⟩, fun w hw ρ π a b => k w hw π ((jacquetLanglandsComponent_iff Z hs).2 ⟨ρ, (lz σ h w ρ).1 a, b⟩), X, ?_, o3⟩
    · obtain ⟨T, m, T0⟩ := (Submodule.ne_bot_iff _).1 ((md g.hD h g.disc g.compactApproximateIdentity₂).homG_ne_bot_of_occursIn g.j1 o2)
      exact ⟨(fwd (cuspidalL2Space_closed_invariant g.hD) σ).subtypeL ∘L T, fun a u => congrArg Subtype.val (m a u), fun e => T0
        (ContinuousLinearMap.ext fun u => Subtype.ext (DFunLike.congr_fun e u)), fun u => (T u).2⟩
  have ty : ∀ σ, CuspRep g.Γ g.𝒩 g.μ g.D σ → ∀ w, (∃ ρ π, IsL2LocalComponent g (fwd (cuspidalL2Space_closed_invariant g.hD) σ) w ρ ∧ IsJacquetLanglandsSupercuspidal (n := n) ρ π) →
      ∃ π, IsJacquetLanglandsComponent (A := tr hs) σ w π := fun σ h w ⟨ρ, π, a, b⟩ => ⟨π, (jacquetLanglandsComponent_iff Z hs).2 ⟨ρ, (lz σ h w ρ).1 a, b⟩⟩
  refine ⟨fun Y hY ⟨w, hw, t⟩ => ?_, fun Pi c sc => ?_, fun Y Y' hY hY' t ⟨w, hw, t'⟩ k => ?_⟩
  · obtain ⟨σ, h, rfl⟩ := bk Y hY
    obtain ⟨Pi, ⟨s, c, e⟩, o, k⟩ := J1 σ h ⟨w, hw, ty σ h w t⟩
    refine ⟨Pi, ⟨s, ?_, c⟩, rel σ h Pi o k⟩
    have := congrArg norm e
    rw [Complex.norm_exp, norm_one, Real.exp_eq_one_iff] at this
    rw [Complex.re_mul_ofReal] at this
    exact (mul_eq_zero.1 this).resolve_right (Real.log_pos one_lt_two).ne'
  · obtain ⟨σ, h, o, k⟩ := J2 Pi ⟨0, c, by simp⟩ sc
    refine ⟨_, CuspidalSpectrum.fwd_irr g.hD h g.disc, rel σ h Pi o fun w hw π a => ?_, fun w hw => ?_⟩
    · obtain ⟨Pi', -, o', k'⟩ := J1 σ h ⟨w, hw, π, a⟩
      obtain rfl : Pi' = Pi := hS _ _ _ _ (Z.SB.finite_toSet.eventually_cofinite_notMem.mono fun u hu => by
        letI : MeasurableSpace (UnitaryBaseChange.LocalisedAlgebra B u)ˣ := borel _
        haveI := f.lgw u
        exact iso_isoOfPullbackFstId Z hu (unq g.hD g.disc g.compactApproximateIdentity₂ (localUnits_placeDecomposition Z g u) (CuspidalSpectrum.fwd_irr g.hD h g.disc)
          ((isL2LocalComponent_iff Z g).1 (rel1 σ h _ o' u hu)) ((isL2LocalComponent_iff Z g).1 (rel1 σ h _ o u hu))))
      exact k' w hw π a
    · obtain ⟨ρ, a, b⟩ := (jacquetLanglandsComponent_iff Z hs).1 (k w hw)
      exact ⟨ρ, (lz σ h w ρ).2 a, b⟩
  · obtain ⟨σ, h, rfl⟩ := bk Y hY
    obtain ⟨σ', h', rfl⟩ := bk Y' hY'
    rw [J3 σ σ' h h' (fun w hw => ty σ h w (t w hw)) ⟨w, hw, ty σ' h' w t'⟩
      (Z.SB.finite_toSet.eventually_cofinite_notMem.mono fun w hw => ?_)]
    obtain ⟨ρ, a, b⟩ := k w hw
    exact ⟨Z.ψ w hw, ρ, (localComponent_iff_of_not_mem_ramified Z hs hw).2 ((lz σ h w _).1 a), (localComponent_iff_of_not_mem_ramified Z hs hw).2 ((lz σ' h' w _).1 b)⟩
end UnitaryBaseChange.ConjSelfDualComponents
end
end
