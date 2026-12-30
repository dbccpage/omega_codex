import Gln.Functoriality.SmallRank.TraceFormula.JacquetLanglands.NormCharacters
import Gln.Functoriality.SmallRank.Adeles.DivisionAlgebra.ArchimedeanData
import Gln.Functoriality.SmallRank.TraceFormula.JacquetLanglands.ProductFormula
import Gln.Functoriality.SmallRank.Adeles.DivisionAlgebra.LocalAlgebras
import Gln.Functoriality.SmallRank.PadicGroups.DivisionAlgebraUnits.Topology
import Gln.Functoriality.SmallRank.Algebra.CentralSimpleAlgebras.ReducedNormAbsoluteValue
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.Basic
import Gln.Functoriality.SmallRank.TraceFormula.JacquetLanglands.LocalMatching
import Gln.Functoriality.SmallRank.TraceFormula.JacquetLanglands.Uniqueness
import Gln.Functoriality.SmallRank.Assembly.SimpleTraceFormula.LocalJacquetLanglands
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.GlobalJacquetLanglands
import Gln.Functoriality.SmallRank.PadicGroups.Characters.LinearIndependence
section
open scoped NumberField TensorProduct Topology Classical
open MeasureTheory Filter Matrix NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA rationalToAdelicGL₄)
open DefiniteUnitaryGroup (LocalAlgebraAt Spl)
open scoped DefiniteUnitaryGroup
open AutomorphyLiftingStatement (Ad)
open WeilDeligneTheory (Mat)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.JacquetLanglandsAuxiliary
section
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {B : Type} [DivisionRing B] [Algebra E B]
def aw (u : Pl E) : Eˣ →* (Fv E u)ˣ := Units.map (algebraMap E (Fv E u)).toMonoidHom
def bE : Eˣ →* Bˣ := Units.map (algebraMap E B).toMonoidHom
theorem map_sc {K R : Type} [CommRing K] [CommRing R] (f : K →+* R) (a : Kˣ) :
    GeneralLinearGroup.map f (GeneralLinearGroup.scalar (Fin n) a) =
      GeneralLinearGroup.scalar (Fin n) (Units.map f.toMonoidHom a) := Units.ext (by
  ext i j
  by_cases h : i = j <;> simp [Matrix.scalar_apply, h])
theorem sc_comm {R : Type} [CommRing R] (a : Rˣ) (x : GL (Fin n) R) :
    GeneralLinearGroup.scalar (Fin n) a * x = x * GeneralLinearGroup.scalar (Fin n) a :=
  Units.ext (Matrix.scalar_commute (a : R) (fun _ => mul_comm _ _) x.val)
theorem det_map' {K R : Type} [CommRing K] [CommRing R] (f : K →+* R) (g : GL (Fin n) K) :
    GeneralLinearGroup.det (GeneralLinearGroup.map f g) = Units.map f.toMonoidHom (GeneralLinearGroup.det g) :=
  Units.ext (by simp [RingHom.map_det])
variable (A : Arch n (E := E) B)
theorem rationalScalar_archimedean (a : Eˣ) (i : A.I) :
    (rationalUnits A (bE a)).1 i = GeneralLinearGroup.scalar (Fin n) (Units.map (A.φ i).toMonoidHom a) :=
  Units.ext (A.scal i a)
theorem rationalScalar_finite (a : Eˣ) : (rationalUnits A (bE a)).2 = Units.map (algebraMap E (Ad E ⊗[E] B)).toMonoidHom a := Units.ext (by
  show (1 : Ad E) ⊗ₜ[E] algebraMap E B a.val = algebraMap E _ a.val
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
    TensorProduct.tmul_smul, TensorProduct.smul_tmul'])
theorem rationalScalar_comm_divisionAlgebra (a : Eˣ) (x : DivisionAlgebraAdelicUnits A) : rationalUnits A (bE a) * x = x * rationalUnits A (bE a) :=
  Prod.ext (funext fun i => by
    show (rationalUnits A (bE a)).1 i * x.1 i = x.1 i * (rationalUnits A (bE a)).1 i
    rw [rationalScalar_archimedean, sc_comm]) (by
    show (rationalUnits A (bE a)).2 * x.2 = x.2 * (rationalUnits A (bE a)).2
    rw [rationalScalar_finite]
    exact Units.ext (Algebra.commutes _ _))
theorem rationalScalar_comm_generalLinear (a : Eˣ) (x : GA E (Fin n)) : rationalToAdelicGL₄ E (Fin n) (GeneralLinearGroup.scalar _ a) * x =
    x * rationalToAdelicGL₄ E (Fin n) (GeneralLinearGroup.scalar _ a) :=
  Prod.ext (Prod.ext (funext fun i => by
    show GeneralLinearGroup.map _ _ * x.1.1 i = x.1.1 i * GeneralLinearGroup.map _ _
    rw [map_sc, sc_comm]) (funext fun i => by
    show GeneralLinearGroup.map _ _ * x.1.2 i = x.1.2 i * GeneralLinearGroup.map _ _
    rw [map_sc, sc_comm])) (by
    show GeneralLinearGroup.map _ _ * x.2 = x.2 * GeneralLinearGroup.map _ _
    rw [map_sc, sc_comm])
theorem component_map_algebraMap_unit (u : Pl E) (a : Eˣ) : prB u (Units.map (algebraMap E (Ad E ⊗[E] B)).toMonoidHom a) =
    Units.map (algebraMap (Fv E u) (LocalAlgebraAt B u)).toMonoidHom (aw u a) := Units.ext (by
  show DefiniteUnitaryGroup.pr B u (algebraMap E _ a.val) = algebraMap (Fv E u) (LocalAlgebraAt B u) (algebraMap E _ a.val)
  rw [AlgHom.commutes]
  rfl)
theorem cp_ratG_scalar (u : Pl E) (a : Eˣ) : cp u (rationalToAdelicGL₄ E (Fin n) (GeneralLinearGroup.scalar _ a)).2 =
    GeneralLinearGroup.scalar _ (aw u a) := by
  show GeneralLinearGroup.map _ (GeneralLinearGroup.map _ _) = _
  rw [map_sc, map_sc]
  rfl
theorem spl_sc {u : Pl E} (ψ : Spl B n u) (x : (Fv E u)ˣ) :
    spl ψ (Units.map (algebraMap (Fv E u) (LocalAlgebraAt B u)).toMonoidHom x) = GeneralLinearGroup.scalar _ x := Units.ext (by
  show ψ (algebraMap _ _ x.val) = Matrix.scalar _ x.val
  rw [AlgEquiv.commutes]
  rfl)
theorem iI_ratB_eq_ratG_scalar [IsTotallyComplex E] (a : Eˣ) :
    iI A (rationalUnits A (bE a)).1 = (rationalToAdelicGL₄ E (Fin n) (GeneralLinearGroup.scalar _ a)).1 := by
  refine Prod.ext (funext fun w => (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2).elim)
    (funext fun w => ?_)
  have hm : InfinitePlace.mk (A.φ (A.ix w)) = w.1 := (A.bij.2 w.1).choose_spec
  have hm2 : InfinitePlace.mk (AutomorphicRepresentationsGL.coE w) = w.1 := InfinitePlace.mk_embedding w.1
  show (if A.φ (A.ix w) = AutomorphicRepresentationsGL.coE w then _ else _) = GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE w) _
  rw [map_sc]
  split_ifs with h
  · rw [rationalScalar_archimedean, h]
  · rw [rationalScalar_archimedean, map_sc]
    rcases InfinitePlace.mk_eq_iff.1 (hm.trans hm2.symm) with e | e
    · exact absurd e h
    · congr 1
      refine Units.ext ?_
      simp [← e, ComplexEmbedding.conjugate_coe_eq]
theorem continuous_det_rank_one {v : Pl E} : Continuous (GeneralLinearGroup.det : GLv (Fin 1) v → (Fv E v)ˣ) :=
  Units.continuous_iff.2 ⟨Continuous.matrix_det Units.continuous_val,
    Continuous.matrix_det (Units.continuous_val.comp continuous_inv)⟩
theorem continuous_scalar_generalLinearGroup {v : Pl E} : Continuous (GeneralLinearGroup.scalar (Fin n) : (Fv E v)ˣ → GLv (Fin n) v) :=
  Continuous.units_map _ (show Continuous fun a : Fv E v => Matrix.diagonal fun _ : Fin n => a from
    Continuous.matrix_diagonal (continuous_pi fun _ => continuous_id))
theorem continuous_unitsMap_algebraMap (u : Pl E) : Continuous (Units.map (algebraMap (Fv E u) (LocalAlgebraAt B u)).toMonoidHom) :=
  Continuous.units_map _ (continuous_algebraMap _ _)
theorem denseRange_units_to_completions (hS : Soft E 1) (S : Finset (Pl E)) : DenseRange fun (a : Eˣ) (u : S) => aw u.1 a := by
  let δ : (∀ u : S, GLv (Fin 1) u.1) → ∀ u : S, (Fv E u.1)ˣ := fun g u => GeneralLinearGroup.det (g u)
  have cδ : Continuous δ := continuous_pi fun u => continuous_det_rank_one.comp (continuous_apply u)
  have sδ : Function.Surjective δ := fun t => ⟨fun u => GeneralLinearGroup.scalar _ (t u), funext fun u =>
    Units.ext (by simp [δ, GeneralLinearGroup.scalar])⟩
  refine Dense.mono (Set.range_subset_iff.2 fun γ => ⟨GeneralLinearGroup.det γ, funext fun u => ?_⟩)
    (sδ.denseRange.comp (hS.wa S) cδ)
  show _ = GeneralLinearGroup.det (GeneralLinearGroup.map _ (GeneralLinearGroup.map _ γ))
  rw [det_map', det_map']
  rfl
end
end SimpleTraceFormula.JacquetLanglandsAuxiliary
namespace SimpleTraceFormula.GlobalJacquetLanglandsLemmas
open JacquetLanglandsAuxiliary
theorem cen : CentralElementsMatch := by
  intro hS n E _ _ _ B _ _ _ A S hn hc hf hdiv hspl fr e he w
  let x0 : ∀ u : S, (Fv E u.1)ˣ := Pi.mulSingle w (SymplecticTransfer.unif w.1)
  let ι : Eˣ → ∀ u : S, (Fv E u.1)ˣ := fun a u => aw u.1 a
  let Φ : (∀ u : S, (Fv E u.1)ˣ) → ∀ u : S, (LocalAlgebraAt B u.1)ˣ := fun t u =>
    Units.map (algebraMap (Fv E u.1) (LocalAlgebraAt B u.1)).toMonoidHom (t u)
  let Ψ : (∀ u : S, (Fv E u.1)ˣ) → ∀ u : S, GLv (Fin n) u.1 := fun t u => GeneralLinearGroup.scalar _ (t u)
  have cΦ : Continuous Φ := continuous_pi fun u => (continuous_unitsMap_algebraMap u.1).comp (continuous_apply u)
  have cΨ : Continuous Ψ := continuous_pi fun u => continuous_scalar_generalLinearGroup.comp (continuous_apply u)
  have e1 : Pi.mulSingle w (LocalJacquetLanglandsExistence.zD w.1 (LocalAlgebraAt B w.1)) = Φ x0 := funext fun u =>
    (Pi.apply_mulSingle (fun u : S => Units.map (algebraMap (Fv E u.1) (LocalAlgebraAt B u.1)).toMonoidHom)
      (fun _ => map_one _) w (SymplecticTransfer.unif w.1) u).symm
  have e2 : Pi.mulSingle w (LocalJacquetLanglandsExistence.uniformizerScalar₂ w.1 n) = Ψ x0 := funext fun u =>
    (Pi.apply_mulSingle (fun u : S => GeneralLinearGroup.scalar (Fin n) (R := Fv E u.1))
      (fun _ => map_one _) w (SymplecticTransfer.unif w.1) u).symm
  refine ⟨comap ι (𝓝 x0), fun a => rationalUnits A (bE a), fun a => rationalToAdelicGL₄ E (Fin n) (GeneralLinearGroup.scalar _ a), ?_,
    fun a => ⟨Subgroup.mem_sup_left ⟨_, rfl⟩, Subgroup.mem_sup_left ⟨_, rfl⟩, rationalScalar_comm_divisionAlgebra A a, rationalScalar_comm_generalLinear a, ?_⟩, ?_, ?_⟩
  · refine comap_neBot_iff.2 fun t ht => ?_
    obtain ⟨y, hy, a, rfl⟩ := mem_closure_iff_nhds.1 (denseRange_units_to_completions (hS E 1) S x0) t ht
    exact ⟨a, hy⟩
  · refine Prod.ext ?_ (Subtype.ext ((hS E n).ext _ _ fun v => ?_))
    · rw [fr.inf, (he _).1]
      exact iI_ratB_eq_ratG_scalar A a
    · by_cases hv : v ∈ S
      · have m : ∀ x : FiniteAdelicGLAwayFrom₂ n S, cp v x.1 = 1 := fun x => by
          have := x.2
          simp only [FiniteAdelicGLAwayFrom₂, Subgroup.mem_iInf] at this
          exact this v hv
        rw [m, m]
      · rw [fr.fin _ v hv, (he _).2.1 v hv, rationalScalar_finite, component_map_algebraMap_unit, spl_sc, cp_ratG_scalar]
  · have : (fun a => (fr.e (rationalUnits A (bE a))).2) = Φ ∘ ι := funext fun a => funext fun u => by
      rw [fr.ram, rationalScalar_finite, component_map_algebraMap_unit]
      rfl
    rw [this, e1]
    exact (cΦ.tendsto x0).comp tendsto_comap
  · have : (fun a => (e (rationalToAdelicGL₄ E (Fin n) (GeneralLinearGroup.scalar _ a))).2) = Ψ ∘ ι := funext fun a => funext fun u => by
      rw [(he _).2.2, cp_ratG_scalar]
      rfl
    rw [this, e2]
    exact (cΨ.tendsto x0).comp tendsto_comap
end SimpleTraceFormula.GlobalJacquetLanglandsLemmas
end
end
section
open scoped NumberField TensorProduct
open Matrix NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA rationalToAdelicGL₄ IdeleGroup₃ ev abI adelicDet RP CP)
open DefiniteUnitaryGroup (LocalAlgebraAt reducedNorm₂)
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace SimpleTraceFormula.GlobalJacquetLanglandsLemmas.ProductFormulaDeterminant
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
  {B : Type} [DivisionRing B] [Algebra E B] [FiniteDimensional E B] (A : Arch n (E := E) B)
theorem norm_generalLinear_det_placeConj (i : A.I) (g : GL (Fin n) ℂ) :
    ‖(GeneralLinearGroup.det (DivisionAlgebraAdeles.sw A i g)).val‖ = ‖g.val.det‖ := by
  unfold DivisionAlgebraAdeles.sw; split_ifs
  · rfl
  · show ‖(g.val.map (starRingEnd ℂ)).det‖ = _
    rw [show ((g : Matrix (Fin n) (Fin n) ℂ).map (starRingEnd ℂ)).det = starRingEnd ℂ (g : Matrix (Fin n) (Fin n) ℂ).det
      from ((starRingEnd ℂ).map_det _).symm, RCLike.norm_conj]
variable [Algebra.IsCentral E B] (hn : 0 < n) (hd : Module.finrank E B = n ^ 2)
include hn hd
theorem det_psi (i : A.I) (b : B) : (A.ψ i b).det = A.φ i (reducedNorm₂ n E b) := by
  obtain ⟨Ψ, hΨ⟩ := DefiniteUnitaryGroup.complex_splitting_of_matrix_embedding hn hd (A.φ i) (A.ψ i) (A.scal i)
  letI := (A.φ i).toAlgebra
  have := (DefiniteUnitaryGroup.isPrd_charpoly_and_reducedNorm_eq_det (DefiniteUnitaryGroup.unit_n E ℂ hn) Ψ ((1 : ℂ) ⊗ₜ[E] b)).2
  rw [DefiniteUnitaryGroup.reducedNorm_one_tmul hn hd, hΨ, one_smul] at this
  exact this.symm
theorem reducedNorm_mul₄ (x y : B) : reducedNorm₂ n E (x * y) = reducedNorm₂ n E x * reducedNorm₂ n E y := by
  have e := DefiniteUnitaryGroup.reducedNorm_mul_baseChange (A := E) hn hd ((1 : E) ⊗ₜ[E] x) ((1 : E) ⊗ₜ[E] y)
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, DefiniteUnitaryGroup.reducedNorm_one_tmul hn hd, DefiniteUnitaryGroup.reducedNorm_one_tmul hn hd, DefiniteUnitaryGroup.reducedNorm_one_tmul hn hd] at e
  simpa using e
theorem reducedNorm_one : reducedNorm₂ n E (1 : B) = 1 := by
  have e := DefiniteUnitaryGroup.reducedNorm_algebraMap₃ (A := E) (B := B) hn hd 1
  rw [map_one, Algebra.TensorProduct.one_def, DefiniteUnitaryGroup.reducedNorm_one_tmul hn hd] at e
  simpa using e
def nu (b : Bˣ) : Eˣ := ⟨reducedNorm₂ n E b.val, reducedNorm₂ n E b⁻¹.val,
  by rw [← reducedNorm_mul₄ hn hd, b.mul_inv, reducedNorm_one hn hd], by rw [← reducedNorm_mul₄ hn hd, b.inv_mul, reducedNorm_one hn hd]⟩
end SimpleTraceFormula.GlobalJacquetLanglandsLemmas.ProductFormulaDeterminant
end
end
section
open scoped NumberField TensorProduct
open Matrix NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA rationalToAdelicGL₄ IdeleGroup₃ ev abI adelicDet RP CP)
open DefiniteUnitaryGroup (LocalAlgebraAt reducedNorm₂)
open scoped DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.GlobalJacquetLanglandsLemmas
open ProductFormulaDeterminant
theorem auxiliaryProperty₅ : ReducedNormProductFormula := by
  intro n E _ _ _ B _ _ _ A S h1 hc hd hS hsp fr b hb
  have hn : 0 < n := by omega
  have hR : IsEmpty (RP E) :=
    ⟨fun w => (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1)) w.2⟩
  have sf := sfb soft n E B A S h1 hc hd hS hsp
  rw [← AutomorphicRepresentationsGL.ideleNorm_principal_eq_one (nu hn hd b)]
  apply ideleNorm_congr
  · intro w; exact (IsEmpty.false w).elim
  · intro w
    simp only [adelicDet, fr.inf, DivisionAlgebraAdeles.archimedeanInclusion_eq]
    rw [norm_generalLinear_det_placeConj]
    show ‖(A.ψ (A.ix w) b.val).det‖ = ‖AutomorphicRepresentationsGL.coE w (reducedNorm₂ n E b.val)‖
    rw [det_psi A hn hd, AutomorphicRepresentationsGL.norm_complexEmbedding_eq_place, ← InfinitePlace.apply]
    conv_rhs => rw [← DivisionAlgebraAdeles.placeOfIndex_index A w]
    rfl
  · intro v
    simp only [adelicDet]
    rw [ev_det]
    by_cases hv : v ∈ S
    · rw [Glob.component_awayFrom_eq_one _ hv]
      have hn1 := hb ⟨v, hv⟩
      rw [fr.ram] at hn1
      change ‖Algebra.norm (Fv E v) ((1 : Fv E v) ⊗ₜ[E] b.val)‖ = 1 at hn1
      have := sf.2.2.2.1 v
      obtain ⟨hc', hf'⟩ := sf.2.2.2.2.1 v
      have p := LocalJacquetLanglandsExistence.DivisionAlgebraHypotheses.pw ⟨hn, hS v hv, hc', hf'⟩ ((1 : Fv E v) ⊗ₜ[E] b.val)
      rw [DefiniteUnitaryGroup.reducedNorm_one_tmul hn hd] at p
      rw [← p, norm_pow] at hn1
      have e1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').1 hn1
      simp only [Units.val_one, Matrix.det_one, norm_one]
      exact e1.symm
    · rw [fr.fin _ v hv]
      show ‖(fr.ψ v hv ((1 : Fv E v) ⊗ₜ[E] b.val)).det‖ = _
      rw [← (DefiniteUnitaryGroup.isPrd_charpoly_and_reducedNorm_eq_det (DefiniteUnitaryGroup.unit_n E _ hn) (fr.ψ v hv) _).2, DefiniteUnitaryGroup.reducedNorm_one_tmul hn hd]
      rfl
end SimpleTraceFormula.GlobalJacquetLanglandsLemmas
end
end
section
open scoped NumberField TensorProduct Topology Classical
open MeasureTheory Filter Matrix
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA finitePlaceEmbeddingGL Cusp abI adelicDet rationalToAdelicGL₄)
open DefiniteUnitaryGroup (LocalAlgebraAt Spl)
open scoped DefiniteUnitaryGroup
open WeilDeligneTheory (Mat)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
noncomputable section
namespace SimpleTraceFormula
open LocalHarmonicAnalysis SymplecticTransfer TensorTestFunction JacquetLanglandsIdentity LocalJacquetLanglandsExistence GlobalJacquetLanglandsLemmas
set_option linter.unusedVariables false in
theorem globalJacquetLanglandsTransfer_of_local : AutomorphicRepresentationsGL.StrongMultiplicityOne₃ → AdelicGroupProperties → SmoothedCuspFormsBounded₂ → CuspidalModelComparison → DivisionIdeleGroupProperties → DivisionAlgebraUnitsProperties → EllipticElementsEmbed → SupercuspidalCoefficients → MatchingFunctionsIntegralEq → FiniteMultiplicityAwayFromS → JacquetLanglandsComponentIdentity → LocalJacquetLanglandsTransfer → GlobalJacquetLanglandsTransfer := by
  intro smo soft smt brg sfb _ _ _ clozel_harris_taylor finb jacquetLanglands_component_identity jl n E _ _ _ B _ _ _ A S hn cen dim dv sp h2 μ' D' hμ' hD'
  have sf := soft E n
  have n0 : 0 < n := by omega
  have : NeZero n := ⟨n0.ne'⟩
  have c0 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have := sf.lgA
  have := sf.lgI
  have := sf.lgS S
  have := sf.hasCompactOpenSubgroupBasis_local
  have := sf.cnt (Real.log 2)
  obtain ⟨⟨fr⟩, _, _, _, cd, uh, uw, _, dB, -, ⟨D₀, -, ⟨Q, hQ, sQ⟩, fd₀⟩, -, wa, sn⟩ := sfb n E B A S hn cen dim dv sp
  have := uh μ' hμ'
  replace hD' : IsFundamentalDomain (RationalUnitsLattice A) D' μ' := hD'
  obtain ⟨e, he⟩ := adelicSplittingAtS_holds soft E n S
  obtain ⟨μ, _⟩ : ∃ μ : Measure (GA E (Fin n)), IsTwoSidedHaarMeasure μ := ⟨Measure.haar, sf.uhA _ inferInstance⟩
  obtain ⟨D, hD⟩ := (sf.fd n0 _ c0 μ inferInstance).1
  choose m hm using fun w : S => (⟨Measure.haar, sf.localHaarTwoSided _ _ inferInstance⟩ : ∃ m : Measure (GLv (Fin n) w.1), IsTwoSidedHaarMeasure m)
  choose m' hm' using fun w : S => (⟨Measure.haar, uw _ w.2 _ inferInstance⟩ : ∃ m : Measure (LocalAlgebraAt B w.1)ˣ, IsTwoSidedHaarMeasure m)
  have c : Cx hD' fr e hD := ⟨hn, sf, he, fun w => ⟨n0, dv _ w.2, (cd _).1, (cd _).2⟩, dB,
    compactApproximateIdentity_of_cocompact hD' dB (fd₀ μ') hQ sQ, compactApproximateIdentity_of_smoother _ hD (sf.disc n0 _ c0) ((sf.fd n0 _ c0 μ inferInstance).2 D hD)
      (CuspidalSpectrum.smoother sf (smt E n _ μ D hD n0 c0)), brg, wa, sn, auxiliaryProperty₅ n E B A S hn cen dim dv sp fr, pfg, normCharacter₂, jl,
    GlobalJacquetLanglandsLemmas.cen soft n E B A S hn cen dim dv sp fr e he⟩
  have y : GlobalJacquetLanglandsLemmas.Cy hD' fr e hD m m' := ⟨clozel_harris_taylor, Fintype.one_lt_card_iff_nontrivial.1 (by rw [Fintype.card_coe]; exact h2),
    finb n E B A S hn cen dim dv sp μ' D' hD' fr, fun X nt f f' p =>
      jacquetLanglands_component_identity n E B A S hn cen dim dv sp μ' D' hD' fr e he μ D hD m m' (fun _ => inferInstance) (fun _ => inferInstance) X nt
        f f' p.1 p.2.1 (.inl p.2.2)⟩
  exact ⟨fun _ => GlobalJacquetLanglandsLemmas.up c y, fun _ => GlobalJacquetLanglandsLemmas.down c y, fun _ _ => GlobalJacquetLanglandsLemmas.uniq c y smo⟩
end SimpleTraceFormula
end
end
section
namespace SimpleTraceFormula
theorem globalJacquetLanglandsTransfer_of (h : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (gl : BaseChangeAndInduction.Glob) : GlobalJacquetLanglandsTransfer := globalJacquetLanglandsTransfer_of_local (strongMultiplicityOne_of_isobaric₄ h gl) soft smoothedCuspFormsBounded₂_holds cuspidalModelComparison_holds divisionIdeleGroupProperties_holds div emb supercuspidalCoefficients_holds
  conjugation_charts_hold finiteMultiplicityAwayFromS_holds (jacquetLanglandsComponentIdentity_of_smo (strongMultiplicityOne_of_isobaric₄ h gl)) (localJacquetLanglandsTransfer_of h gl)
theorem main_free : TraceCalculus ∧ TwistedKernelTraceFormula ∧ AdmissibleTestFunctions ∧ IsotypicSeparation ∧ QuotientIntegralExistence ∧ QuotientIntegralTransport ∧ QuotientIntegralProduct ∧ OrbitalIntegralCyclicShift ∧ GeometricSideExpansion ∧ SmoothOperatorCalculus ∧ SmoothRepFamilyProperty ∧ TraceClassFactorisation ∧ SimpleSupercuspidalProperties ∧ IwahoriDoubleCosetTrace ∧ IwahoriBruhatDecomposition ∧ WeylConeCharacterIndependence ∧
    ConjugationProperFinitePlace ∧ SupercuspidalCoefficients ∧ DivisionAlgebraUnitsProperties ∧ EllipticElementsEmbed ∧ MatchingFunctionsIntegralEq ∧ AlbertBrauerHasseNoether ∧ GlobalDivisionAlgebraExists ∧ AdelicGroupProperties ∧ SmoothedCuspFormsBounded₂ ∧ CuspidalModelComparison ∧ AdelicToriProperties ∧ ArchimedeanDataExist₂ ∧ DivisionIdeleGroupProperties ∧ FiniteMultiplicityAwayFromS ∧ JacquetLanglandsGeometricSidesEqual ∧ SupercuspidalGlobalises ∧ LocalTwistedCentraliserProperties ∧ BaseChangeDescentAtOne ∧
    Elem ∧ LF ∧ UnitFundamentalLemma ∧ GeometricSidesAgree ∧ IrreducibleIsotypicUnderFactor ∧ PrimeCyclicExtensionProperties ∧ BaseChangeAndInduction.SupercuspidalGlobalisation :=
  ⟨traceCalculus_holds, twistedKernelTraceFormula_holds, adm, sep, qm', qt, qp, qs, geo, operatorDatum, ind, fac traceCalculus_holds, simpleSupercuspidal_types, iwahoriDoubleCosetTrace_holds, iwahoriBruhat, cone, conjugationProperFinitePlace_holds, supercuspidalCoefficients_holds, div, emb,
    conjugation_charts_hold, albert_brauer_hasse_noether, aux, soft, smoothedCuspFormsBounded₂_holds, cuspidalModelComparison_holds, AP_holds, arb, divisionIdeleGroupProperties_holds, finiteMultiplicityAwayFromS_holds, jacquetLanglandsGeometricSidesEqual_holds, supercuspidalGlobalises_holds, localTwistedProperness_holds,
    desc1, Elem_holds, local_field_facts_hold, unitFundamentalLemma_holds, geometricComparison_holds, res, eta, supercuspidalGlobalisation_holds₄⟩
theorem main (h : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (px : BaseChangeAndInduction.PoleOrderAtOneComparison) (gl : BaseChangeAndInduction.Glob) (ex : BaseChangeAndInduction.LocalExponentBounds) : I1 ∧ LocalJacquetLanglandsTransfer ∧ GlobalJacquetLanglandsTransfer :=
  ⟨I1_of h px gl ex, localJacquetLanglandsTransfer_of h gl, globalJacquetLanglandsTransfer_of h gl⟩
end SimpleTraceFormula
end
