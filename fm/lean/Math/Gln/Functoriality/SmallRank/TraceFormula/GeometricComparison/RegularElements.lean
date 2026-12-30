import Gln.Functoriality.SmallRank.TraceFormula.GeometricComparison.AdelicEmbedding
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.AdelicGeneralLinearGroup
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.QuotientIntegrals
import Gln.Functoriality.SmallRank.TraceFormula.GeometricComparison.Statement
section
open scoped NumberField Topology Classical
open MeasureTheory Filter Matrix Polynomial NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv toV)
open AutomorphicRepresentationsGL (GA rationalToAdelicGL₄ scA aI)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.GeometricComparison
theorem sep_map {K K' : Type} [Field K] [Field K'] {n : ℕ} (f : K →+* K') (γ : GL (Fin n) K)
    (h : γ.val.charpoly.Separable) : (GeneralLinearGroup.map f γ).val.charpoly.Separable := by
  rw [show (GeneralLinearGroup.map f γ).val = γ.val.map f from rfl, Matrix.charpoly_map]; exact h.map
theorem charpoly_generalLinearGroup_map {K K' : Type} [Field K] [Field K'] {n : ℕ} (f : K →+* K') (γ : GL (Fin n) K) :
    (GeneralLinearGroup.map f γ).val.charpoly = γ.val.charpoly.map f := by
  rw [show (GeneralLinearGroup.map f γ).val = γ.val.map f from rfl, Matrix.charpoly_map]
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  {σ : L ≃ₐ[F] L} {m n : ℕ} {T N : Finset (Pl F)} (b : BaseChangeDecomposition σ m n T N)
variable (hAP : AdelicToriProperties) (hn : 0 < n) {γ : GL (Fin n) F} (hγ : γ.val.charpoly.Separable)
include hAP hn hγ
theorem rational_fst_component_proper_and_centralizer_comm : IsTwistedConjProperMod (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).1.1).subtype id (b.eF (rationalToAdelicGL₄ F _ γ)).1.1 ∧
    ∀ x ∈ ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).1.1, ∀ y ∈ ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).1.1, x * y = y * x := by
  have h1 := (hAP F n hn).2.1 (b.eF (rationalToAdelicGL₄ F _ γ)).1.1.1 (fun w => by rw [b.F_inf]; exact sep_map _ γ hγ)
    (fun w => by rw [b.F_inf]; exact sep_map _ γ hγ)
  have h2 : ∀ u : T, (((b.eF (rationalToAdelicGL₄ F _ γ)).1.1.2 u).val.charpoly.Separable) := fun u => by
    rw [b.F_T, component_rational_eq_map]; exact sep_map _ γ hγ
  exact ⟨ProperConjugation.prp_centralizer_prod h1.1 (ProperConjugation.prp_centralizer_pi fun u => ProperConjugation.isTwistedConjProperMod_of_separable hn (h2 u)),
    ProperConjugation.comm_prod h1.2.1 (ProperConjugation.comm_pi fun u => ProperConjugation.elementCentralizer_comm_of_separable hn (h2 u))⟩
theorem B_sep (u : N) : ((b.eF (rationalToAdelicGL₄ F _ γ)).1.2 u).val.charpoly.Separable := by
  rw [b.F_N, component_rational_eq_map]; exact sep_map _ γ hγ
theorem rational_away_component_hasCharpoly : HasCharpolyAwayFrom (T ∪ N) (b.eF (rationalToAdelicGL₄ F _ γ)).2.1 γ.val.charpoly := fun w hw => by
  rw [b.F_S _ w hw, component_rational_eq_map, charpoly_generalLinearGroup_map]
theorem C_eval : γ.val.charpoly.eval 0 ≠ 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero]
  intro h
  have := Matrix.det_eq_sign_charpoly_coeff γ.val
  rw [h, mul_zero] at this
  exact γ.isUnit.map (Matrix.detMonoidHom) |>.ne_zero this
theorem prp_and_comm_centralizer_rational_snd : IsTwistedConjProperMod (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).2).subtype id (b.eF (rationalToAdelicGL₄ F _ γ)).2 ∧
    ∀ x ∈ ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).2, ∀ y ∈ ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).2, x * y = y * x := by
  have := (hAP F n hn).1 (T ∪ N) _ _ hγ (C_eval hAP hn hγ) (rational_away_component_hasCharpoly b hAP hn hγ)
  exact ⟨this.1, this.2.2.1⟩
end SimpleTraceFormula.GeometricComparison
end
end
section
open scoped Topology ENNReal
open MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.GeometricComparison
open Subgroup (mem_centralizer_singleton_iff)
section tor
variable {G A C ι : Type} {B : ι → Type} [Group G] [Group A] [Group C] [∀ u, Group (B u)] [TopologicalSpace G]
  [TopologicalSpace A] [TopologicalSpace C] [∀ u, TopologicalSpace (B u)] [IsTopologicalGroup G]
  [IsTopologicalGroup A] [IsTopologicalGroup C] [∀ u, IsTopologicalGroup (B u)]
  (e : G ≃ₜ* (A × ∀ u, B u) × C) (g : G)
def sT : ElementCentralizer g ≃ₜ* (ElementCentralizer (e g).1.1 × ∀ u, ElementCentralizer ((e g).1.2 u)) × ElementCentralizer (e g).2 where
  toFun t := by
    have h : e t * e g = e g * e t := by rw [← map_mul, ← map_mul, mem_centralizer_singleton_iff.1 t.2]
    exact ((⟨(e t).1.1, mem_centralizer_singleton_iff.2 (congrArg (·.1.1) h)⟩,
      fun u => ⟨(e t).1.2 u, mem_centralizer_singleton_iff.2 (congrFun (congrArg (·.1.2) h) u)⟩),
      ⟨(e t).2, mem_centralizer_singleton_iff.2 (congrArg (·.2) h)⟩)
  invFun t := ⟨e.symm ((t.1.1.1, fun u => (t.1.2 u).1), t.2.1), mem_centralizer_singleton_iff.2 (e.injective (by
    rw [map_mul, map_mul, e.apply_symm_apply]
    exact Prod.ext (Prod.ext (mem_centralizer_singleton_iff.1 t.1.1.2)
      (funext fun u => mem_centralizer_singleton_iff.1 (t.1.2 u).2)) (mem_centralizer_singleton_iff.1 t.2.2)))⟩
  left_inv t := Subtype.ext (by simp)
  right_inv t := by simp
  map_mul' s t := by ext <;> simp
  continuous_toFun := by
    refine Continuous.prodMk (Continuous.prodMk ?_ (continuous_pi fun u => ?_)) ?_ <;>
      refine Continuous.subtype_mk ?_ _ <;> fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk (e.symm.continuous.comp ?_) _; fun_prop
theorem sT_val (t : ElementCentralizer g) : (((sT e g t).1.1 : A), fun u => ((sT e g t).1.2 u : B u), ((sT e g t).2 : C)) =
    ((e t).1.1, (e t).1.2, (e t).2) := rfl
end tor
def prodPiProdMonoidHom {TA A TC C ι : Type} {TB B : ι → Type} [Group TA] [Group A] [Group TC] [Group C] [∀ u, Group (TB u)]
    [∀ u, Group (B u)] (iA : TA →* A) (iB : ∀ u, TB u →* B u) (iC : TC →* C) :
    (TA × ∀ u, TB u) × TC →* (A × ∀ u, B u) × C :=
  (iA.prodMap (Pi.monoidHom fun u => (iB u).comp (Pi.evalMonoidHom _ u))).prodMap iC
theorem prodPiProdMonoidHom_apply {TA A TC C ι : Type} {TB B : ι → Type} [Group TA] [Group A] [Group TC] [Group C] [∀ u, Group (TB u)]
    [∀ u, Group (B u)] (iA : TA →* A) (iB : ∀ u, TB u →* B u) (iC : TC →* C) (t) :
    prodPiProdMonoidHom iA iB iC t = ((iA t.1.1, fun u => iB u (t.1.2 u)), iC t.2) := rfl
theorem isClosedEmbedding_prodPiProdMonoidHom {TA A TC C ι : Type} {TB B : ι → Type} [Group TA] [Group A] [Group TC] [Group C] [∀ u, Group (TB u)]
    [∀ u, Group (B u)] [TopologicalSpace TA] [TopologicalSpace A] [TopologicalSpace TC] [TopologicalSpace C]
    [∀ u, TopologicalSpace (TB u)] [∀ u, TopologicalSpace (B u)] {iA : TA →* A} {iB : ∀ u, TB u →* B u}
    {iC : TC →* C} (hA : Topology.IsClosedEmbedding iA) (hB : ∀ u, Topology.IsClosedEmbedding (iB u))
    (hC : Topology.IsClosedEmbedding iC) : Topology.IsClosedEmbedding (prodPiProdMonoidHom iA iB iC) :=
  (hA.prodMap (Topology.IsClosedEmbedding.piMap hB)).prodMap hC
section tr
variable {T H T' H' : Type} [Group T] [TopologicalSpace T] [MeasurableSpace T] [LG T] [Group H] [TopologicalSpace H]
  [MeasurableSpace H] [LG H] [Group T'] [TopologicalSpace T'] [MeasurableSpace T'] [LG T'] [Group H']
  [TopologicalSpace H'] [MeasurableSpace H'] [LG H']
theorem transport (hQT : QuotientIntegralTransport) (ν' : Measure T') [IsTwoSidedHaarMeasure ν'] (μ : Measure H) [IsTwoSidedHaarMeasure μ] (μ' : Measure H') [IsTwoSidedHaarMeasure μ']
    (i : T →* H) (hi : Topology.IsClosedEmbedding i) (i' : T' →* H') (hi' : Topology.IsClosedEmbedding i')
    (e : H ≃ₜ* H') (s : T ≃ₜ* T') (he : μ.map e = μ') (hs : ∀ t, e (i t) = i' (s t)) [IsTwoSidedHaarMeasure (ν'.map s.symm)]
    (F' : H' → ℂ) (hF : Measurable F') (iF : Inv i' F') :
    (Integrable (fun x => F' (e x)) (qm i (ν'.map s.symm) μ) ↔ Integrable F' (qm i' ν' μ')) ∧
      ∫ x, F' (e x) ∂qm i (ν'.map s.symm) μ = ∫ x, F' x ∂qm i' ν' μ' := by
  have h := (hQT T H (ν'.map s.symm) μ i hi T' H' ν' μ' i' hi').1 s.toHomeomorph.toMeasurableEquiv
    e.toHomeomorph.toMeasurableEquiv 1 1 one_ne_zero one_ne_zero ?_ ?_ (fun t x => by
      change e (i t * x) = i' (s t) * e x; rw [map_mul, hs]) F' hF iF
  · refine ⟨h.1, ?_⟩
    have h2 := h.2; simp only [NNReal.coe_one, Complex.ofReal_one, one_mul] at h2; exact h2
  · rw [one_smul]
    change Measure.map s (Measure.map s.symm ν') = ν'
    rw [Measure.map_map (show Measurable (s : T → T') from s.continuous.measurable)
      (show Measurable (s.symm : T' → T) from s.symm.continuous.measurable)]
    change ν'.map (s ∘ s.symm) = ν'
    rw [show (s ∘ s.symm : T' → T') = id from funext s.apply_symm_apply, Measure.map_id]
  · rw [one_smul]; exact he
end tr
end SimpleTraceFormula.GeometricComparison
end
end
section
open scoped NumberField Topology Classical ENNReal
open MeasureTheory Filter
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.GeometricComparison
theorem of_haar {X : Type} [Group X] [TopologicalSpace X] [MeasurableSpace X] [LG X] (μ : Measure X) [IsTwoSidedHaarMeasure μ]
    (ν : Measure X) [ν.IsHaarMeasure] : IsTwoSidedHaarMeasure ν := by
  have hc := Measure.isMulLeftInvariant_eq_smul ν μ
  have : NeZero (Measure.haarScalarFactor ν μ) := ⟨(Measure.haarScalarFactor_pos_of_isHaarMeasure ν μ).ne'⟩
  rw [hc]; infer_instance
theorem isTwoSidedHaarMeasure_of_measurableSpace_eq {X : Type} [Group X] [TopologicalSpace X] (M M' : MeasurableSpace X) (h : M = M')
    (μ' : @Measure X M') [@IsTwoSidedHaarMeasure X _ _ M' μ'] [@LG X _ _ M] (ν : @Measure X M) [@Measure.IsHaarMeasure X _ _ M ν] :
    @IsTwoSidedHaarMeasure X _ _ M ν := by
  subst h; exact of_haar μ' ν
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
theorem lcscGroup_away (hs : Soft F n) (T : Finset (Pl F)) : LG (G0 n T) := by
  haveI := hs.lgI; haveI := fun v : Pl F => hs.hasCompactOpenSubgroupBasis_local v
  exact { toBorelSpace := ⟨rfl⟩ }
theorem unimodular_away (hs : Soft F n) (T : Finset (Pl F)) (m₀ : MeasureTheory.Measure (G0 n T)) [m₀.IsHaarMeasure] :
    haveI := lcscGroup_away hs T; IsTwoSidedHaarMeasure m₀ := by
  haveI := lcscGroup_away hs T
  haveI := hs.lgI; haveI := fun v : Pl F => hs.hasCompactOpenSubgroupBasis_local v
  haveI := hs.uhI Measure.haar inferInstance
  haveI := fun v : T => hs.localHaarTwoSided v.1 Measure.haar inferInstance
  have h : (mG0 n T : MeasurableSpace (G0 n T)) =
      (Prod.instMeasurableSpace : MeasurableSpace (ArchimedeanGL₄ F n × ∀ u : T, GLv (Fin n) u.1)) := by
    rw [@BorelSpace.measurable_eq (ArchimedeanGL₄ F n × ∀ u : T, GLv (Fin n) u.1) _ Prod.instMeasurableSpace _]; rfl
  exact isTwoSidedHaarMeasure_of_measurableSpace_eq (mG0 n T) Prod.instMeasurableSpace h
    ((Measure.haar : Measure (ArchimedeanGL₄ F n)).prod (Measure.pi fun v : T => (Measure.haar : Measure (GLv (Fin n) v.1)))) m₀
end SimpleTraceFormula.GeometricComparison
end
end
section
open scoped Topology ENNReal
open MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.GeometricComparison
variable {H A C ι T TA TC : Type} {B TB : ι → Type} [Fintype ι]
  [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H] [Group A] [TopologicalSpace A] [MeasurableSpace A] [LG A]
  [Group C] [TopologicalSpace C] [MeasurableSpace C] [LG C] [∀ u, Group (B u)] [∀ u, TopologicalSpace (B u)]
  [∀ u, MeasurableSpace (B u)] [∀ u, LG (B u)]
  [Group T] [TopologicalSpace T] [MeasurableSpace T] [LG T] [Group TA] [TopologicalSpace TA] [MeasurableSpace TA] [LG TA]
  [Group TC] [TopologicalSpace TC] [MeasurableSpace TC] [LG TC] [∀ u, Group (TB u)] [∀ u, TopologicalSpace (TB u)]
  [∀ u, MeasurableSpace (TB u)] [∀ u, LG (TB u)]
theorem side (hQT : QuotientIntegralTransport) (hQP : QuotientIntegralProduct) (hQM : QuotientIntegralExistence) (μ : Measure H) [IsTwoSidedHaarMeasure μ] (μA : Measure A) [IsTwoSidedHaarMeasure μA]
    (μB : ∀ u, Measure (B u)) [∀ u, IsTwoSidedHaarMeasure (μB u)] (μC : Measure C) [IsTwoSidedHaarMeasure μC]
    (e : H ≃ₜ* (A × ∀ u, B u) × C) (he : μ.map e = (μA.prod (Measure.pi μB)).prod μC)
    (i : T →* H) (hi : Topology.IsClosedEmbedding i) (iA : TA →* A) (hiA : Topology.IsClosedEmbedding iA)
    (iB : ∀ u, TB u →* B u) (hiB : ∀ u, Topology.IsClosedEmbedding (iB u)) (iC : TC →* C)
    (hiC : Topology.IsClosedEmbedding iC) (s : T ≃ₜ* (TA × ∀ u, TB u) × TC) (hs : ∀ t, e (i t) = prodPiProdMonoidHom iA iB iC (s t))
    (νA : Measure TA) [IsTwoSidedHaarMeasure νA] (νB : ∀ u, Measure (TB u)) [∀ u, IsTwoSidedHaarMeasure (νB u)] (νC : Measure TC) [IsTwoSidedHaarMeasure νC]
    [IsTwoSidedHaarMeasure (((νA.prod (Measure.pi νB)).prod νC).map s.symm)]
    (θ : H →* H) (θA : A →* A) (θB : ∀ u, B u →* B u) (θC : C →* C) (cA : Continuous θA) (cB : ∀ u, Continuous (θB u))
    (cC : Continuous θC) (hθ : ∀ x, e (θ x) = ((θA (e x).1.1, fun u => θB u ((e x).1.2 u)), θC (e x).2)) (δ : H)
    (fA : ∀ t, (θA (iA t))⁻¹ * (e δ).1.1 * iA t = (e δ).1.1)
    (fB : ∀ u t, (θB u (iB u t))⁻¹ * (e δ).1.2 u * iB u t = (e δ).1.2 u)
    (fC : ∀ t, (θC (iC t))⁻¹ * (e δ).2 * iC t = (e δ).2)
    (pA : IsTwistedConjProperMod iA θA (e δ).1.1) (pB : ∀ u, IsTwistedConjProperMod (iB u) (θB u) ((e δ).1.2 u)) (pC : IsTwistedConjProperMod iC θC (e δ).2)
    (φA : A → ℂ) (φB : ∀ u, B u → ℂ) (φC : C → ℂ) (gA : Continuous φA ∧ HasCompactSupport φA)
    (gB : ∀ u, Continuous (φB u) ∧ HasCompactSupport (φB u)) (gC : Continuous φC ∧ HasCompactSupport φC) :
    Integrable (fun x => (fun y => φA (e y).1.1 * (∏ u, φB u ((e y).1.2 u)) * φC (e y).2) ((θ x)⁻¹ * δ * x))
      (qm i (((νA.prod (Measure.pi νB)).prod νC).map s.symm) μ) ∧
    TwistedOrbitalIntegral₂ i (((νA.prod (Measure.pi νB)).prod νC).map s.symm) μ θ δ
      (fun y => φA (e y).1.1 * (∏ u, φB u ((e y).1.2 u)) * φC (e y).2) =
      TwistedOrbitalIntegral₂ iA νA μA θA (e δ).1.1 φA * (∏ u, TwistedOrbitalIntegral₂ (iB u) (νB u) (μB u) (θB u) ((e δ).1.2 u) (φB u)) *
        TwistedOrbitalIntegral₂ iC νC μC θC (e δ).2 φC := by
  set FA : A → ℂ := fun y => φA ((θA y)⁻¹ * (e δ).1.1 * y)
  set FC : C → ℂ := fun y => φC ((θC y)⁻¹ * (e δ).2 * y)
  set Fb : ∀ u, B u → ℂ := fun u y => φB u ((θB u y)⁻¹ * (e δ).1.2 u * y)
  set FB : (∀ u, B u) → ℂ := fun w => ∏ u, Fb u (w u)
  have key : ∀ x, (fun y => φA (e y).1.1 * (∏ u, φB u ((e y).1.2 u)) * φC (e y).2) ((θ x)⁻¹ * δ * x) =
      (fun y : (A × ∀ u, B u) × C => FA y.1.1 * FB y.1.2 * FC y.2) (e x) := fun x => by
    simp only [map_mul, map_inv, hθ, FA, FB, Fb, FC]; rfl
  have jA := int_tw hQM νA μA iA hiA θA cA _ φA gA.1 gA.2 fA pA
  have jC := int_tw hQM νC μC iC hiC θC cC _ φC gC.1 gC.2 fC pC
  have mA : Measurable FA := (gA.1.comp (by fun_prop)).measurable
  have mC : Measurable FC := (gC.1.comp (by fun_prop)).measurable
  have mb : ∀ u, Measurable (Fb u) := fun u => ((gB u).1.comp (by fun_prop)).measurable
  have qp := hQP ι TB B νB μB iB hiB Fb (fun u => ⟨mb u, inv_tw (iB u) (θB u) _ (φB u) (fB u),
    int_tw hQM (νB u) (μB u) (iB u) (hiB u) (θB u) (cB u) _ (φB u) (gB u).1 (gB u).2 (fB u) (pB u)⟩)
    (Pi.monoidHom fun u => (iB u).comp (Pi.evalMonoidHom _ u)) (fun _ _ => rfl)
  have mB : Measurable FB := Finset.measurable_prod _ fun u _ => (mb u).comp (measurable_pi_apply u)
  have vB : Inv (Pi.monoidHom fun u => (iB u).comp (Pi.evalMonoidHom _ u)) FB := fun t w => by
    simp only [FB]; refine Finset.prod_congr rfl fun u _ => ?_
    exact inv_tw (iB u) (θB u) _ (φB u) (fB u) (t u) (w u)
  have f3 := quotient_integral_triple_prod_factor hQT νA μA iA hiA (Measure.pi νB) (Measure.pi μB) _ (Topology.IsClosedEmbedding.piMap hiB) νC μC iC hiC
    FA FB FC mA (inv_tw iA θA _ φA fA) jA mB vB qp.1 mC (inv_tw iC θC _ φC fC) jC
  have tr := transport hQT ((νA.prod (Measure.pi νB)).prod νC) μ ((μA.prod (Measure.pi μB)).prod μC) i hi
    (prodPiProdMonoidHom iA iB iC) (isClosedEmbedding_prodPiProdMonoidHom hiA hiB hiC) e s he hs (fun y : (A × ∀ u, B u) × C => FA y.1.1 * FB y.1.2 * FC y.2) ?_ ?_
  · refine ⟨?_, ?_⟩
    · simp only [key]; exact tr.1.2 f3.1
    · unfold TwistedOrbitalIntegral₂; simp only [key]; rw [tr.2]; exact f3.2.trans (by rw [qp.2])
  · exact ((mA.comp (measurable_fst.comp measurable_fst)).mul (mB.comp (measurable_snd.comp measurable_fst))).mul
      (mC.comp measurable_snd)
  · intro t y
    show FA (iA t.1.1 * y.1.1) * FB ((Pi.monoidHom fun u => (iB u).comp (Pi.evalMonoidHom _ u)) t.1.2 * y.1.2) *
      FC (iC t.2 * y.2) = _
    have iA' : Inv iA FA := inv_tw iA θA _ φA fA
    have iC' : Inv iC FC := inv_tw iC θC _ φC fC
    rw [iA', vB, iC']
end SimpleTraceFormula.GeometricComparison
end
end
section
open scoped NumberField Topology Classical
open MeasureTheory Filter Matrix Polynomial NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv toV)
open AutomorphicRepresentationsGL (GA rationalToAdelicGL₄ scA aI)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.GeometricComparison
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  {σ : L ≃ₐ[F] L} {m n : ℕ} {T N : Finset (Pl F)} (b : BaseChangeDecomposition σ m n T N)
theorem decomposition_twistedNorm (d : ℕ) (x : GA L (Fin n)) : b.eL (nrm (th σ n) d x) =
    ((nrm (GeometricComparison.shift (G0 n T) m) d (b.eL x).1.1, fun u => nrm ((b.le u).θ n) d ((b.eL x).1.2 u)), nrm b.θS d (b.eL x).2) := by
  have h1 := nrm_map (th σ n) (GeometricComparison.shift (G0 n T) m) (((MonoidHom.fst _ _).comp (MonoidHom.fst _ _)).comp
    b.eL.toMulEquiv.toMonoidHom) (fun x => by simp only [MonoidHom.comp_apply]; erw [th_apply, b.cj]; rfl) d x
  have h2 := fun u : N => nrm_map (th σ n) ((b.le u).θ n) (((Pi.evalMonoidHom _ u).comp ((MonoidHom.snd _ _).comp
    (MonoidHom.fst _ _))).comp b.eL.toMulEquiv.toMonoidHom) (fun x => by simp only [MonoidHom.comp_apply]; erw [th_apply, b.cj]; rfl) d x
  have h3 := nrm_map (th σ n) b.θS ((MonoidHom.snd _ _).comp b.eL.toMulEquiv.toMonoidHom)
    (fun x => by simp only [MonoidHom.comp_apply]; erw [th_apply, b.cj]; rfl) d x
  exact Prod.ext (Prod.ext h1 (funext h2)) h3
theorem a_cen {K : Type} [Field K] [NumberField K] (t : ℝ) (k : ℤ) (g : GA K (Fin n)) :
    Commute ((scA (aI t) : GA K (Fin n)) ^ k) g := (commute_scalarIdele _ g).zpow_left k
theorem nrm_δL (hσ : orderOf σ = m + 1) (hext : ∀ g g' : GF F n, (∀ v, cp v g = cp v g') → g = g')
    (γ : GL (Fin n) F) (δ : GL (Fin n) L)
    (hδ : nrm (GeneralLinearGroup.map σ.toRingHom) (m + 1) δ = GeneralLinearGroup.map (algebraMap F L) γ) (c : ℝ) (k : ℤ) :
    nrm (th σ n) (m + 1) (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k) = iota b (rationalToAdelicGL₄ F _ γ * scA (aI ((m + 1) * c)) ^ k) := by
  rw [nrm_mul_cen _ _ _ _ (by rw [map_zpow, th_a]) (a_cen c k), map_mul, map_zpow, iota_rat,
    show ((m : ℝ) + 1) * c = ((m + 1 : ℕ) : ℝ) * c by push_cast; ring, scalarIdele_natCast_mul, map_pow, iota_a b hext,
    ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, mul_comm k]
  congr 1
  rw [← nrm_map (GeneralLinearGroup.map σ.toRingHom) (th σ n) (rationalToAdelicGL₄ L (Fin n)) (fun x => (th_rat x).symm), hδ]
section hlp
variable {T' H : Type} [Group T'] [TopologicalSpace T'] [MeasurableSpace T'] [Group H] [TopologicalSpace H]
  [MeasurableSpace H] [IsTopologicalGroup H]
theorem isTwistedConjProperMod_mul_of_commute (i : T' →* H) (γ z : H) (hz : ∀ g, Commute z g) (h : IsTwistedConjProperMod i id γ) : IsTwistedConjProperMod i id (γ * z) := fun Q hQ => by
  refine cptMod_mono (fun x (hx : x⁻¹ * (γ * z) * x ∈ Q) => ?_) (h _ (hQ.image (continuous_mul_const z⁻¹)))
  refine ⟨x⁻¹ * (γ * z) * x, hx, ?_⟩
  simp only [id]
  rw [show x⁻¹ * (γ * z) * x = x⁻¹ * γ * x * z by simp only [mul_assoc]; rw [(hz x).eq]]; group
theorem fix_cen (t γ z : H) (hz : ∀ g, Commute z g) (h : Commute t γ) : t⁻¹ * (γ * z) * t = γ * z := by
  simp only [mul_assoc]; rw [(hz t).eq, ← mul_assoc γ t z, ← h.eq]; group
theorem comm_of_cen (x γ z : H) (hz : ∀ g, Commute z g) (h : Commute x (γ * z)) : Commute x γ := by
  have := h.eq; simp only [mul_assoc] at this; rw [(hz x).eq, ← mul_assoc, ← mul_assoc] at this
  exact mul_right_cancel this
end hlp
end SimpleTraceFormula.GeometricComparison
end
end
section
open scoped NumberField Topology Classical
open MeasureTheory Filter Matrix Polynomial NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv toV)
open AutomorphicRepresentationsGL (GA rationalToAdelicGL₄ scA aI)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.GeometricComparison
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  {σ : L ≃ₐ[F] L} {m n : ℕ} {T N : Finset (Pl F)} (b : BaseChangeDecomposition σ m n T N)
def Psi (m₀ : Measure (G0 n T)) (φ₀ : Fin (m + 1) → G0 n T → ℂ) (f : ∀ u : N, GLv (Fin n) u.1 → ℂ) (y : GA F (Fin n)) : ℂ :=
  cvF m₀ m φ₀ (b.eF y).1.1 * (∏ u, f u ((b.eF y).1.2 u)) * one (T ∪ N) (b.eF y).2
theorem cen_comp {G : Type} [Group G] {X Y Z : Type} [Group X] [Group Y] [Group Z] (e : G ≃* (X × Y) × Z) (z : G)
    (hz : ∀ g, Commute z g) : (∀ w, Commute (e z).1.1 w) ∧ (∀ w, Commute (e z).1.2 w) ∧ ∀ w, Commute (e z).2 w := by
  have h : ∀ y, Commute (e z) y := fun y => by
    have := (hz (e.symm y)).map e.toMonoidHom; simpa using this
  refine ⟨fun w => ?_, fun w => ?_, fun w => ?_⟩
  · have := congrArg (fun p => p.1.1) (h ((w, 1), 1)).eq; simp at this; exact this
  · have := congrArg (fun p => p.1.2) (h ((1, w), 1)).eq; simp at this; exact this
  · have := congrArg (fun p => p.2) (h ((1, 1), w)).eq; simp at this; exact this
theorem fst_zpow' {X Y : Type} [Group X] [Group Y] (x : X × Y) (k : ℤ) : (x ^ k).1 = x.1 ^ k :=
  map_zpow (MonoidHom.fst X Y) x k
theorem snd_zpow' {X Y : Type} [Group X] [Group Y] (x : X × Y) (k : ℤ) : (x ^ k).2 = x.2 ^ k :=
  map_zpow (MonoidHom.snd X Y) x k
theorem fix0 {G : Type} [Group G] {t γ : G} (h : t * γ = γ * t) : t⁻¹ * γ * t = γ := by
  rw [mul_assoc, ← h, inv_mul_cancel_left]
theorem isClosedEmbedding_elementCentralizer_subtype {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] (g : G) :
    Topology.IsClosedEmbedding (ElementCentralizer g).subtype := (Set.isClosed_centralizer {g}).isClosedEmbedding_subtypeVal
theorem haar_of_map {G G' : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [Group G'] [TopologicalSpace G'] [MeasurableSpace G'] [BorelSpace G'] [IsTopologicalGroup G']
    (e : G ≃ₜ* G') (μ : Measure G) (μ' : Measure G') [μ'.IsHaarMeasure] (h : μ.map e = μ') : μ.IsHaarMeasure := by
  have : μ = μ'.map e.symm := by
    rw [← h, Measure.map_map (show Measurable (e.symm : G' → G) from e.symm.continuous.measurable)
      (show Measurable (e : G → G') from e.continuous.measurable)]
    simp [Function.comp_def]
  rw [this]; exact e.symm.isHaarMeasure_map μ'
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
theorem orbital_integral_class_base_field (hQT : QuotientIntegralTransport) (hQP : QuotientIntegralProduct) (hQM : QuotientIntegralExistence) (hAP : AdelicToriProperties) (hn : 0 < n) (hsF : Soft F n) (γ : GL (Fin n) F)
    (hγ : Irreducible γ.val.charpoly) (c : ℝ) (k : ℤ) (μF : Measure (GA F (Fin n))) (m₀ : Measure (G0 n T))
    (mF : ∀ u : N, Measure (GLv (Fin n) u.1)) (sF : Measure (FiniteAdelicGLAwayFrom₂ n (T ∪ N))) [m₀.IsHaarMeasure]
    [∀ u, (mF u).IsHaarMeasure] [sF.IsHaarMeasure] (hμF : μF.map b.eF = (m₀.prod (Measure.pi mF)).prod sF)
    (νA : Measure (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).1.1)) (νB : ∀ u : N, Measure (ElementCentralizer ((b.eF (rationalToAdelicGL₄ F _ γ)).1.2 u)))
    (νC : Measure (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).2)) [νA.IsHaarMeasure] [∀ u, (νB u).IsHaarMeasure] [νC.IsHaarMeasure]
    (φ₀ : Fin (m + 1) → G0 n T → ℂ) (hφ₀ : ∀ k, Continuous (φ₀ k) ∧ HasCompactSupport (φ₀ k))
    (f : ∀ u : N, GLv (Fin n) u.1 → ℂ) (hf : ∀ u, IsLocallyConstantCompactSupport₂ (f u)) :
    Integrable (fun x => Psi b m₀ φ₀ f ((MonoidHom.id _ x)⁻¹ * (rationalToAdelicGL₄ F _ γ * scA (aI ((m + 1) * c)) ^ k) * x))
      (qm (ElementCentralizer (rationalToAdelicGL₄ F _ γ)).subtype (((νA.prod (Measure.pi νB)).prod νC).map (sT b.eF (rationalToAdelicGL₄ F _ γ)).symm) μF) ∧
    TwistedOrbitalIntegral₂ (ElementCentralizer (rationalToAdelicGL₄ F _ γ)).subtype (((νA.prod (Measure.pi νB)).prod νC).map (sT b.eF (rationalToAdelicGL₄ F _ γ)).symm) μF
      (MonoidHom.id _) (rationalToAdelicGL₄ F _ γ * scA (aI ((m + 1) * c)) ^ k) (Psi b m₀ φ₀ f) =
    TwistedOrbitalIntegral₂ (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).1.1).subtype νA m₀ id (b.eF (rationalToAdelicGL₄ F _ γ * scA (aI ((m + 1) * c)) ^ k)).1.1 (cvF m₀ m φ₀) *
      (∏ u, TwistedOrbitalIntegral₂ (ElementCentralizer ((b.eF (rationalToAdelicGL₄ F _ γ)).1.2 u)).subtype (νB u) (mF u) id ((b.eF (rationalToAdelicGL₄ F _ γ)).1.2 u) (f u)) *
      TwistedOrbitalIntegral₂ (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).2).subtype νC sF id (b.eF (rationalToAdelicGL₄ F _ γ)).2 (one (T ∪ N)) := by
  haveI := lcscGroup_away hsF T; haveI := fun v : Pl F => hsF.hasCompactOpenSubgroupBasis_local v; haveI := hsF.lgS (T ∪ N)
  have hsep : γ.val.charpoly.Separable := hγ.separable
  obtain ⟨pA0, cA0⟩ := rational_fst_component_proper_and_centralizer_comm b hAP hn hsep
  obtain ⟨pC0, cC0⟩ := prp_and_comm_centralizer_rational_snd b hAP hn hsep
  haveI : LG (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).1.1) := LG.sub _ (Set.isClosed_centralizer _)
  haveI : ∀ u, LG (ElementCentralizer ((b.eF (rationalToAdelicGL₄ F _ γ)).1.2 u)) := fun u => LG.sub _ (Set.isClosed_centralizer _)
  haveI : LG (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).2) := LG.sub _ (Set.isClosed_centralizer _)
  haveI : IsTwoSidedHaarMeasure νA := IsTwoSidedHaarMeasure.of_comm' νA (fun x y => Subtype.ext (cA0 x x.2 y y.2))
  haveI : ∀ u, IsTwoSidedHaarMeasure (νB u) := fun u => IsTwoSidedHaarMeasure.of_comm' _ (fun x y =>
    Subtype.ext (ProperConjugation.elementCentralizer_comm_of_separable hn (B_sep b hAP hn hsep u) x x.2 y y.2))
  haveI : IsTwoSidedHaarMeasure νC := IsTwoSidedHaarMeasure.of_comm' νC (fun x y => Subtype.ext (cC0 x x.2 y y.2))
  haveI := hsF.lgA
  haveI := unimodular_away hsF T m₀; haveI := fun u : N => hsF.localHaarTwoSided u.1 (mF u) inferInstance
  haveI := hsF.uhS _ sF inferInstance
  haveI : μF.IsHaarMeasure := haar_of_map b.eF μF _ hμF
  haveI := hsF.uhA μF inferInstance
  haveI : LG (ElementCentralizer (rationalToAdelicGL₄ F _ γ)) := LG.sub _ (Set.isClosed_centralizer _)
  have cT := ((hAP F n hn).2.2.2 1 one_pos γ hγ).2.1
  haveI : IsTwoSidedHaarMeasure ((νA.prod (Measure.pi νB)).prod νC) := inferInstance
  haveI : (((νA.prod (Measure.pi νB)).prod νC).map (sT b.eF (rationalToAdelicGL₄ F _ γ)).symm).IsHaarMeasure :=
    (sT b.eF (rationalToAdelicGL₄ F _ γ)).symm.isHaarMeasure_map _
  haveI : IsTwoSidedHaarMeasure (((νA.prod (Measure.pi νB)).prod νC).map (sT b.eF (rationalToAdelicGL₄ F _ γ)).symm) :=
    IsTwoSidedHaarMeasure.of_comm' _ (fun x y => Subtype.ext (cT x x.2 y y.2))
  have descentField1 := cen_comp b.eF.toMulEquiv ((scA (aI ((m + 1) * c)) : GA F (Fin n)) ^ k) (a_cen _ k)
  have e0 : (b.eF ((rationalToAdelicGL₄ F _ γ) * (scA (aI ((m + 1) * c)) : GA F (Fin n)) ^ k)).1.1 = (b.eF (rationalToAdelicGL₄ F _ γ)).1.1 * (b.eF ((scA (aI ((m + 1) * c)) : GA F (Fin n)) ^ k)).1.1 := by rw [map_mul]; rfl
  have e1 : (b.eF ((rationalToAdelicGL₄ F _ γ) * (scA (aI ((m + 1) * c)) : GA F (Fin n)) ^ k)).1.2 = (b.eF (rationalToAdelicGL₄ F _ γ)).1.2 := by
    rw [map_mul, map_zpow, Prod.fst_mul, Prod.snd_mul, fst_zpow', snd_zpow', decomposition_centralScalar_local_eq_one, _root_.one_zpow, mul_one]
  have e2 : (b.eF ((rationalToAdelicGL₄ F _ γ) * (scA (aI ((m + 1) * c)) : GA F (Fin n)) ^ k)).2 = (b.eF (rationalToAdelicGL₄ F _ γ)).2 := by
    rw [map_mul, map_zpow, Prod.snd_mul, snd_zpow', decomposition_centralScalar_away_eq_one b hsF.ext, _root_.one_zpow, mul_one]
  obtain ⟨h1, h2⟩ := side hQT hQP hQM μF m₀ mF sF b.eF hμF (ElementCentralizer (rationalToAdelicGL₄ F _ γ)).subtype (isClosedEmbedding_elementCentralizer_subtype (rationalToAdelicGL₄ F _ γ)) (ElementCentralizer _).subtype (isClosedEmbedding_elementCentralizer_subtype _)
    (fun u => (ElementCentralizer _).subtype) (fun u => isClosedEmbedding_elementCentralizer_subtype _) (ElementCentralizer _).subtype (isClosedEmbedding_elementCentralizer_subtype _) (sT b.eF (rationalToAdelicGL₄ F _ γ)) (fun t => rfl) νA νB νC
    (MonoidHom.id _) (MonoidHom.id _) (fun u => MonoidHom.id _) (MonoidHom.id _) continuous_id (fun u => continuous_id)
    continuous_id (fun x => rfl) ((rationalToAdelicGL₄ F _ γ) * (scA (aI ((m + 1) * c)) : GA F (Fin n)) ^ k)
    (fun t => by rw [e0]; exact fix_cen _ _ _ descentField1.1 (Subgroup.mem_centralizer_singleton_iff.1 t.2))
    (fun u t => by rw [e1]; exact fix0 (Subgroup.mem_centralizer_singleton_iff.1 t.2))
    (fun t => by rw [e2]; exact fix0 (Subgroup.mem_centralizer_singleton_iff.1 t.2))
    (by rw [e0]; exact isTwistedConjProperMod_mul_of_commute _ _ _ descentField1.1 pA0) (fun u => by rw [e1]; exact ProperConjugation.isTwistedConjProperMod_of_separable hn (B_sep b hAP hn hsep u))
    (by rw [e2]; exact pC0) (cvF m₀ m φ₀) f (one (T ∪ N)) (BruhatQuotientIntegral.continuous_hasCompactSupport_iterConvolution m φ₀ hφ₀)
    (fun u => ⟨(hf u).1.continuous, (hf u).2⟩) ⟨(hsF.one_locConstCompact _).1.continuous, (hsF.one_locConstCompact _).2⟩
  rw [e1, e2] at h2
  exact ⟨h1, h2⟩
end SimpleTraceFormula.GeometricComparison
end
end
section
open scoped NumberField Topology Classical
open MeasureTheory Filter Matrix Polynomial NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv toV)
open AutomorphicRepresentationsGL (GA rationalToAdelicGL₄ scA aI)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.GeometricComparison
theorem continuous_and_hasCompactSupport_prod {X : Type} [TopologicalSpace X] [T2Space X] {d : ℕ} (φ : Fin d → X → ℂ)
    (h : ∀ k, Continuous (φ k) ∧ HasCompactSupport (φ k)) :
    Continuous (fun x : Fin d → X => ∏ k, φ k (x k)) ∧ HasCompactSupport (fun x : Fin d → X => ∏ k, φ k (x k)) := by
  refine ⟨continuous_finset_prod _ fun k _ => (h k).1.comp (continuous_apply k),
    HasCompactSupport.intro (isCompact_univ_pi fun k => (h k).2) fun x hx => ?_⟩
  simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
  obtain ⟨k, hk⟩ := hx
  exact Finset.prod_eq_zero (Finset.mem_univ k) (image_eq_zero_of_notMem_tsupport hk)
section
variable {H A C ι T TA TC : Type} {B TB : ι → Type} [Group H] [Group A] [Group C] [∀ u, Group (B u)] [Group T]
  [Group TA] [Group TC] [∀ u, Group (TB u)] [TopologicalSpace H] [TopologicalSpace A] [TopologicalSpace C]
  [∀ u, TopologicalSpace (B u)]
theorem fix_e (e : H ≃ₜ* (A × ∀ u, B u) × C) (i : T →* H) (iA : TA →* A) (iB : ∀ u, TB u →* B u) (iC : TC →* C)
    (s : T ≃* (TA × ∀ u, TB u) × TC) (hs : ∀ t, e (i t) = prodPiProdMonoidHom iA iB iC (s t)) (θ : H →* H) (θA : A →* A)
    (θB : ∀ u, B u →* B u) (θC : C →* C) (hθ : ∀ x, e (θ x) = ((θA (e x).1.1, fun u => θB u ((e x).1.2 u)), θC (e x).2))
    (δ : H) (fA : ∀ t, (θA (iA t))⁻¹ * (e δ).1.1 * iA t = (e δ).1.1)
    (fB : ∀ u t, (θB u (iB u t))⁻¹ * (e δ).1.2 u * iB u t = (e δ).1.2 u)
    (fC : ∀ t, (θC (iC t))⁻¹ * (e δ).2 * iC t = (e δ).2) (t : T) : (θ (i t))⁻¹ * δ * i t = δ :=
  e.injective (by
    rw [map_mul, map_mul, map_inv, hθ, hs, prodPiProdMonoidHom_apply]
    exact Prod.ext (Prod.ext (fA _) (funext fun u => fB u _)) (fC _))
end
theorem le_cont {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] {u : Pl F} {w : Pl L} {d n : ℕ}
    (e : LocalCyclicExtension u w d) : Continuous (e.θ n) :=
  AutomorphicRepresentationsGL.glmap_cont (AddMonoidHomClass.isometry_of_norm e.s.toRingHom e.ns).continuous
theorem shift_cont (X : Type) [Group X] [TopologicalSpace X] (m : ℕ) : Continuous (shift X m) :=
  continuous_pi fun k => continuous_apply (k + 1)
theorem diag_emb (X : Type) [Group X] [TopologicalSpace X] [T2Space X] (m : ℕ) :
    Topology.IsClosedEmbedding (MonoidHom.pi fun _ : Fin (m + 1) => MonoidHom.id X) :=
  Function.LeftInverse.isClosedEmbedding (f := fun x => x 0) (fun _ => rfl) (continuous_apply 0) (by
    change Continuous (fun y : X => fun _ : Fin (m + 1) => y); fun_prop)
end SimpleTraceFormula.GeometricComparison
end
end
section
open scoped NumberField Topology Classical
open MeasureTheory Filter Matrix Polynomial NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv toV)
open AutomorphicRepresentationsGL (GA rationalToAdelicGL₄ scA aI)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.GeometricComparison
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  {σ : L ≃ₐ[F] L} {m n : ℕ} {T N : Finset (Pl F)} (b : BaseChangeDecomposition σ m n T N)
def Phi (φ₀ : Fin (m + 1) → G0 n T → ℂ) (φ : ∀ u : N, GLv (Fin n) (b.w u) → ℂ) (y : GA L (Fin n)) : ℂ :=
  (∏ k, φ₀ k ((b.eL y).1.1 k)) * (∏ u, φ u ((b.eL y).1.2 u)) * one b.SL (b.eL y).2
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in
theorem orbital_integral_class_extension_field (hQT : QuotientIntegralTransport) (hQP : QuotientIntegralProduct) (hQM : QuotientIntegralExistence) (hQS : OrbitalIntegralCyclicShift) (hAP : AdelicToriProperties) (hn : 0 < n) (hσ : orderOf σ = m + 1) (hsF : Soft F n) (hsL : Soft L n)
    (hx : ∀ x : Pl L, ∃ (u : Pl F) (ι : Fv F u →+* Fv L x), IsExt ι)
    (hTPL : ∀ u : N, TwistedCentraliserProperties ((b.le u).j n) ((b.le u).θ n) (m + 1) Sep) (hTPS : TwistedCentraliserProperties b.jS b.θS (m + 1) (HasRegularRationalCharpoly _))
    (γ : GL (Fin n) F) (hγ : Irreducible γ.val.charpoly) (δ : GL (Fin n) L)
    (hδc : Commute δ (GeneralLinearGroup.map (algebraMap F L) γ))
    (hδn : nrm (GeneralLinearGroup.map σ.toRingHom) (m + 1) δ = GeneralLinearGroup.map (algebraMap F L) γ)
    (c : ℝ) (k : ℤ) (μL : Measure (GA L (Fin n))) (m₀ : Measure (G0 n T))
    (mF : ∀ u : N, Measure (GLv (Fin n) u.1)) (mL : ∀ u : N, Measure (GLv (Fin n) (b.w u)))
    (sF : Measure (FiniteAdelicGLAwayFrom₂ n (T ∪ N))) (sL : Measure (FiniteAdelicGLAwayFrom₂ n b.SL)) [m₀.IsHaarMeasure]
    [∀ u, (mF u).IsHaarMeasure] [∀ u, (mL u).IsHaarMeasure] [sF.IsHaarMeasure] [sL.IsHaarMeasure]
    (hμL : μL.map b.eL = ((Measure.pi fun _ => m₀).prod (Measure.pi mL)).prod sL)
    (νA : Measure (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).1.1)) (νB : ∀ u : N, Measure (ElementCentralizer ((b.eF (rationalToAdelicGL₄ F _ γ)).1.2 u)))
    (νC : Measure (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).2)) [νA.IsHaarMeasure] [∀ u, (νB u).IsHaarMeasure] [νC.IsHaarMeasure]
    (φ₀ : Fin (m + 1) → G0 n T → ℂ) (hφ₀ : ∀ k, Continuous (φ₀ k) ∧ HasCompactSupport (φ₀ k))
    (φ : ∀ u : N, GLv (Fin n) (b.w u) → ℂ) (f : ∀ u : N, GLv (Fin n) u.1 → ℂ) (a : N → ℂ) (cU : ℝ)
    (hφ : ∀ u, IsLocallyConstantCompactSupport₂ (φ u) ∧ OrbitalIntegralsMatch ((b.le u).j n) ((b.le u).θ n) (m + 1) (mF u) (mL u) Sep (a u) (φ u) (f u))
    (hOMS : OrbitalIntegralsMatch b.jS b.θS (m + 1) sF sL (HasRegularRationalCharpoly _) cU (one b.SL) (one (T ∪ N))) :
    Integrable (fun x => Phi b φ₀ φ ((th σ n x)⁻¹ * (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k) * x))
      (qm ((iota b).comp (ElementCentralizer (rationalToAdelicGL₄ F _ γ)).subtype)
        (((νA.prod (Measure.pi νB)).prod νC).map (sT b.eF (rationalToAdelicGL₄ F _ γ)).symm) μL) ∧
    (∀ t : ElementCentralizer (rationalToAdelicGL₄ F _ γ), (th σ n (iota b t))⁻¹ * (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k) * iota b t =
      rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k) ∧
    TwistedOrbitalIntegral₂ ((iota b).comp (ElementCentralizer (rationalToAdelicGL₄ F _ γ)).subtype) (((νA.prod (Measure.pi νB)).prod νC).map (sT b.eF (rationalToAdelicGL₄ F _ γ)).symm)
      μL (th σ n) (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k) (Phi b φ₀ φ) = cU * (∏ u, a u) *
    (TwistedOrbitalIntegral₂ (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).1.1).subtype νA m₀ id (b.eF (rationalToAdelicGL₄ F _ γ * scA (aI ((m + 1) * c)) ^ k)).1.1 (cvF m₀ m φ₀) *
      (∏ u, TwistedOrbitalIntegral₂ (ElementCentralizer ((b.eF (rationalToAdelicGL₄ F _ γ)).1.2 u)).subtype (νB u) (mF u) id ((b.eF (rationalToAdelicGL₄ F _ γ)).1.2 u) (f u)) *
      TwistedOrbitalIntegral₂ (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).2).subtype νC sF id (b.eF (rationalToAdelicGL₄ F _ γ)).2 (one (T ∪ N))) := by
  haveI := lcscGroup_away hsF T; haveI := fun v : Pl F => hsF.hasCompactOpenSubgroupBasis_local v; haveI := fun v : Pl L => hsL.hasCompactOpenSubgroupBasis_local v
  haveI := hsF.lgS (T ∪ N); haveI := hsL.lgS b.SL
  have hsep : γ.val.charpoly.Separable := hγ.separable
  obtain ⟨pA0, cA0⟩ := rational_fst_component_proper_and_centralizer_comm b hAP hn hsep
  obtain ⟨pC0, cC0⟩ := prp_and_comm_centralizer_rational_snd b hAP hn hsep
  haveI : LG (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).1.1) := LG.sub _ (Set.isClosed_centralizer _)
  haveI : ∀ u, LG (ElementCentralizer ((b.eF (rationalToAdelicGL₄ F _ γ)).1.2 u)) := fun u => LG.sub _ (Set.isClosed_centralizer _)
  haveI : LG (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).2) := LG.sub _ (Set.isClosed_centralizer _)
  haveI : IsTwoSidedHaarMeasure νA := IsTwoSidedHaarMeasure.of_comm' νA (fun x y => Subtype.ext (cA0 x x.2 y y.2))
  haveI : ∀ u, IsTwoSidedHaarMeasure (νB u) := fun u => IsTwoSidedHaarMeasure.of_comm' _ (fun x y =>
    Subtype.ext (ProperConjugation.elementCentralizer_comm_of_separable hn (B_sep b hAP hn hsep u) x x.2 y y.2))
  haveI : IsTwoSidedHaarMeasure νC := IsTwoSidedHaarMeasure.of_comm' νC (fun x y => Subtype.ext (cC0 x x.2 y y.2))
  haveI := hsF.lgA; haveI := hsL.lgA
  haveI := unimodular_away hsF T m₀; haveI := fun u : N => hsL.localHaarTwoSided _ (mL u) inferInstance
  haveI := hsL.uhS _ sL inferInstance
  haveI : IsTwoSidedHaarMeasure (((Measure.pi fun _ : Fin (m + 1) => m₀).prod (Measure.pi mL)).prod sL) := inferInstance
  haveI : μL.IsHaarMeasure := haar_of_map b.eL μL _ hμL
  haveI := hsL.uhA μL inferInstance
  haveI : LG (ElementCentralizer (rationalToAdelicGL₄ F _ γ)) := LG.sub _ (Set.isClosed_centralizer _)
  have cT := ((hAP F n hn).2.2.2 1 one_pos γ hγ).2.1
  haveI : IsTwoSidedHaarMeasure ((νA.prod (Measure.pi νB)).prod νC) := inferInstance
  haveI : (((νA.prod (Measure.pi νB)).prod νC).map (sT b.eF (rationalToAdelicGL₄ F _ γ)).symm).IsHaarMeasure :=
    (sT b.eF (rationalToAdelicGL₄ F _ γ)).symm.isHaarMeasure_map _
  haveI : IsTwoSidedHaarMeasure (((νA.prod (Measure.pi νB)).prod νC).map (sT b.eF (rationalToAdelicGL₄ F _ γ)).symm) :=
    IsTwoSidedHaarMeasure.of_comm' _ (fun x y => Subtype.ext (cT x x.2 y y.2))
  have hN := nrm_δL b hσ hsF.ext γ δ hδn c k
  have hNe := decomposition_twistedNorm b (m + 1) (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k)
  rw [hN, decomposition_adelicEmbedding, componentEmbedding_apply₂] at hNe
  have e0 : (b.eF (rationalToAdelicGL₄ F _ γ * (scA (aI ((m + 1) * c)) : GA F (Fin n)) ^ k)).1.1 =
      (b.eF (rationalToAdelicGL₄ F _ γ)).1.1 * (b.eF ((scA (aI ((m + 1) * c)) : GA F (Fin n)) ^ k)).1.1 := by rw [map_mul]; rfl
  have e1 : (b.eF (rationalToAdelicGL₄ F _ γ * (scA (aI ((m + 1) * c)) : GA F (Fin n)) ^ k)).1.2 = (b.eF (rationalToAdelicGL₄ F _ γ)).1.2 := by
    rw [map_mul, map_zpow, Prod.fst_mul, Prod.snd_mul, fst_zpow', snd_zpow', decomposition_centralScalar_local_eq_one, _root_.one_zpow, mul_one]
  have e2 : (b.eF (rationalToAdelicGL₄ F _ γ * (scA (aI ((m + 1) * c)) : GA F (Fin n)) ^ k)).2 = (b.eF (rationalToAdelicGL₄ F _ γ)).2 := by
    rw [map_mul, map_zpow, Prod.snd_mul, snd_zpow', decomposition_centralScalar_away_eq_one b hsF.ext, _root_.one_zpow, mul_one]
  have nA := (congrArg (fun p => p.1.1) hNe).symm
  dsimp only at nA
  have nB := fun u => (congrFun (congrArg (fun p => p.1.2) hNe) u).symm
  have nC := (congrArg (fun p => p.2) hNe).symm
  simp only [e1, e2] at nB nC
  have descentField1 := cen_comp b.eF.toMulEquiv ((scA (aI ((m + 1) * c)) : GA F (Fin n)) ^ k) (a_cen _ k)
  have hcL : Commute (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k) (iota b (rationalToAdelicGL₄ F _ γ * (scA (aI ((m + 1) * c)) : GA F (Fin n)) ^ k)) := by
    rw [map_mul, iota_rat, map_zpow, iota_a b hsF.ext]
    exact ((hδc.map (rationalToAdelicGL₄ L (Fin n))).mul_right (a_cen _ _ _).symm).mul_left (a_cen c k _)
  have hcE := hcL.map b.eL.toMulEquiv.toMonoidHom
  change Commute (b.eL _) (b.eL _) at hcE
  rw [decomposition_adelicEmbedding, componentEmbedding_apply₂] at hcE
  have cAj : ∀ j, Commute ((b.eL (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k)).1.1 j)
      (b.eF (rationalToAdelicGL₄ F _ γ * (scA (aI ((m + 1) * c)) : GA F (Fin n)) ^ k)).1.1 := fun j => by
    have h := congrArg (fun p => p.1.1 j) hcE.eq; exact h
  have cB : ∀ u, Commute ((b.eL (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k)).1.2 u) ((b.le u).j n ((b.eF (rationalToAdelicGL₄ F _ γ)).1.2 u)) :=
    fun u => by rw [← e1]; have h := congrArg (fun p => p.1.2 u) hcE.eq; exact h
  have cC : Commute (b.eL (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k)).2 (b.jS (b.eF (rationalToAdelicGL₄ F _ γ)).2) := by
    rw [← e2]; have h := congrArg (fun p => p.2) hcE.eq; exact h
  have hdA : ∀ j, Commute ((b.eL (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k)).1.1 j) (b.eF (rationalToAdelicGL₄ F _ γ)).1.1 := fun j =>
    comm_of_cen _ _ _ descentField1.1 (by have := cAj j; rw [e0] at this; exact this)
  have hct : ∀ (t : ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).1.1) j, Commute ((b.eL (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k)).1.1 j) (t : G0 n T) :=
    fun t j => cA0 _ (Subgroup.mem_centralizer_singleton_iff.2 (hdA j).eq) t t.2
  have qs := hQS (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).1.1) (G0 n T) νA m₀ (ElementCentralizer _).subtype (isClosedEmbedding_elementCentralizer_subtype _) m
    (b.eL (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k)).1.1 (b.eF (rationalToAdelicGL₄ F _ γ * (scA (aI ((m + 1) * c)) : GA F (Fin n)) ^ k)).1.1
    ((MonoidHom.pi fun _ => MonoidHom.id _).comp (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).1.1).subtype) (fun t j => rfl) hct
    (by rw [← nrm_shift, nA]) (by rw [e0]; exact isTwistedConjProperMod_mul_of_commute _ _ _ descentField1.1 pA0)
  have tB := fun u => (hTPL u).2 ((b.eF (rationalToAdelicGL₄ F _ γ)).1.2 u) (B_sep b hAP hn hsep u) _ (cB u) (nB u)
  have hR : HasRegularRationalCharpoly _ (b.eF (rationalToAdelicGL₄ F _ γ)).2 := ⟨_, hsep, C_eval hAP hn hsep, rational_away_component_hasCharpoly b hAP hn hsep⟩
  have tS := hTPS.2 (b.eF (rationalToAdelicGL₄ F _ γ)).2 hR _ cC nC
  have fA : ∀ t, (shift (G0 n T) m (((MonoidHom.pi fun _ => MonoidHom.id _).comp (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).1.1).subtype) t))⁻¹ *
      (b.eL (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k)).1.1 * ((MonoidHom.pi fun _ => MonoidHom.id _).comp (ElementCentralizer _).subtype) t =
      (b.eL (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k)).1.1 := fun t => funext fun j => fix0 (hct t j).eq.symm
  have fB : ∀ u (t : ElementCentralizer ((b.eF (rationalToAdelicGL₄ F _ γ)).1.2 u)), ((b.le u).θ n (((b.le u).j n).comp (ElementCentralizer _).subtype t))⁻¹ *
      (b.eL (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k)).1.2 u * ((b.le u).j n).comp (ElementCentralizer _).subtype t =
      (b.eL (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k)).1.2 u := fun u t => by
    rw [MonoidHom.comp_apply, le_fix]; exact fix0 ((tB u).2.1 t t.2).eq.symm
  have fC : ∀ t : ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).2, (b.θS.toMulEquiv.toMonoidHom (b.jS.comp (ElementCentralizer _).subtype t))⁻¹ *
      (b.eL (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k)).2 * b.jS.comp (ElementCentralizer _).subtype t = (b.eL (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k)).2 :=
    fun t => by
      change (b.θS (b.jS t))⁻¹ * _ * _ = _; rw [galoisTwist_embedding_away b hx hsL.ext]; exact fix0 (tS.2.1 t t.2).eq.symm
  have hs : ∀ t, b.eL ((iota b).comp (ElementCentralizer (rationalToAdelicGL₄ F _ γ)).subtype t) = prodPiProdMonoidHom ((MonoidHom.pi fun _ => MonoidHom.id _).comp
      (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).1.1).subtype) (fun u => ((b.le u).j n).comp (ElementCentralizer ((b.eF (rationalToAdelicGL₄ F _ γ)).1.2 u)).subtype)
      (b.jS.comp (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).2).subtype) (sT b.eF (rationalToAdelicGL₄ F _ γ) t) := fun t => by
    rw [MonoidHom.comp_apply, decomposition_adelicEmbedding]; rfl
  have hθ : ∀ x, b.eL (th σ n x) = ((shift (G0 n T) m (b.eL x).1.1, fun u => (b.le u).θ n ((b.eL x).1.2 u)),
      b.θS.toMulEquiv.toMonoidHom (b.eL x).2) := fun x => by rw [th_apply, b.cj]; rfl
  obtain ⟨h1, h2⟩ := side hQT hQP hQM μL (Measure.pi fun _ => m₀) mL sL b.eL hμL
    ((iota b).comp (ElementCentralizer (rationalToAdelicGL₄ F _ γ)).subtype) ((iota_emb b (fun u => (hTPL u).1) hTPS.1).comp (isClosedEmbedding_elementCentralizer_subtype _))
    ((MonoidHom.pi fun _ => MonoidHom.id (G0 n T)).comp (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).1.1).subtype)
    ((diag_emb _ m).comp (isClosedEmbedding_elementCentralizer_subtype _))
    (fun u => ((b.le u).j n).comp (ElementCentralizer ((b.eF (rationalToAdelicGL₄ F _ γ)).1.2 u)).subtype) (fun u => ((hTPL u).1).comp (isClosedEmbedding_elementCentralizer_subtype _))
    (b.jS.comp (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).2).subtype) (hTPS.1.comp (isClosedEmbedding_elementCentralizer_subtype _)) (sT b.eF (rationalToAdelicGL₄ F _ γ)) hs νA νB νC
    (th σ n) (shift _ m) (fun u => (b.le u).θ n) b.θS.toMulEquiv.toMonoidHom (shift_cont _ m) (fun u => le_cont _)
    b.θS.continuous hθ _ fA fB fC qs.1 (fun u => (tB u).1) tS.1 (fun x => ∏ j, φ₀ j (x j)) φ (one b.SL)
    (continuous_and_hasCompactSupport_prod φ₀ hφ₀) (fun u => ⟨(hφ u).1.1.continuous, (hφ u).1.2⟩) ⟨(hsL.one_locConstCompact _).1.continuous, (hsL.one_locConstCompact _).2⟩
  refine ⟨h1, fix_e b.eL _ _ _ _ (sT b.eF (rationalToAdelicGL₄ F _ γ)).toMulEquiv hs _ _ _ _ hθ _ fA fB fC, ?_⟩
  have qA := (qs.2 φ₀ hφ₀).2.2
  have oB := fun u => ((hφ u).2 _ (B_sep b hAP hn hsep u)).1 _ (cB u) (nB u) (νB u) inferInstance
  have oC := (hOMS _ hR).1 _ cC nC νC inferInstance
  change TwistedOrbitalIntegral₂ _ _ _ _ _ (fun y => (fun x => ∏ j, φ₀ j (x j)) (b.eL y).1.1 * (∏ u, φ u ((b.eL y).1.2 u)) *
    one b.SL (b.eL y).2) = _
  rw [h2]
  erw [qA, oC]
  rw [Finset.prod_congr rfl (fun u _ => oB u), Finset.prod_mul_distrib]
  push_cast; ring
end SimpleTraceFormula.GeometricComparison
end
end
section
open scoped NumberField Topology Classical ENNReal
open MeasureTheory Filter Matrix Polynomial NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA rationalToAdelicGL₄ scA aI)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula
def GcVol : Prop := ∀ (T : Type) [Group T] [TopologicalSpace T] [MeasurableSpace T] [LG T] (ν : Measure T) [IsTwoSidedHaarMeasure ν]
  (Λ Λ' : Subgroup T) [Countable Λ'] (E E' : Set T), Λ ≤ Λ' → Λ.relIndex Λ' ≠ 0 →
  IsFundamentalDomain Λ' E ν → IsFundamentalDomain Λ E' ν → ν E' = (Λ.relIndex Λ' : ℝ≥0∞) * ν E
def GcIdx : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 0 < n → Soft K n → ∀ c : ℝ, 0 < c →
  ∀ (m : ℕ) (γ : GL (Fin n) K), (Gam K n ((m + 1) * c)).subgroupOf (ElementCentralizer (rationalToAdelicGL₄ K _ γ)) ≤
    (Gam K n c).subgroupOf (ElementCentralizer (rationalToAdelicGL₄ K _ γ)) ∧
    ((Gam K n ((m + 1) * c)).subgroupOf (ElementCentralizer (rationalToAdelicGL₄ K _ γ))).relIndex ((Gam K n c).subgroupOf (ElementCentralizer (rationalToAdelicGL₄ K _ γ))) = m + 1
def GcStabL : Prop := ForallPrimeCyclicExtension fun F L _ _ _ _ _ σ m n => AdelicGroupProperties → CyclicGlobalAlgebra →
  (∀ x : Pl L, ∃ (u : Pl F) (ι : Fv F u →+* Fv L x), IsExt ι) → ∀ (T N : Finset (Pl F)) (b : BaseChangeDecomposition σ m n T N)
  (γ : GL (Fin n) F), Irreducible γ.val.charpoly → ∀ δ : GL (Fin n) L,
  Commute δ (GeneralLinearGroup.map (algebraMap F L) γ) →
  nrm (GeneralLinearGroup.map σ.toRingHom) (m + 1) δ = GeneralLinearGroup.map (algebraMap F L) γ →
  ∀ c : ℝ, 0 < c → ∀ (k : ℤ) (β : GA L (Fin n)),
  β ∈ ((Gam F n c).subgroupOf (ElementCentralizer (rationalToAdelicGL₄ F _ γ))).map ((GeometricComparison.iota b).comp (ElementCentralizer (rationalToAdelicGL₄ F _ γ)).subtype) ↔
    β ∈ Gam L n c ∧ (GeometricComparison.th σ n β)⁻¹ * (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k) * β = rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k
def GcDist : Prop := ForallPrimeCyclicExtension fun F L _ _ _ _ _ σ m n => AdelicGroupProperties → ∀ c : ℝ, 0 < c → (∀ (γ γ' : GL (Fin n) F) (k k' : ℤ),
  ∀ g ∈ Gam F n ((m + 1) * c), g⁻¹ * (rationalToAdelicGL₄ F _ γ * scA (aI ((m + 1) * c)) ^ k) * g =
    rationalToAdelicGL₄ F _ γ' * scA (aI ((m + 1) * c)) ^ k' → γ.val.charpoly = γ'.val.charpoly ∧ k = k') ∧
  ∀ (γ γ' : GL (Fin n) F) (δ δ' : GL (Fin n) L) (k k' : ℤ),
  nrm (GeneralLinearGroup.map σ.toRingHom) (m + 1) δ = GeneralLinearGroup.map (algebraMap F L) γ →
  nrm (GeneralLinearGroup.map σ.toRingHom) (m + 1) δ' = GeneralLinearGroup.map (algebraMap F L) γ' →
  ∀ g ∈ Gam L n c, (GeometricComparison.th σ n g)⁻¹ * (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k) * g = rationalToAdelicGL₄ L _ δ' * scA (aI c) ^ k' →
    γ.val.charpoly = γ'.val.charpoly ∧ k = k'
def GcConjL : Prop := ForallPrimeCyclicExtension fun F L _ _ _ _ _ σ m n => AdelicGroupProperties → AdelicToriProperties → CyclicGlobalAlgebra → ∀ (γ γ' : GL (Fin n) F) (δ δ' : GL (Fin n) L),
  Irreducible γ.val.charpoly → γ.val.charpoly = γ'.val.charpoly →
  Commute δ (GeneralLinearGroup.map (algebraMap F L) γ) → Commute δ' (GeneralLinearGroup.map (algebraMap F L) γ') →
  nrm (GeneralLinearGroup.map σ.toRingHom) (m + 1) δ = GeneralLinearGroup.map (algebraMap F L) γ →
  nrm (GeneralLinearGroup.map σ.toRingHom) (m + 1) δ' = GeneralLinearGroup.map (algebraMap F L) γ' →
  ∀ c : ℝ, 0 < c → ∀ j : ℤ, ∃ g ∈ Gam L n c,
    rationalToAdelicGL₄ L _ δ' * scA (aI c) ^ j = (GeometricComparison.th σ n g)⁻¹ * (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ j) * g
end SimpleTraceFormula
end
end
section
open scoped NumberField Topology Classical ENNReal
open MeasureTheory Filter Matrix Polynomial NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA rationalToAdelicGL₄ scA aI)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula
def GcCompF : Prop := ForallPrimeCyclicExtension fun F L _ _ _ _ _ σ m n => AdelicGroupProperties → AdelicToriProperties → HasseNormTheoremForMatrices → ∀ (T N : Finset (Pl F))
  (b : BaseChangeDecomposition σ m n T N), (∀ u ∉ T ∪ N, Unram L u) → ∀ c : ℝ, 0 < c → ∀ (m₀ : Measure (G0 n T)) (v : T)
  (φ₀ : Fin (m + 1) → G0 n T → ℂ) (f : ∀ u : N, GLv (Fin n) u.1 → ℂ),
  (∀ k, Continuous (φ₀ k) ∧ HasCompactSupport (φ₀ k)) →
  (∀ y : Fin (m + 1) → G0 n T, (∀ k, φ₀ k (y k) ≠ 0) → Ell ((List.ofFn y).reverse.prod.2 v)) →
  (∀ (u : N) (γ : GLv (Fin n) u.1), Sep γ → (∃ g : GLv (Fin n) u.1, f u (g⁻¹ * γ * g) ≠ 0) →
    ∃ δ, Commute δ ((b.le u).j n γ) ∧ nrm ((b.le u).θ n) (m + 1) δ = (b.le u).j n γ) →
  (∀ γ : FiniteAdelicGLAwayFrom₂ n (T ∪ N), HasRegularRationalCharpoly _ γ → (∃ g : FiniteAdelicGLAwayFrom₂ n (T ∪ N), one (T ∪ N) (g⁻¹ * γ * g) ≠ 0) →
    ∃ δ, Commute δ (b.jS γ) ∧ nrm b.θS (m + 1) δ = b.jS γ) →
  ∀ γ'' ∈ Gam F n ((m + 1) * c), ∀ x, GeometricComparison.Psi b m₀ φ₀ f (x⁻¹ * γ'' * x) ≠ 0 →
  ∃ (γ' : GL (Fin n) F) (k : ℤ), γ'' = rationalToAdelicGL₄ F _ γ' * scA (aI ((m + 1) * c)) ^ k ∧ Irreducible γ'.val.charpoly ∧
    ∃ δ : GL (Fin n) L, Commute δ (GeneralLinearGroup.map (algebraMap F L) γ') ∧
      nrm (GeneralLinearGroup.map σ.toRingHom) (m + 1) δ = GeneralLinearGroup.map (algebraMap F L) γ'
def GcCompL : Prop := ForallPrimeCyclicExtension fun F L _ _ _ _ _ σ m n => AdelicGroupProperties → CyclicGlobalAlgebra → ∀ (T N : Finset (Pl F)) (b : BaseChangeDecomposition σ m n T N),
  ∀ c : ℝ, 0 < c → ∀ (v : T) (φ₀ : Fin (m + 1) → G0 n T → ℂ) (φ : ∀ u : N, GLv (Fin n) (b.w u) → ℂ),
  (∀ k, Continuous (φ₀ k) ∧ HasCompactSupport (φ₀ k)) →
  (∀ y : Fin (m + 1) → G0 n T, (∀ k, φ₀ k (y k) ≠ 0) → Ell ((List.ofFn y).reverse.prod.2 v)) →
  ∀ δ' ∈ Gam L n c, ∀ x, GeometricComparison.Phi b φ₀ φ ((GeometricComparison.th σ n x)⁻¹ * δ' * x) ≠ 0 →
  ∃ (γ : GL (Fin n) F) (δ : GL (Fin n) L) (j : ℤ) (g : GA L (Fin n)), g ∈ Gam L n c ∧
    Irreducible γ.val.charpoly ∧ Commute δ (GeneralLinearGroup.map (algebraMap F L) γ) ∧
    nrm (GeneralLinearGroup.map σ.toRingHom) (m + 1) δ = GeneralLinearGroup.map (algebraMap F L) γ ∧
    δ' = (GeometricComparison.th σ n g)⁻¹ * (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ j) * g
end SimpleTraceFormula
end
end
section
open scoped NumberField Topology Classical ENNReal
open MeasureTheory Filter Matrix Polynomial NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA rationalToAdelicGL₄ scA aI)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.GeometricComparison
theorem continuous_compactSupport_triple_prod {H A C ι : Type} {B : ι → Type} [Fintype ι] [TopologicalSpace H] [T2Space H] [TopologicalSpace A]
    [TopologicalSpace C] [∀ u, TopologicalSpace (B u)] (e : H ≃ₜ (A × ∀ u, B u) × C) (φA : A → ℂ) (φB : ∀ u, B u → ℂ)
    (φC : C → ℂ) (hA : Continuous φA ∧ HasCompactSupport φA) (hB : ∀ u, Continuous (φB u) ∧ HasCompactSupport (φB u))
    (hC : Continuous φC ∧ HasCompactSupport φC) :
    Continuous (fun y => φA (e y).1.1 * (∏ u, φB u ((e y).1.2 u)) * φC (e y).2) ∧
      HasCompactSupport (fun y => φA (e y).1.1 * (∏ u, φB u ((e y).1.2 u)) * φC (e y).2) := by
  refine ⟨((hA.1.comp (by fun_prop)).mul (continuous_finset_prod _ fun u _ => (hB u).1.comp (by fun_prop))).mul
    (hC.1.comp (by fun_prop)), HasCompactSupport.intro
    ((e.isCompact_preimage).2 ((hA.2.prod (isCompact_univ_pi fun u => (hB u).2)).prod hC.2)) fun y hy => ?_⟩
  simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, true_implies, not_and_or, not_forall] at hy
  rcases hy with (hy | ⟨u, hy⟩) | hy
  · rw [image_eq_zero_of_notMem_tsupport hy]; simp
  · rw [Finset.prod_eq_zero (Finset.mem_univ u) (image_eq_zero_of_notMem_tsupport (f := φB u) hy)]; simp
  · rw [image_eq_zero_of_notMem_tsupport hy]; simp
theorem nrm_cont {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (θ : G →* G) (hθ : Continuous θ)
    (d : ℕ) : Continuous (nrm θ d) := by
  induction d with
  | zero => exact continuous_const
  | succ d ih =>
    have : nrm θ (d + 1) = fun x => θ (nrm θ d x) * x := funext fun x => nrm_succ' θ d x
    rw [this]; exact (hθ.comp ih).mul continuous_id
theorem exists_isHaarMeasure_elementCentralizer {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] (g : G) :
    ∃ ν : Measure (ElementCentralizer g), ν.IsHaarMeasure := by
  haveI := LG.sub (ElementCentralizer g) (Set.isClosed_centralizer _)
  exact ⟨Measure.haar, inferInstance⟩
theorem mem_map_subgroupOf_elementCentralizer_iff {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [IsTopologicalGroup G] (Γ : Subgroup G) (γ z : G) (hz : ∀ g, Commute z g) (b : G) :
    b ∈ (Γ.subgroupOf (ElementCentralizer γ)).map (ElementCentralizer γ).subtype ↔ b ∈ Γ ∧ b⁻¹ * (γ * z) * b = γ * z := by
  rw [Subgroup.subgroupOf_map_subtype, Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff]
  refine and_congr_right fun _ => ⟨fun h => fix_cen b γ z hz h, fun h => ?_⟩
  have h2 : γ * z * b = b * (γ * z) := by
    calc γ * z * b = b * (b⁻¹ * (γ * z) * b) := by group
    _ = b * (γ * z) := by rw [h]
  have h3 : Commute b (γ * z) := h2.symm
  exact (comm_of_cen b γ z hz h3).eq
theorem mem_gam {K : Type} [Field K] [NumberField K] {n : ℕ} (c : ℝ) (γ : GL (Fin n) K) (k : ℤ) :
    rationalToAdelicGL₄ K _ γ * scA (aI c) ^ k ∈ Gam K n c :=
  Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨γ, rfl⟩) (Subgroup.mem_sup_right (Subgroup.zpow_mem_zpowers _ k))
end SimpleTraceFormula.GeometricComparison
end
end
section
open scoped NumberField Topology Classical ENNReal
open MeasureTheory Filter Matrix Polynomial NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA rationalToAdelicGL₄ scA aI)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.GeometricComparison
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem fdE (hAP : AdelicToriProperties) (hn : 0 < n) (c : ℝ) (hc : 0 < c) (γ : GL (Fin n) K) (hγ : Irreducible γ.val.charpoly) :
    ∃ E : Set (ElementCentralizer (rationalToAdelicGL₄ K _ γ)), ∀ ν : Measure (ElementCentralizer (rationalToAdelicGL₄ K _ γ)), IsFiniteMeasureOnCompacts ν →
      IsFundamentalDomain ((Gam K n c).subgroupOf (ElementCentralizer (rationalToAdelicGL₄ K _ γ))) E ν ∧ ν E < ⊤ := by
  obtain ⟨E, ⟨Q, hQ, hEQ⟩, hfd⟩ := ((hAP K n hn).2.2.2 c hc γ hγ).2.2.2.2
  exact ⟨E, fun ν _ => ⟨hfd ν, (measure_mono hEQ).trans_lt hQ.measure_lt_top⟩⟩
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
theorem geometric_side_expansion (hAP : AdelicToriProperties) (hn : 0 < n) (hs : Soft K n) (c : ℝ) (hc : 0 < c) (μ : Measure (GA K (Fin n)))
    [μ.IsHaarMeasure] (D : Set (GA K (Fin n))) (hD : IsFundamentalDomain (Gam K n c) D μ) (Ψ : GA K (Fin n) → ℂ)
    (hΨ : Measurable Ψ) {ι : Type} [Fintype ι] (γ : ι → GL (Fin n) K) (k : ι → ℤ)
    (hγ : ∀ p, Irreducible (γ p).val.charpoly) (ν : ∀ p, Measure (ElementCentralizer (rationalToAdelicGL₄ K _ (γ p))))
    [∀ p, (ν p).IsHaarMeasure]
    (hint : ∀ p, Integrable (fun x => Ψ ((MonoidHom.id _ x)⁻¹ * (rationalToAdelicGL₄ K _ (γ p) * scA (aI c) ^ k p) * x))
      (qm (ElementCentralizer (rationalToAdelicGL₄ K _ (γ p))).subtype (ν p) μ))
    (hdist : ∀ p p', ∀ g ∈ Gam K n c, (MonoidHom.id _ g)⁻¹ * (rationalToAdelicGL₄ K _ (γ p) * scA (aI c) ^ k p) * g =
      rationalToAdelicGL₄ K _ (γ p') * scA (aI c) ^ k p' → p = p')
    (hcomp : ∀ γ'' ∈ Gam K n c, ∀ x, Ψ ((MonoidHom.id _ x)⁻¹ * γ'' * x) ≠ 0 →
      ∃ p, ∃ g ∈ Gam K n c, γ'' = (MonoidHom.id _ g)⁻¹ * (rationalToAdelicGL₄ K _ (γ p) * scA (aI c) ^ k p) * g) :
    ∃ E : ∀ p, Set (ElementCentralizer (rationalToAdelicGL₄ K _ (γ p))), (∀ p, IsFundamentalDomain ((Gam K n c).subgroupOf (ElementCentralizer (rationalToAdelicGL₄ K _ (γ p))))
      (E p) (ν p)) ∧ (∀ p, ν p (E p) < ⊤) ∧
      ∫ x in D, AutomorphicKernel (Gam K n c) Ψ x x ∂μ = ∑ p, (ν p).real (E p) *
        TwistedOrbitalIntegral₂ (ElementCentralizer (rationalToAdelicGL₄ K _ (γ p))).subtype (ν p) μ (MonoidHom.id _) (rationalToAdelicGL₄ K _ (γ p) * scA (aI c) ^ k p) Ψ := by
  haveI := hs.lgA; haveI := hs.uhA μ inferInstance; haveI := hs.cnt c
  haveI : ∀ p, LG (ElementCentralizer (rationalToAdelicGL₄ K _ (γ p))) := fun p => LG.sub _ (Set.isClosed_centralizer _)
  haveI : ∀ p, IsTwoSidedHaarMeasure (ν p) := fun p => IsTwoSidedHaarMeasure.of_comm' _ (fun x y =>
    Subtype.ext (((hAP K n hn).2.2.2 c hc (γ p) (hγ p)).2.1 x x.2 y y.2))
  choose E hE using fun p => fdE hAP hn c hc (γ p) (hγ p)
  refine ⟨E, fun p => (hE p (ν p) inferInstance).1, fun p => (hE p (ν p) inferInstance).2, ?_⟩
  have hz : ∀ p, ∀ g : GA K (Fin n), Commute ((scA (aI c) : GA K (Fin n)) ^ k p) g := fun p g => a_cen c _ g
  exact geo (GA K (Fin n)) μ (Gam K n c) D hD (MonoidHom.id _) continuous_id (fun g hg => hg) Ψ hΨ ι
    (fun p => ElementCentralizer (rationalToAdelicGL₄ K _ (γ p))) ν (fun p => (ElementCentralizer _).subtype) (fun p => (Gam K n c).subgroupOf (ElementCentralizer _)) E
    (fun p => rationalToAdelicGL₄ K _ (γ p) * scA (aI c) ^ k p)
    (fun p => ⟨isClosedEmbedding_elementCentralizer_subtype _, (hE p (ν p) inferInstance).1, (hE p (ν p) inferInstance).2, mem_gam c _ _,
      fun t => fix_cen _ _ _ (hz p) (Subgroup.mem_centralizer_singleton_iff.1 t.2),
      fun g => mem_map_subgroupOf_elementCentralizer_iff _ _ _ (hz p) g, hint p⟩) hdist hcomp
section L
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  {σ : L ≃ₐ[F] L} {m : ℕ} {T N : Finset (Pl F)} (b : BaseChangeDecomposition σ m n T N)
theorem th_gam (c : ℝ) (g : GA L (Fin n)) (hg : g ∈ Gam L n c) : th σ n g ∈ Gam L n c := by
  have : Gam L n c ≤ (Gam L n c).comap (th σ n) := sup_le (by
    rintro _ ⟨β, rfl⟩; rw [Subgroup.mem_comap, th_rat]; exact Subgroup.mem_sup_left ⟨_, rfl⟩)
    (by rw [Subgroup.zpowers_le, Subgroup.mem_comap, th_a]; exact Subgroup.mem_sup_right (Subgroup.mem_zpowers _))
  exact this hg
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
theorem twisted_geometric_side_expansion (hAP : AdelicToriProperties) (hn : 0 < n) (hsF : Soft F n) (hsL : Soft L n) (hιe : Topology.IsClosedEmbedding (iota b))
    (c : ℝ) (hc : 0 < c) (μ : Measure (GA L (Fin n))) [μ.IsHaarMeasure] (D : Set (GA L (Fin n)))
    (hD : IsFundamentalDomain (Gam L n c) D μ) (Φ : GA L (Fin n) → ℂ) (hΦ : Measurable Φ) {ι : Type} [Fintype ι]
    (γ : ι → GL (Fin n) F) (δ : ι → GL (Fin n) L) (k : ι → ℤ) (hγ : ∀ p, Irreducible (γ p).val.charpoly)
    (ν : ∀ p, Measure (ElementCentralizer (rationalToAdelicGL₄ F _ (γ p)))) [∀ p, (ν p).IsHaarMeasure]
    (hfix : ∀ p (t : ElementCentralizer (rationalToAdelicGL₄ F _ (γ p))), (th σ n (iota b t))⁻¹ * (rationalToAdelicGL₄ L _ (δ p) * scA (aI c) ^ k p) * iota b t =
      rationalToAdelicGL₄ L _ (δ p) * scA (aI c) ^ k p)
    (hstab : ∀ p β, β ∈ ((Gam F n c).subgroupOf (ElementCentralizer (rationalToAdelicGL₄ F _ (γ p)))).map ((iota b).comp (ElementCentralizer (rationalToAdelicGL₄ F _ (γ p))).subtype) ↔
      β ∈ Gam L n c ∧ (th σ n β)⁻¹ * (rationalToAdelicGL₄ L _ (δ p) * scA (aI c) ^ k p) * β = rationalToAdelicGL₄ L _ (δ p) * scA (aI c) ^ k p)
    (hint : ∀ p, Integrable (fun x => Φ ((th σ n x)⁻¹ * (rationalToAdelicGL₄ L _ (δ p) * scA (aI c) ^ k p) * x))
      (qm ((iota b).comp (ElementCentralizer (rationalToAdelicGL₄ F _ (γ p))).subtype) (ν p) μ))
    (hdist : ∀ p p', ∀ g ∈ Gam L n c, (th σ n g)⁻¹ * (rationalToAdelicGL₄ L _ (δ p) * scA (aI c) ^ k p) * g =
      rationalToAdelicGL₄ L _ (δ p') * scA (aI c) ^ k p' → p = p')
    (hcomp : ∀ δ' ∈ Gam L n c, ∀ x, Φ ((th σ n x)⁻¹ * δ' * x) ≠ 0 →
      ∃ p, ∃ g ∈ Gam L n c, δ' = (th σ n g)⁻¹ * (rationalToAdelicGL₄ L _ (δ p) * scA (aI c) ^ k p) * g) :
    ∃ E : ∀ p, Set (ElementCentralizer (rationalToAdelicGL₄ F _ (γ p))), (∀ p, IsFundamentalDomain ((Gam F n c).subgroupOf (ElementCentralizer (rationalToAdelicGL₄ F _ (γ p))))
      (E p) (ν p)) ∧ (∀ p, ν p (E p) < ⊤) ∧
      ∫ x in D, AutomorphicKernel (Gam L n c) Φ (AutomorphicRepresentationsGL.cjE σ.toRingEquiv x) x ∂μ = ∑ p, (ν p).real (E p) *
        TwistedOrbitalIntegral₂ ((iota b).comp (ElementCentralizer (rationalToAdelicGL₄ F _ (γ p))).subtype) (ν p) μ (th σ n) (rationalToAdelicGL₄ L _ (δ p) * scA (aI c) ^ k p) Φ := by
  haveI := hsL.lgA; haveI := hsF.lgA; haveI := hsL.uhA μ inferInstance; haveI := hsL.cnt c
  haveI : ∀ p, LG (ElementCentralizer (rationalToAdelicGL₄ F _ (γ p))) := fun p => LG.sub _ (Set.isClosed_centralizer _)
  haveI : ∀ p, IsTwoSidedHaarMeasure (ν p) := fun p => IsTwoSidedHaarMeasure.of_comm' _ (fun x y =>
    Subtype.ext (((hAP F n hn).2.2.2 c hc (γ p) (hγ p)).2.1 x x.2 y y.2))
  choose E hE using fun p => fdE hAP hn c hc (γ p) (hγ p)
  refine ⟨E, fun p => (hE p (ν p) inferInstance).1, fun p => (hE p (ν p) inferInstance).2, ?_⟩
  exact geo (GA L (Fin n)) μ (Gam L n c) D hD (th σ n) th_cont (fun g hg => th_gam c g hg) Φ hΦ ι
    (fun p => ElementCentralizer (rationalToAdelicGL₄ F _ (γ p))) ν (fun p => (iota b).comp (ElementCentralizer _).subtype) (fun p => (Gam F n c).subgroupOf (ElementCentralizer _)) E
    (fun p => rationalToAdelicGL₄ L _ (δ p) * scA (aI c) ^ k p)
    (fun p => ⟨hιe.comp (isClosedEmbedding_elementCentralizer_subtype _), (hE p (ν p) inferInstance).1, (hE p (ν p) inferInstance).2, mem_gam c _ _,
      hfix p, hstab p, hint p⟩) hdist hcomp
end L
end SimpleTraceFormula.GeometricComparison
end
end
section
open scoped Topology ENNReal
open MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.JacquetLanglandsGeometricSide
open Subgroup (mem_centralizer_singleton_iff)
section tor
variable {G A ι : Type} {B : ι → Type} [Group G] [Group A] [∀ u, Group (B u)] [TopologicalSpace G]
  [TopologicalSpace A] [∀ u, TopologicalSpace (B u)] [IsTopologicalGroup G]
  [IsTopologicalGroup A] [∀ u, IsTopologicalGroup (B u)]
  (e : G ≃ₜ* A × ∀ u, B u) (g : G)
def sT : ElementCentralizer g ≃ₜ* ElementCentralizer (e g).1 × ∀ u, ElementCentralizer ((e g).2 u) where
  toFun t := by
    have h : e t * e g = e g * e t := by rw [← map_mul, ← map_mul, mem_centralizer_singleton_iff.1 t.2]
    exact (⟨(e t).1, mem_centralizer_singleton_iff.2 (congrArg (·.1) h)⟩,
      fun u => ⟨(e t).2 u, mem_centralizer_singleton_iff.2 (congrFun (congrArg (·.2) h) u)⟩)
  invFun t := ⟨e.symm (t.1.1, fun u => (t.2 u).1), mem_centralizer_singleton_iff.2 (e.injective (by
    rw [map_mul, map_mul, e.apply_symm_apply]
    exact Prod.ext (mem_centralizer_singleton_iff.1 t.1.2)
      (funext fun u => mem_centralizer_singleton_iff.1 (t.2 u).2)))⟩
  left_inv t := Subtype.ext (by simp)
  right_inv t := by simp
  map_mul' s t := by ext <;> simp
  continuous_toFun := by
    refine Continuous.prodMk ?_ (continuous_pi fun u => ?_) <;> refine Continuous.subtype_mk ?_ _ <;> fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk (e.symm.continuous.comp ?_) _; fun_prop
theorem sT_fst (t : ElementCentralizer g) : ((sT e g t).1 : A) = (e t).1 := rfl
theorem sT_snd (t : ElementCentralizer g) (u) : ((sT e g t).2 u : B u) = (e t).2 u := rfl
end tor
def pm2 {TA A ι : Type} {TB B : ι → Type} [Group TA] [Group A] [∀ u, Group (TB u)] [∀ u, Group (B u)]
    (iA : TA →* A) (iB : ∀ u, TB u →* B u) : (TA × ∀ u, TB u) →* (A × ∀ u, B u) :=
  iA.prodMap (Pi.monoidHom fun u => (iB u).comp (Pi.evalMonoidHom _ u))
theorem prodPiMonoidHom_apply {TA A ι : Type} {TB B : ι → Type} [Group TA] [Group A] [∀ u, Group (TB u)] [∀ u, Group (B u)]
    (iA : TA →* A) (iB : ∀ u, TB u →* B u) (t) : pm2 iA iB t = (iA t.1, fun u => iB u (t.2 u)) := rfl
theorem isClosedEmbedding_prodPiMonoidHom {TA A ι : Type} {TB B : ι → Type} [Group TA] [Group A] [∀ u, Group (TB u)] [∀ u, Group (B u)]
    [TopologicalSpace TA] [TopologicalSpace A] [∀ u, TopologicalSpace (TB u)] [∀ u, TopologicalSpace (B u)]
    {iA : TA →* A} {iB : ∀ u, TB u →* B u} (hA : Topology.IsClosedEmbedding iA)
    (hB : ∀ u, Topology.IsClosedEmbedding (iB u)) : Topology.IsClosedEmbedding (pm2 iA iB) :=
  hA.prodMap (Topology.IsClosedEmbedding.piMap hB)
section uh
variable {T T' : Type} [Group T] [TopologicalSpace T] [MeasurableSpace T] [LG T]
  [Group T'] [TopologicalSpace T'] [MeasurableSpace T'] [LG T']
theorem isTwoSidedHaarMeasure_map (s : T ≃ₜ* T') (ν : Measure T) [IsTwoSidedHaarMeasure ν] : IsTwoSidedHaarMeasure (ν.map s) := by
  have : (ν.map s).IsHaarMeasure := ContinuousMulEquiv.isHaarMeasure_map ν s
  have : (ν.map s).IsMulRightInvariant := ⟨fun g => by
    have m1 : Measurable (s : T → T') := s.continuous.measurable
    rw [Measure.map_map (measurable_mul_const g) m1]
    have : (fun x => x * g) ∘ (s : T → T') = s ∘ (fun x => x * s.symm g) := funext fun x => by simp
    rw [this, ← Measure.map_map m1 (measurable_mul_const _), map_mul_right_eq_self]⟩
  exact IsTwoSidedHaarMeasure.of_right _
end uh
end SimpleTraceFormula.JacquetLanglandsGeometricSide
end
end
section
open scoped Topology ENNReal
open MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.JacquetLanglandsGeometricSide
section fac
variable {H A T T₁ ι : Type} [Fintype ι] {B T₂ : ι → Type}
  [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H]
  [Group A] [TopologicalSpace A] [MeasurableSpace A] [LG A]
  [∀ u, Group (B u)] [∀ u, TopologicalSpace (B u)] [∀ u, MeasurableSpace (B u)] [∀ u, LG (B u)]
  [Group T] [TopologicalSpace T] [MeasurableSpace T] [LG T]
  [Group T₁] [TopologicalSpace T₁] [MeasurableSpace T₁] [LG T₁]
  [∀ u, Group (T₂ u)] [∀ u, TopologicalSpace (T₂ u)] [∀ u, MeasurableSpace (T₂ u)] [∀ u, LG (T₂ u)]
theorem fac (hQT : QuotientIntegralTransport) (hQP : QuotientIntegralProduct) (μ : Measure H) [IsTwoSidedHaarMeasure μ] (μA : Measure A) [IsTwoSidedHaarMeasure μA] (μB : ∀ u, Measure (B u))
    [∀ u, IsTwoSidedHaarMeasure (μB u)] (ν₁ : Measure T₁) [IsTwoSidedHaarMeasure ν₁] (ν₂ : ∀ u, Measure (T₂ u)) [∀ u, IsTwoSidedHaarMeasure (ν₂ u)]
    (e : H ≃ₜ* A × ∀ u, B u) (he : μ.map e = μA.prod (Measure.pi μB))
    (i : T →* H) (hi : Topology.IsClosedEmbedding i) (j₁ : T₁ →* A) (hj₁ : Topology.IsClosedEmbedding j₁)
    (j₂ : ∀ u, T₂ u →* B u) (hj₂ : ∀ u, Topology.IsClosedEmbedding (j₂ u))
    (s : T ≃ₜ* T₁ × ∀ u, T₂ u) (hs : ∀ t, e (i t) = (j₁ (s t).1, fun u => j₂ u ((s t).2 u)))
    (δ : H) (FA : A → ℂ) (FB : ∀ u, B u → ℂ) (hA : Measurable FA) (hB : ∀ u, Measurable (FB u))
    (cA : ∀ t, (j₁ t)⁻¹ * (e δ).1 * j₁ t = (e δ).1) (cB : ∀ u t, (j₂ u t)⁻¹ * (e δ).2 u * j₂ u t = (e δ).2 u)
    (iA : Integrable (fun x => FA (x⁻¹ * (e δ).1 * x)) (qm j₁ ν₁ μA))
    (iB : ∀ u, Integrable (fun x => FB u (x⁻¹ * (e δ).2 u * x)) (qm (j₂ u) (ν₂ u) (μB u))) :
    haveI := isTwoSidedHaarMeasure_map s.symm (ν₁.prod (Measure.pi ν₂))
    Integrable (fun x => FA (e (x⁻¹ * δ * x)).1 * ∏ u, FB u ((e (x⁻¹ * δ * x)).2 u))
      (qm i ((ν₁.prod (Measure.pi ν₂)).map s.symm) μ) ∧
    TwistedOrbitalIntegral₂ i ((ν₁.prod (Measure.pi ν₂)).map s.symm) μ id δ (fun y => FA (e y).1 * ∏ u, FB u ((e y).2 u)) =
      TwistedOrbitalIntegral₂ j₁ ν₁ μA id (e δ).1 FA * ∏ u, TwistedOrbitalIntegral₂ (j₂ u) (ν₂ u) (μB u) id ((e δ).2 u) (FB u) := by
  haveI := isTwoSidedHaarMeasure_map s.symm (ν₁.prod (Measure.pi ν₂))
  let jp : (∀ u, T₂ u) →* ∀ u, B u := MonoidHom.pi fun u => (j₂ u).comp (Pi.evalMonoidHom _ u)
  have hjp : Topology.IsClosedEmbedding jp := Topology.IsClosedEmbedding.piMap hj₂
  let FA' : A → ℂ := fun x => FA (x⁻¹ * (e δ).1 * x)
  let FP : (∀ u, B u) → ℂ := fun y => ∏ u, FB u ((y u)⁻¹ * (e δ).2 u * y u)
  have vA : Inv j₁ FA' := GeometricComparison.inv_tw j₁ (MonoidHom.id A) _ FA cA
  have mA : Measurable FA' := hA.comp (by fun_prop)
  have qp := hQP ι T₂ B ν₂ μB j₂ hj₂ (fun u x => FB u (x⁻¹ * (e δ).2 u * x))
    (fun u => ⟨(hB u).comp (by fun_prop), GeometricComparison.inv_tw (j₂ u) (MonoidHom.id _) _ (FB u) (cB u), iB u⟩) jp
    (fun t u => rfl)
  have vP : Inv jp FP := fun t y => by
    simp only [FP]; refine Finset.prod_congr rfl fun u _ => ?_
    exact GeometricComparison.inv_tw (j₂ u) (MonoidHom.id _) _ (FB u) (cB u) (t u) (y u)
  have mP : Measurable FP := Finset.measurable_prod _ fun u _ => (hB u).comp (by fun_prop)
  have q3 := (hQT T₁ A ν₁ μA j₁ hj₁ (∀ u, T₂ u) (∀ u, B u) (Measure.pi ν₂) (Measure.pi μB) jp hjp).2.2
    FA' FP mA vA mP vP iA qp.1
  let F' : A × (∀ u, B u) → ℂ := fun y => FA' y.1 * FP y.2
  have vF : Inv (j₁.prodMap jp) F' := GeometricComparison.inv_prod vA vP
  have mF : Measurable F' := (mA.comp measurable_fst).mul (mP.comp measurable_snd)
  have tr := GeometricComparison.transport hQT (ν₁.prod (Measure.pi ν₂)) μ (μA.prod (Measure.pi μB)) i hi (j₁.prodMap jp)
    (hj₁.prodMap hjp) e s he hs F' mF vF
  have key : ∀ x, F' (e x) = FA (e (x⁻¹ * δ * x)).1 * ∏ u, FB u ((e (x⁻¹ * δ * x)).2 u) := fun x => by
    simp only [F', FA', FP, map_mul, map_inv, Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv,
      Pi.mul_apply, Pi.inv_apply]
  simp only [key] at tr
  refine ⟨tr.1.2 q3.1, ?_⟩
  simp only [TwistedOrbitalIntegral₂, id]
  rw [tr.2, q3.2, qp.2]
end fac
end SimpleTraceFormula.JacquetLanglandsGeometricSide
end
end
section
open scoped Topology ENNReal
open MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.JacquetLanglandsGeometricSide
section win
variable {H T : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H]
  [Group T] [TopologicalSpace T] [MeasurableSpace T] [LG T]
instance countable_zpowers_torus (l : T) : Countable (Subgroup.zpowers l) :=
  Function.Surjective.countable (f := fun k : ℤ => (⟨l ^ k, k, rfl⟩ : Subgroup.zpowers l))
    fun ⟨_, k, hk⟩ => ⟨k, Subtype.ext hk⟩
theorem fd_pre (ν : Measure T) (i : T →* H) (hi : Continuous i) (l : T) (D : Set H) (hD : MeasurableSet D)
    (hu : ∀ x, ∃! k : ℤ, i l ^ k * x ∈ D) : IsFundamentalDomain (Subgroup.zpowers l) (i ⁻¹' D) ν := by
  refine IsFundamentalDomain.mk' (hD.preimage hi.measurable).nullMeasurableSet fun x => ?_
  obtain ⟨k, hk, hk'⟩ := hu (i x)
  refine ⟨⟨l ^ k, k, rfl⟩, ?_, ?_⟩
  · show i (l ^ k * x) ∈ D; rwa [map_mul, map_zpow]
  · rintro ⟨_, m, rfl⟩ (hm : i ((l ^ m) * x) ∈ D)
    rw [map_mul, map_zpow] at hm
    exact Subtype.ext (by simp [hk' m hm])
theorem fd_map (μ : Measure H) (i : T →* H) (l : T) (D : Set H) (hD : MeasurableSet D)
    (hu : ∀ x, ∃! k : ℤ, i l ^ k * x ∈ D) : IsFundamentalDomain ((Subgroup.zpowers l).map i) D μ := by
  refine IsFundamentalDomain.mk' hD.nullMeasurableSet fun x => ?_
  obtain ⟨k, hk, hk'⟩ := hu x
  refine ⟨⟨i l ^ k, l ^ k, ⟨k, rfl⟩, map_zpow _ _ _⟩, hk, ?_⟩
  rintro ⟨_, _, ⟨m, rfl⟩, rfl⟩ (hm : i ((l ^ m)) * x ∈ D)
  rw [map_zpow] at hm
  exact Subtype.ext (by simp [hk' m hm, map_zpow])
theorem setIntegral_eq_measureReal_mul_integral_qm (hQM : QuotientIntegralExistence) (μ : Measure H) [IsTwoSidedHaarMeasure μ] (ν : Measure T) [IsTwoSidedHaarMeasure ν] (i : T →* H)
    (hi : Topology.IsClosedEmbedding i) (l : T) (D : Set H) (hD : MeasurableSet D)
    (hu : ∀ x, ∃! k : ℤ, i l ^ k * x ∈ D) (F : H → ℂ) (hF : Measurable F) (vF : Inv i F)
    (iF : Integrable F (qm i ν μ)) (hE : ν (i ⁻¹' D) < ⊤) :
    ∫ x in D, F x ∂μ = ν.real (i ⁻¹' D) * ∫ x, F x ∂qm i ν μ :=
  ((hQM T H ν μ i hi).2.2.2.2.2 (Subgroup.zpowers l) (i ⁻¹' D) D (fd_pre ν i hi.continuous l D hD hu)
    (fd_map μ i l D hD hu)).2 F hF vF iF hE |>.2
theorem vol_eq (ν : Measure T) [IsTwoSidedHaarMeasure ν] (l : T) {E E' : Set T} (h : IsFundamentalDomain (Subgroup.zpowers l) E ν)
    (h' : IsFundamentalDomain (Subgroup.zpowers l) E' ν) : ν E = ν E' := h.measure_eq h'
theorem vol_ne (ν : Measure T) [IsTwoSidedHaarMeasure ν] (l : T) {E : Set T} (h : IsFundamentalDomain (Subgroup.zpowers l) E ν) :
    ν E ≠ 0 := h.measure_ne_zero (NeZero.ne ν)
end win
end SimpleTraceFormula.JacquetLanglandsGeometricSide
end
end
section
open scoped Topology ENNReal
open MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.JacquetLanglandsGeometricSide
section loc
variable {H H' T : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H]
  [Group H'] [TopologicalSpace H'] [MeasurableSpace H'] [LG H']
  [Group T] [TopologicalSpace T] [MeasurableSpace T] [LG T]
theorem quotient_integral_eq_of_setIntegral_eq (hQM : QuotientIntegralExistence) (μ : Measure H) [IsTwoSidedHaarMeasure μ] (μ' : Measure H') [IsTwoSidedHaarMeasure μ'] (ν : Measure T) [IsTwoSidedHaarMeasure ν]
    (i : T →* H) (hi : Topology.IsClosedEmbedding i) (j : T →* H') (hj : Topology.IsClosedEmbedding j) (l : T)
    (D : Set H) (hD : MeasurableSet D) (hu : ∀ x, ∃! k : ℤ, i l ^ k * x ∈ D)
    (D' : Set H') (hD' : MeasurableSet D') (hu' : ∀ x, ∃! k : ℤ, j l ^ k * x ∈ D')
    (F : H → ℂ) (hF : Measurable F) (vF : Inv i F) (iF : Integrable F (qm i ν μ))
    (F' : H' → ℂ) (hF' : Measurable F') (vF' : Inv j F') (iF' : Integrable F' (qm j ν μ'))
    (hE : ν (j ⁻¹' D') < ⊤) (hOZ : ∫ x in D, F x ∂μ = ∫ x in D', F' x ∂μ') :
    ∫ x, F x ∂qm i ν μ = ∫ x, F' x ∂qm j ν μ' := by
  have e1 := vol_eq ν l (fd_pre ν i hi.continuous l D hD hu) (fd_pre ν j hj.continuous l D' hD' hu')
  have hE0 : ν (i ⁻¹' D) < ⊤ := e1 ▸ hE
  rw [setIntegral_eq_measureReal_mul_integral_qm hQM μ ν i hi l D hD hu F hF vF iF hE0, setIntegral_eq_measureReal_mul_integral_qm hQM μ' ν j hj l D' hD' hu' F' hF' vF' iF' hE] at hOZ
  have hne : ν.real (i ⁻¹' D) ≠ 0 := ENNReal.toReal_ne_zero.2
    ⟨vol_ne ν l (fd_pre ν i hi.continuous l D hD hu), hE0.ne⟩
  rw [show ν.real (j ⁻¹' D') = ν.real (i ⁻¹' D) by simp [Measure.real, e1]] at hOZ
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hne) hOZ
theorem int_cpt (hQM : QuotientIntegralExistence) (μ' : Measure H') [IsTwoSidedHaarMeasure μ'] (ν : Measure T) [IsTwoSidedHaarMeasure ν] (j : T →* H')
    (hj : Topology.IsClosedEmbedding j) (l : T) (Q : Set H') (hQ : IsCompact Q) (hc : ∀ x, ∃ k : ℤ, j l ^ k * x ∈ Q)
    (F : H' → ℂ) (hF : Measurable F) (vF : Inv j F) (hb : ∃ C, ∀ x, ‖F x‖ ≤ C) : Integrable F (qm j ν μ') :=
  (hQM T H' ν μ' j hj).2.2.1 F hF vF hb ⟨Q, hQ, fun x _ => by
    obtain ⟨k, hk⟩ := hc x
    exact ⟨l ^ (-k), _, hk, by rw [map_zpow, ← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul]⟩⟩
end loc
end SimpleTraceFormula.JacquetLanglandsGeometricSide
end
end
section
open scoped Topology ENNReal
open MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.JacquetLanglandsGeometricSide
section cj
variable {H T : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H]
  [Group T] [TopologicalSpace T] [MeasurableSpace T] [LG T]
def cjT (y : H) (i : T →* H) : T →* H := (MulAut.conj y).toMonoidHom.comp i
theorem conjHom_apply₂ (y : H) (i : T →* H) (t : T) : cjT y i t = y * i t * y⁻¹ := rfl
theorem isClosedEmbedding_conjHom (y : H) {i : T →* H} (hi : Topology.IsClosedEmbedding i) : Topology.IsClosedEmbedding (cjT y i) := by
  have : (cjT y i : T → H) = ((Homeomorph.mulLeft y).trans (Homeomorph.mulRight y⁻¹)) ∘ i := funext fun t => rfl
  rw [this]; exact ((Homeomorph.mulLeft y).trans (Homeomorph.mulRight y⁻¹)).isClosedEmbedding.comp hi
theorem twistedOrbitalIntegral_conj (hQT : QuotientIntegralTransport) (μ : Measure H) [IsTwoSidedHaarMeasure μ] (ν : Measure T) [IsTwoSidedHaarMeasure ν] (i : T →* H)
    (hi : Topology.IsClosedEmbedding i) (y δ : H) (φ : H → ℂ) (hφ : Measurable φ)
    (hc : ∀ t, (i t)⁻¹ * δ * i t = δ) :
    (Integrable (fun x => φ (x⁻¹ * δ * x)) (qm i ν μ) ↔
      Integrable (fun x => φ (x⁻¹ * (y * δ * y⁻¹) * x)) (qm (cjT y i) ν μ)) ∧
    TwistedOrbitalIntegral₂ (cjT y i) ν μ id (y * δ * y⁻¹) φ = TwistedOrbitalIntegral₂ i ν μ id δ φ := by
  have hc' : ∀ t, (cjT y i t)⁻¹ * (y * δ * y⁻¹) * cjT y i t = y * δ * y⁻¹ := fun t => by
    rw [conjHom_apply₂]
    calc (y * i t * y⁻¹)⁻¹ * (y * δ * y⁻¹) * (y * i t * y⁻¹) = y * ((i t)⁻¹ * δ * i t) * y⁻¹ := by group
      _ = _ := by rw [hc]
  have vF := GeometricComparison.inv_tw (cjT y i) (MonoidHom.id H) _ φ hc'
  have mF : Measurable fun x : H => φ (x⁻¹ * (y * δ * y⁻¹) * x) := hφ.comp (by fun_prop)
  have q := (hQT T H ν μ i hi T H ν μ (cjT y i) (isClosedEmbedding_conjHom y hi)).1 (MeasurableEquiv.refl T)
    (Homeomorph.mulLeft y).toMeasurableEquiv 1 1 one_ne_zero one_ne_zero (by rw [one_smul]; exact Measure.map_id)
    (by rw [one_smul]; exact map_mul_left_eq_self μ y) (fun t x => by
      change y * (i t * x) = y * i t * y⁻¹ * (y * x); group) _ mF vF
  have key : ∀ x, φ (((Homeomorph.mulLeft y).toMeasurableEquiv x)⁻¹ * (y * δ * y⁻¹) *
      (Homeomorph.mulLeft y).toMeasurableEquiv x) = φ (x⁻¹ * δ * x) := fun x => by
    congr 1; change (y * x)⁻¹ * (y * δ * y⁻¹) * (y * x) = _; group
  simp only [Function.comp_def, key, NNReal.coe_one, Complex.ofReal_one, one_mul] at q
  exact ⟨q.1, by simp only [TwistedOrbitalIntegral₂, id]; exact q.2.symm⟩
end cj
end SimpleTraceFormula.JacquetLanglandsGeometricSide
end
end
section
open scoped Topology ENNReal
open MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.JacquetLanglandsGeometricSide
section cls
variable {H H' A ι : Type} [Fintype ι] {B B' : ι → Type}
  [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H]
  [Group H'] [TopologicalSpace H'] [MeasurableSpace H'] [LG H']
  [Group A] [TopologicalSpace A] [MeasurableSpace A] [LG A]
  [∀ u, Group (B u)] [∀ u, TopologicalSpace (B u)] [∀ u, MeasurableSpace (B u)] [∀ u, LG (B u)]
  [∀ u, Group (B' u)] [∀ u, TopologicalSpace (B' u)] [∀ u, MeasurableSpace (B' u)] [∀ u, LG (B' u)]
def iB (e : H ≃ₜ* A × ∀ u, B u) (e' : H' ≃ₜ* A × ∀ u, B' u) (γ₀ : H) (y : A)
    (j : ∀ u, ElementCentralizer ((e γ₀).2 u) →* B' u) : ElementCentralizer γ₀ →* H' :=
  (e'.symm : (A × ∀ u, B' u) →* H').comp ((pm2 (cjT y (ElementCentralizer (e γ₀).1).subtype) j).comp (sT e γ₀))
theorem sub_emb {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] (g : G) :
    Topology.IsClosedEmbedding (ElementCentralizer g).subtype :=
  ⟨Topology.IsEmbedding.subtypeVal, by
    rw [Subgroup.coe_subtype, Subtype.range_coe_subtype]
    have : {x | x ∈ ElementCentralizer g} = {k : G | k * g = g * k} := Set.ext fun k => Subgroup.mem_centralizer_singleton_iff
    rw [this]; exact isClosed_eq (continuous_mul_const g) (continuous_const_mul g)⟩
theorem isClosedEmbedding_iB (e : H ≃ₜ* A × ∀ u, B u) (e' : H' ≃ₜ* A × ∀ u, B' u) (γ₀ : H) (y : A)
    (j : ∀ u, ElementCentralizer ((e γ₀).2 u) →* B' u) (hj : ∀ u, Topology.IsClosedEmbedding (j u)) :
    Topology.IsClosedEmbedding (iB e e' γ₀ y j) := by
  have hc : Topology.IsClosedEmbedding (cjT y (ElementCentralizer (e γ₀).1).subtype) := by
    have hh : (cjT y (ElementCentralizer (e γ₀).1).subtype : _ → A) =
        ((Homeomorph.mulLeft y).trans (Homeomorph.mulRight y⁻¹)) ∘ (ElementCentralizer (e γ₀).1).subtype := funext fun t => rfl
    rw [hh]; exact ((Homeomorph.mulLeft y).trans (Homeomorph.mulRight y⁻¹)).isClosedEmbedding.comp (sub_emb _)
  exact e'.symm.toHomeomorph.isClosedEmbedding.comp
    ((isClosedEmbedding_prodPiMonoidHom hc hj).comp (sT e γ₀).toHomeomorph.isClosedEmbedding)
theorem decomposition_centralizerEmbedding (e : H ≃ₜ* A × ∀ u, B u) (e' : H' ≃ₜ* A × ∀ u, B' u) (γ₀ : H) (y : A)
    (j : ∀ u, ElementCentralizer ((e γ₀).2 u) →* B' u) (t : ElementCentralizer γ₀) :
    e' (iB e e' γ₀ y j t) = (cjT y (ElementCentralizer (e γ₀).1).subtype (sT e γ₀ t).1, fun u => j u ((sT e γ₀ t).2 u)) := by
  simp only [iB, MonoidHom.comp_apply]
  exact e'.apply_symm_apply _
end cls
end SimpleTraceFormula.JacquetLanglandsGeometricSide
end
end
section
open scoped Topology ENNReal
open MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.JacquetLanglandsGeometricSide
section cls
variable {H H' A ι : Type} [Fintype ι] {B B' : ι → Type}
  [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H]
  [Group H'] [TopologicalSpace H'] [MeasurableSpace H'] [LG H']
  [Group A] [TopologicalSpace A] [MeasurableSpace A] [LG A]
  [∀ u, Group (B u)] [∀ u, TopologicalSpace (B u)] [∀ u, MeasurableSpace (B u)] [∀ u, LG (B u)]
  [∀ u, Group (B' u)] [∀ u, TopologicalSpace (B' u)] [∀ u, MeasurableSpace (B' u)] [∀ u, LG (B' u)]
theorem cls_eq (hQT : QuotientIntegralTransport) (hQP : QuotientIntegralProduct) (μ : Measure H) [IsTwoSidedHaarMeasure μ] (μ' : Measure H') [IsTwoSidedHaarMeasure μ'] (μA : Measure A) [IsTwoSidedHaarMeasure μA]
    (m : ∀ u, Measure (B u)) [∀ u, IsTwoSidedHaarMeasure (m u)] (m' : ∀ u, Measure (B' u)) [∀ u, IsTwoSidedHaarMeasure (m' u)]
    (e : H ≃ₜ* A × ∀ u, B u) (he : μ.map e = μA.prod (Measure.pi m))
    (e' : H' ≃ₜ* A × ∀ u, B' u) (he' : μ'.map e' = μA.prod (Measure.pi m'))
    (γ₀ δ : H) (δ' : H') (y c : A) (hδ1 : (e δ).1 = (e γ₀).1 * c) (hδ2 : (e δ).2 = (e γ₀).2)
    (hc : ∀ x, c * x = x * c) (hδ'1 : (e' δ').1 = y * (e δ).1 * y⁻¹)
    (j : ∀ u, ElementCentralizer ((e γ₀).2 u) →* B' u) (hj : ∀ u, Topology.IsClosedEmbedding (j u))
    (hjc : ∀ u t, (j u t)⁻¹ * (e' δ').2 u * j u t = (e' δ').2 u)
    [LG (ElementCentralizer γ₀)] [LG (ElementCentralizer (e γ₀).1)] [∀ u, LG (ElementCentralizer ((e γ₀).2 u))]
    (ν₁ : Measure (ElementCentralizer (e γ₀).1)) [IsTwoSidedHaarMeasure ν₁] (ν₂ : ∀ u, Measure (ElementCentralizer ((e γ₀).2 u))) [∀ u, IsTwoSidedHaarMeasure (ν₂ u)]
    (FA : A → ℂ) (FB : ∀ u, B u → ℂ) (FB' : ∀ u, B' u → ℂ) (hA : Measurable FA)
    (hB : ∀ u, Measurable (FB u)) (hB' : ∀ u, Measurable (FB' u))
    (iA : Integrable (fun x => FA (x⁻¹ * (e δ).1 * x)) (qm (ElementCentralizer (e γ₀).1).subtype ν₁ μA))
    (hloc : ∀ u, Integrable (fun x => FB u (x⁻¹ * (e γ₀).2 u * x)) (qm (ElementCentralizer ((e γ₀).2 u)).subtype (ν₂ u) (m u)) ∧
      Integrable (fun x => FB' u (x⁻¹ * (e' δ').2 u * x)) (qm (j u) (ν₂ u) (m' u)) ∧
      TwistedOrbitalIntegral₂ (ElementCentralizer ((e γ₀).2 u)).subtype (ν₂ u) (m u) id ((e γ₀).2 u) (FB u) =
        TwistedOrbitalIntegral₂ (j u) (ν₂ u) (m' u) id ((e' δ').2 u) (FB' u)) :
    Integrable (fun x => FA (e (x⁻¹ * δ * x)).1 * ∏ u, FB u ((e (x⁻¹ * δ * x)).2 u))
      (qm (ElementCentralizer γ₀).subtype ((ν₁.prod (Measure.pi ν₂)).map (sT e γ₀).symm) μ) ∧
    Integrable (fun x => FA (e' (x⁻¹ * δ' * x)).1 * ∏ u, FB' u ((e' (x⁻¹ * δ' * x)).2 u))
      (qm (iB e e' γ₀ y j) ((ν₁.prod (Measure.pi ν₂)).map (sT e γ₀).symm) μ') ∧
    TwistedOrbitalIntegral₂ (ElementCentralizer γ₀).subtype ((ν₁.prod (Measure.pi ν₂)).map (sT e γ₀).symm) μ id δ
                             (fun x => FA (e x).1 * ∏ u, FB u ((e x).2 u)) =
      TwistedOrbitalIntegral₂ (iB e e' γ₀ y j) ((ν₁.prod (Measure.pi ν₂)).map (sT e γ₀).symm) μ' id δ'
        (fun x => FA (e' x).1 * ∏ u, FB' u ((e' x).2 u)) := by
  have cA : ∀ t : ElementCentralizer (e γ₀).1, ((ElementCentralizer (e γ₀).1).subtype t)⁻¹ * (e δ).1 * (ElementCentralizer (e γ₀).1).subtype t = (e δ).1 := by
    intro t
    have ht := Subgroup.mem_centralizer_singleton_iff.1 t.2
    simp only [Subgroup.coe_subtype, hδ1]
    have h2 : (t : A) * ((e γ₀).1 * c) = (e γ₀).1 * c * t := by
      rw [← mul_assoc, ht, mul_assoc, (hc (t : A)).symm, ← mul_assoc]
    rw [mul_assoc, ← h2, ← mul_assoc, inv_mul_cancel, one_mul]
  have cB : ∀ u (t : ElementCentralizer ((e γ₀).2 u)), ((ElementCentralizer ((e γ₀).2 u)).subtype t)⁻¹ * (e δ).2 u *
      (ElementCentralizer ((e γ₀).2 u)).subtype t = (e δ).2 u := by
    intro u t
    have ht := Subgroup.mem_centralizer_singleton_iff.1 t.2
    simp only [Subgroup.coe_subtype, hδ2]
    rw [mul_assoc, ← ht, ← mul_assoc, inv_mul_cancel, one_mul]
  have iB0 : ∀ u, Integrable (fun x => FB u (x⁻¹ * (e δ).2 u * x)) (qm (ElementCentralizer ((e γ₀).2 u)).subtype (ν₂ u) (m u)) :=
    fun u => by rw [hδ2]; exact (hloc u).1
  have G := fac hQT hQP μ μA m ν₁ ν₂ e he (ElementCentralizer γ₀).subtype (sub_emb γ₀) (ElementCentralizer (e γ₀).1).subtype (sub_emb _)
    (fun u => (ElementCentralizer ((e γ₀).2 u)).subtype) (fun u => sub_emb _) (sT e γ₀) (fun t => rfl) δ FA FB hA hB cA cB iA iB0
  have hcj : Topology.IsClosedEmbedding (cjT y (ElementCentralizer (e γ₀).1).subtype) := isClosedEmbedding_conjHom y (sub_emb _)
  have co := twistedOrbitalIntegral_conj hQT μA ν₁ (ElementCentralizer (e γ₀).1).subtype (sub_emb _) y (e δ).1 FA hA cA
  have cA' : ∀ t, (cjT y (ElementCentralizer (e γ₀).1).subtype t)⁻¹ * (e' δ').1 * cjT y (ElementCentralizer (e γ₀).1).subtype t = (e' δ').1 := by
    intro t; rw [hδ'1, conjHom_apply₂]
    have := cA t
    calc (y * (ElementCentralizer (e γ₀).1).subtype t * y⁻¹)⁻¹ * (y * (e δ).1 * y⁻¹) * (y * (ElementCentralizer (e γ₀).1).subtype t * y⁻¹)
        = y * (((ElementCentralizer (e γ₀).1).subtype t)⁻¹ * (e δ).1 * (ElementCentralizer (e γ₀).1).subtype t) * y⁻¹ := by group
      _ = _ := by rw [this]
  have iA' : Integrable (fun x => FA (x⁻¹ * (e' δ').1 * x)) (qm (cjT y (ElementCentralizer (e γ₀).1).subtype) ν₁ μA) := by
    rw [hδ'1]; exact co.1.1 iA
  have B := fac hQT hQP μ' μA m' ν₁ ν₂ e' he' (iB e e' γ₀ y j) (isClosedEmbedding_iB e e' γ₀ y j hj)
    (cjT y (ElementCentralizer (e γ₀).1).subtype) hcj j hj (sT e γ₀) (decomposition_centralizerEmbedding e e' γ₀ y j) δ' FA FB' hA hB' cA' hjc iA'
    (fun u => (hloc u).2.1)
  refine ⟨G.1, B.1, ?_⟩
  rw [G.2, B.2, hδ'1, co.2]
  congr 1
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [hδ2]; exact (hloc u).2.2
end cls
end SimpleTraceFormula.JacquetLanglandsGeometricSide
end
end
section
open scoped Topology ENNReal
open MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
open Polynomial
namespace SimpleTraceFormula.JacquetLanglandsGeometricSide
section tau
variable {K A D : Type} [NontriviallyNormedField K] [CompleteSpace K]
  [Ring A] [Algebra K A] [TopologicalSpace A] [IsTopologicalRing A] [ContinuousSMul K A] [T2Space A]
  [FiniteDimensional K A]
  [Ring D] [Algebra K D] [TopologicalSpace D] [IsTopologicalRing D] [ContinuousSMul K D] [T2Space D]
  [FiniteDimensional K D]
variable (x : A) (y : D) (h : ∀ p : K[X], aeval x p = 0 ↔ aeval y p = 0)
include h
def ka : (aeval (R := K) x).range →ₐ[K] D :=
  (Ideal.Quotient.liftₐ (RingHom.ker (aeval (R := K) x)) (aeval y) fun p hp => (h p).1 hp).comp
    (Ideal.quotientKerEquivRange (aeval (R := K) x)).symm.toAlgHom
theorem aevalRangeMap_apply (p : K[X]) : ka x y h ⟨aeval x p, p, rfl⟩ = aeval y p := by
  have : (Ideal.quotientKerEquivRange (aeval (R := K) x)).symm ⟨aeval x p, p, rfl⟩ =
      Ideal.Quotient.mk _ p := by
    rw [AlgEquiv.symm_apply_eq]; rfl
  simp only [ka, AlgHom.comp_apply]
  erw [this]; rfl
theorem ka_apply_aeval_range (r : (aeval (R := K) x).range) (p : K[X]) (hp : aeval x p = r.1) : ka x y h r = aeval y p := by
  rw [show r = ⟨aeval x p, p, rfl⟩ from Subtype.ext hp.symm, aevalRangeMap_apply]
theorem aevalRangeMap_mem (r : (aeval (R := K) x).range) : ka x y h r ∈ (aeval (R := K) y).range := by
  obtain ⟨p, hp⟩ := (AlgHom.mem_range _).1 r.2
  exact ⟨p, (ka_apply_aeval_range x y h r p hp).symm⟩
theorem ex_ext : ∃ L : A →L[K] D, ∀ r : (aeval (R := K) x).range, L r = ka x y h r := by
  obtain ⟨L, hL⟩ := LinearMap.exists_extend (p := Subalgebra.toSubmodule (aeval (R := K) x).range)
    (ka x y h).toLinearMap
  exact ⟨⟨L, LinearMap.continuous_of_finiteDimensional L⟩, fun r => LinearMap.congr_fun hL r⟩
end tau
section unit
variable {K A D : Type} [NontriviallyNormedField K] [CompleteSpace K]
  [Ring A] [Algebra K A] [TopologicalSpace A] [IsTopologicalRing A] [ContinuousSMul K A] [T2Space A]
  [FiniteDimensional K A]
  [Ring D] [Algebra K D] [TopologicalSpace D] [IsTopologicalRing D] [ContinuousSMul K D] [T2Space D]
  [FiniteDimensional K D]
variable {g : Aˣ} {g' : Dˣ} (h : ∀ p : K[X], aeval g.val p = 0 ↔ aeval g'.val p = 0)
  (hm : ∀ a : Aˣ, a ∈ ElementCentralizer g ↔ a.val ∈ (aeval (R := K) g.val).range)
include h hm
def jt : ElementCentralizer g →* Dˣ where
  toFun t := ⟨ka _ _ h ⟨t.1.val, (hm _).1 t.2⟩, ka _ _ h ⟨(t.1⁻¹).val, (hm _).1 (inv_mem t.2)⟩, by
      rw [← map_mul, ← map_one (ka g.val g'.val h)]; congr 1; ext; simp, by
      rw [← map_mul, ← map_one (ka g.val g'.val h)]; congr 1; ext; simp⟩
  map_one' := Units.ext (by simp only [OneMemClass.coe_one, Units.val_one]; rw [← map_one (ka g.val g'.val h)]; rfl)
  map_mul' s t := Units.ext (by simp only [Subgroup.coe_mul, Units.val_mul]; rw [← map_mul]; rfl)
theorem jt_val_eq_aeval (t : ElementCentralizer g) (p : K[X]) (hp : aeval g.val p = t.1.val) : (jt h hm t).val = aeval g'.val p :=
  ka_apply_aeval_range _ _ h _ p hp
theorem jt_inv_val_eq_ka (t : ElementCentralizer g) : ((jt h hm t)⁻¹).val = ka _ _ h ⟨(t.1⁻¹).val, (hm _).1 (inv_mem t.2)⟩ := rfl
end unit
end SimpleTraceFormula.JacquetLanglandsGeometricSide
end
end
section
open scoped Topology ENNReal
open MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
open Polynomial
namespace SimpleTraceFormula.JacquetLanglandsGeometricSide
theorem comm_aeval {K R : Type} [Field K] [Ring R] [Algebra K R] (z : R) (p : K[X]) :
    aeval z p * z = z * aeval z p := by
  calc aeval z p * z = aeval z (p * X) := by simp
    _ = aeval z (X * p) := by rw [mul_comm]
    _ = z * aeval z p := by simp
section unit
variable {K A D : Type} [NontriviallyNormedField K] [CompleteSpace K]
  [Ring A] [Algebra K A] [TopologicalSpace A] [IsTopologicalRing A] [ContinuousSMul K A] [T2Space A]
  [FiniteDimensional K A]
  [Ring D] [Algebra K D] [TopologicalSpace D] [IsTopologicalRing D] [ContinuousSMul K D] [T2Space D]
  [FiniteDimensional K D]
variable {g : Aˣ} {g' : Dˣ} (h : ∀ p : K[X], aeval g.val p = 0 ↔ aeval g'.val p = 0)
  (hm : ∀ a : Aˣ, a ∈ ElementCentralizer g ↔ a.val ∈ (aeval (R := K) g.val).range)
include h hm
theorem jt_mul_comm (t : ElementCentralizer g) : jt h hm t * g' = g' * jt h hm t := by
  obtain ⟨p, hp⟩ := (AlgHom.mem_range _).1 ((hm _).1 t.2)
  exact Units.ext (by simp only [Units.val_mul, jt_val_eq_aeval h hm t p hp]; exact comm_aeval _ _)
theorem isClosedEmbedding_jt : Topology.IsClosedEmbedding (jt h hm) := by
  obtain ⟨L, hL⟩ := ex_ext _ _ h
  have h' : ∀ p : K[X], aeval g'.val p = 0 ↔ aeval g.val p = 0 := fun p => (h p).symm
  obtain ⟨L', hL'⟩ := ex_ext _ _ h'
  have back : ∀ (t : Aˣ) (ht : t.val ∈ (aeval (R := K) g.val).range),
      L' (ka _ _ h ⟨t.val, ht⟩) = t.val := fun t ht => by
    obtain ⟨p, hp⟩ := (AlgHom.mem_range _).1 ht
    rw [ka_apply_aeval_range _ _ h _ p hp, show aeval g'.val p = ((⟨aeval g'.val p, p, rfl⟩ : (aeval (R := K) g'.val).range) : D)
      from rfl, hL', aevalRangeMap_apply, hp]
  have cv : Continuous fun t : ElementCentralizer g => (jt h hm t).val := by
    have : (fun t : ElementCentralizer g => (jt h hm t).val) = fun t => L t.1.val := funext fun t => (hL _).symm
    rw [this]; fun_prop
  have ci : Continuous fun t : ElementCentralizer g => ((jt h hm t)⁻¹).val := by
    have : (fun t : ElementCentralizer g => ((jt h hm t)⁻¹).val) = fun t => L (t.1⁻¹).val := funext fun t => (hL _).symm
    rw [this]; fun_prop
  have hc : Continuous (jt h hm) := Units.continuous_iff.2 ⟨cv, ci⟩
  let Λ : Dˣ → A × Aᵐᵒᵖ := fun u => (L' u.val, MulOpposite.op (L' (u⁻¹).val))
  have cΛ : Continuous Λ := by
    refine Continuous.prodMk (L'.continuous.comp Units.continuous_val) ?_
    exact MulOpposite.continuous_op.comp (L'.continuous.comp Units.continuous_coe_inv)
  have hΛ : Λ ∘ jt h hm = fun t => Units.embedProduct A t.1 := funext fun t => by
    simp only [Function.comp_apply, Λ, Units.embedProduct_apply]
    rw [show (jt h hm t).val = ka _ _ h ⟨t.1.val, (hm _).1 t.2⟩ from rfl, jt_inv_val_eq_ka, back, back]
  have hI : Topology.IsInducing (jt h hm) := Topology.IsInducing.of_comp hc cΛ (by
    rw [hΛ]; exact (Units.isEmbedding_embedProduct.comp Topology.IsEmbedding.subtypeVal).isInducing)
  have hinj : Function.Injective (jt h hm) := fun s t hst => by
    have := congrFun hΛ s; have h2 := congrFun hΛ t; simp only [Function.comp_apply] at this h2; rw [hst, h2] at this
    exact Subtype.ext (Units.embedProduct_injective A this.symm)
  refine ⟨⟨hI, hinj⟩, ?_⟩
  let R' := (aeval (R := K) g'.val).range
  have cR : IsClosed (R' : Set D) := (Subalgebra.toSubmodule R').closed_of_finiteDimensional
  have : Set.range (jt h hm) = {u : Dˣ | u.val ∈ R' ∧ (u⁻¹).val ∈ R'} := by
    ext u; constructor
    · rintro ⟨t, rfl⟩
      exact ⟨aevalRangeMap_mem _ _ h _, by rw [jt_inv_val_eq_ka]; exact aevalRangeMap_mem _ _ h _⟩
    · rintro ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
      have e1 : aeval g.val (p * q) = 1 := by
        rw [← sub_eq_zero, ← map_one (aeval (R := K) g.val), ← map_sub, h, map_sub, map_one, map_mul]; erw [hp, hq]; rw [
          Units.mul_inv, sub_self]
      have e2 : aeval g.val (q * p) = 1 := by
        rw [← sub_eq_zero, ← map_one (aeval (R := K) g.val), ← map_sub, h, map_sub, map_one, map_mul]; erw [hp, hq]; rw [
          Units.inv_mul, sub_self]
      let t : Aˣ := ⟨aeval g.val p, aeval g.val q, by rw [← map_mul, e1], by rw [← map_mul, e2]⟩
      have ht : t ∈ ElementCentralizer g := (hm t).2 ⟨p, rfl⟩
      exact ⟨⟨t, ht⟩, Units.ext (by rw [jt_val_eq_aeval h hm ⟨t, ht⟩ p rfl]; exact hp)⟩
  rw [this]
  exact (cR.preimage Units.continuous_val).inter (cR.preimage Units.continuous_coe_inv)
end unit
end SimpleTraceFormula.JacquetLanglandsGeometricSide
end
end
