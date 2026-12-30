import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.CyclicBaseChange
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.QuotientIntegrals
section
open scoped NumberField Topology Classical
open MeasureTheory Filter Matrix Polynomial NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv toV)
open AutomorphicRepresentationsGL (GA rationalToAdelicGL₄ scA aI)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.GeometricComparison
section gen
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem component_eq_one_of_mem {S : Finset (Pl K)} (g : FiniteAdelicGLAwayFrom₂ n S) {w : Pl K} (hw : w ∈ S) : cp w g.1 = 1 := by
  have := g.2; simp only [FiniteAdelicGLAwayFrom₂, Subgroup.mem_iInf, MonoidHom.mem_ker] at this; exact this w hw
theorem component_rational_eq_map (v : Pl K) (γ : GL (Fin n) K) : cp v (rationalToAdelicGL₄ K _ γ).2 = GeneralLinearGroup.map (algebraMap K (Fv K v)) γ :=
  Units.ext (Matrix.ext fun _ _ => rfl)
theorem cp_generalLinearGroup_map (v : Pl K) (f : AutomorphicRepresentationsGL.FiniteAdeles₄ K →+* AutomorphicRepresentationsGL.FiniteAdeles₄ K) (g : GF K n) :
    cp v (GeneralLinearGroup.map f g) = GeneralLinearGroup.map ((AutomorphicRepresentationsGL.ev v).comp f) g := Units.ext (Matrix.ext fun _ _ => rfl)
end gen
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  {σ : L ≃ₐ[F] L} {m n : ℕ} {T N : Finset (Pl F)}
variable (σ n) in
def th : GA L (Fin n) →* GA L (Fin n) := (AutomorphicRepresentationsGL.cjE σ.toRingEquiv).toMulEquiv.toMonoidHom
theorem th_apply (x : GA L (Fin n)) : th σ n x = AutomorphicRepresentationsGL.cjE σ.toRingEquiv x := rfl
theorem th_cont : Continuous (th σ n) := (AutomorphicRepresentationsGL.cjE σ.toRingEquiv).continuous
theorem th_iter {d : ℕ} (hσ : orderOf σ = d) (x : GA L (Fin n)) : (th σ n)^[d] x = x := galoisConj_iterate_orderOf σ hσ x
theorem th_rat (γ : GL (Fin n) L) : th σ n (rationalToAdelicGL₄ L _ γ) = rationalToAdelicGL₄ L _ (GeneralLinearGroup.map σ.toRingHom γ) :=
  galoisConj_rationalPoint _ γ
theorem th_a (t : ℝ) : th σ n (scA (aI t)) = scA (aI t) := galoisConj_scalarIdele _ t
variable (b : BaseChangeDecomposition σ m n T N)
theorem θS_val (g : FiniteAdelicGLAwayFrom₂ n b.SL) : (b.θS g).1 = GeneralLinearGroup.map (AutomorphicRepresentationsGL.afH σ.toRingEquiv) g.1 :=
  (congrArg Prod.snd (b.θ_S g)).trans (congrArg Prod.snd (AutomorphicRepresentationsGL.adelicTransport_finite σ.toRingEquiv g.1))
theorem galoisTwist_embedding_away (hx : ∀ x : Pl L, ∃ (u : Pl F) (ι : Fv F u →+* Fv L x), IsExt ι)
    (hext : ∀ g g' : GF L n, (∀ v, cp v g = cp v g') → g = g') (g : FiniteAdelicGLAwayFrom₂ n (T ∪ N)) : b.θS (b.jS g) = b.jS g := by
  refine Subtype.ext (hext _ _ fun y => ?_)
  obtain ⟨u, ι, hι⟩ := hx (AutomorphicRepresentationsGL.plE σ.toRingEquiv y)
  have e1 : IsExt ((AutomorphicRepresentationsGL.completionTransportEquiv σ.toRingEquiv y).toRingHom.comp ι) := ⟨(AutomorphicRepresentationsGL.continuous_completionTransportEquiv y).comp hι.1, fun a => by
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, hι.2]
    exact (AutomorphicRepresentationsGL.completionTransportEquiv_toV y _).trans (congrArg _ (σ.commutes a))⟩
  rw [θS_val, cp_generalLinearGroup_map, b.j_S g u y _ e1, show (AutomorphicRepresentationsGL.ev y).comp (AutomorphicRepresentationsGL.afH σ.toRingEquiv) =
    (AutomorphicRepresentationsGL.completionTransportEquiv σ.toRingEquiv y).toRingHom.comp (AutomorphicRepresentationsGL.ev (AutomorphicRepresentationsGL.plE σ.toRingEquiv y)) from rfl, ← generalLinearGroup_map_map]
  change GeneralLinearGroup.map _ (cp _ (b.jS g).1) = _
  rw [b.j_S g u _ ι hι, generalLinearGroup_map_map]
def pL : (G0 n T × ∀ u : N, GLv (Fin n) u.1) × FiniteAdelicGLAwayFrom₂ n (T ∪ N) →* ((Fin (m + 1) → G0 n T) × ∀ u : N, GLv (Fin n) (b.w u)) × FiniteAdelicGLAwayFrom₂ n b.SL :=
  ((MonoidHom.pi fun _ => (MonoidHom.fst _ _).comp (MonoidHom.fst _ _)).prod
    (MonoidHom.pi fun u => ((b.le u).j n).comp ((Pi.evalMonoidHom _ u).comp ((MonoidHom.snd _ _).comp (MonoidHom.fst _ _))))).prod
    (b.jS.comp (MonoidHom.snd _ _))
theorem componentEmbedding_apply₂ (y) : pL b y = ((fun _ => y.1.1, fun u => (b.le u).j n (y.1.2 u)), b.jS y.2) := rfl
def iota : GA F (Fin n) →* GA L (Fin n) := b.eL.symm.toMulEquiv.toMonoidHom.comp ((pL b).comp b.eF.toMulEquiv.toMonoidHom)
theorem decomposition_adelicEmbedding (g : GA F (Fin n)) : b.eL (iota b g) = pL b (b.eF g) := b.eL.apply_symm_apply _
theorem iota_rat (γ : GL (Fin n) F) : iota b (rationalToAdelicGL₄ F _ γ) = rationalToAdelicGL₄ L _ (GeneralLinearGroup.map (algebraMap F L) γ) :=
  b.eL.injective (by rw [decomposition_adelicEmbedding, b.rat]; rfl)
theorem decomposition_centralScalar_local_eq_one (t : ℝ) : (b.eF (scA (aI t))).1.2 = 1 :=
  funext fun u => by rw [b.F_N, scalarIdele_archimedean_snd]; exact map_one _
theorem decomposition_centralScalar_away_eq_one (hext : ∀ g g' : GF F n, (∀ v, cp v g = cp v g') → g = g') (t : ℝ) : (b.eF (scA (aI t))).2 = 1 := by
  refine Subtype.ext (hext _ _ fun w => ?_)
  by_cases hw : w ∈ T ∪ N
  · rw [component_eq_one_of_mem _ hw]; exact (component_eq_one_of_mem 1 hw).symm
  · rw [b.F_S _ w hw, scalarIdele_archimedean_snd]; rfl
theorem iota_a (hext : ∀ g g' : GF F n, (∀ v, cp v g = cp v g') → g = g') (t : ℝ) :
    iota b (scA (aI t)) = scA (aI t) :=
  b.eL.injective (by rw [decomposition_adelicEmbedding, b.cen, componentEmbedding_apply₂, decomposition_centralScalar_local_eq_one, decomposition_centralScalar_away_eq_one b hext]; simp; rfl)
theorem le_fix (u : N) (y : GLv (Fin n) u.1) : (b.le u).θ n ((b.le u).j n y) = (b.le u).j n y :=
  Units.ext (Matrix.ext fun i j => ((b.le u).fix _).2 ⟨_, rfl⟩)
theorem th_iota (hx : ∀ x : Pl L, ∃ (u : Pl F) (ι : Fv F u →+* Fv L x), IsExt ι)
    (hext : ∀ g g' : GF L n, (∀ v, cp v g = cp v g') → g = g') (g : GA F (Fin n)) : th σ n (iota b g) = iota b g :=
  b.eL.injective (by rw [th_apply, b.cj, decomposition_adelicEmbedding, componentEmbedding_apply₂, galoisTwist_embedding_away b hx hext]; simp only [le_fix])
theorem iota_emb [T2Space (G0 n T)] (hj : ∀ u, Topology.IsClosedEmbedding ((b.le u).j n))
    (hjS : Topology.IsClosedEmbedding b.jS) : Topology.IsClosedEmbedding (iota b) := by
  have hd : Topology.IsClosedEmbedding (fun y : G0 n T => fun _ : Fin (m + 1) => y) :=
    Function.LeftInverse.isClosedEmbedding (f := fun x => x 0) (fun _ => rfl) (continuous_apply 0) (by fun_prop)
  have hp : Topology.IsClosedEmbedding (pL b) :=
    (hd.prodMap (Topology.IsClosedEmbedding.piMap fun u => hj u)).prodMap hjS
  exact b.eL.symm.toHomeomorph.isClosedEmbedding.comp (hp.comp b.eF.toHomeomorph.isClosedEmbedding)
end SimpleTraceFormula.GeometricComparison
end
end
section
open scoped Topology ENNReal
open MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.GeometricComparison
section one
variable {T H : Type} [Group T] [TopologicalSpace T] [MeasurableSpace T] [Group H] [TopologicalSpace H]
  [MeasurableSpace H]
theorem inv_tw (i : T →* H) (θ : H →* H) (δ : H) (φ : H → ℂ) (h : ∀ t, (θ (i t))⁻¹ * δ * i t = δ) :
    Inv i (fun x => φ ((θ x)⁻¹ * δ * x)) := fun t x => by
  simp only [map_mul, mul_inv_rev]
  rw [show (θ x)⁻¹ * (θ (i t))⁻¹ * δ * (i t * x) = (θ x)⁻¹ * ((θ (i t))⁻¹ * δ * i t) * x by group, h]
theorem cptMod_mono {i : T →* H} {S S' : Set H} (h : S ⊆ S') (h' : CptMod i S') : CptMod i S := by
  obtain ⟨Q, hQ, hS⟩ := h'; exact ⟨Q, hQ, fun x hx => hS x (h hx)⟩
variable [LG T] [LG H]
theorem int_tw (hQM : QuotientIntegralExistence) (ν : Measure T) [IsTwoSidedHaarMeasure ν] (μ : Measure H) [IsTwoSidedHaarMeasure μ] (i : T →* H)
    (hi : Topology.IsClosedEmbedding i) (θ : H →* H) (hθ : Continuous θ) (δ : H) (φ : H → ℂ) (hφ : Continuous φ)
    (hs : HasCompactSupport φ) (h : ∀ t, (θ (i t))⁻¹ * δ * i t = δ) (hp : IsTwistedConjProperMod i θ δ) :
    Integrable (fun x => φ ((θ x)⁻¹ * δ * x)) (qm i ν μ) := by
  have hc : Continuous (fun x => φ ((θ x)⁻¹ * δ * x)) := hφ.comp (by fun_prop)
  obtain ⟨C, hC⟩ := hφ.bounded_above_of_compact_support hs
  exact (hQM T H ν μ i hi).2.2.1 _ hc.measurable (inv_tw i θ δ φ h) ⟨C, fun x => hC _⟩
    (cptMod_mono (fun x (hx : φ _ ≠ 0) => show (θ x)⁻¹ * δ * x ∈ tsupport φ from subset_tsupport φ hx) (hp _ hs))
end one
section fac
variable {TA HA TB HB TC HC : Type} [Group TA] [TopologicalSpace TA] [MeasurableSpace TA] [LG TA]
  [Group HA] [TopologicalSpace HA] [MeasurableSpace HA] [LG HA]
  [Group TB] [TopologicalSpace TB] [MeasurableSpace TB] [LG TB]
  [Group HB] [TopologicalSpace HB] [MeasurableSpace HB] [LG HB]
  [Group TC] [TopologicalSpace TC] [MeasurableSpace TC] [LG TC]
  [Group HC] [TopologicalSpace HC] [MeasurableSpace HC] [LG HC]
theorem inv_prod {iA : TA →* HA} {iB : TB →* HB} {FA : HA → ℂ} {FB : HB → ℂ} (hA : Inv iA FA) (hB : Inv iB FB) :
    Inv (iA.prodMap iB) (fun x => FA x.1 * FB x.2) := fun t x => by
  show FA (iA t.1 * x.1) * FB (iB t.2 * x.2) = _; rw [hA, hB]
theorem quotient_integral_triple_prod_factor (hQT : QuotientIntegralTransport) (νA : Measure TA) [IsTwoSidedHaarMeasure νA] (μA : Measure HA) [IsTwoSidedHaarMeasure μA] (iA : TA →* HA)
    (hA : Topology.IsClosedEmbedding iA) (νB : Measure TB) [IsTwoSidedHaarMeasure νB] (μB : Measure HB) [IsTwoSidedHaarMeasure μB] (iB : TB →* HB)
    (hB : Topology.IsClosedEmbedding iB) (νC : Measure TC) [IsTwoSidedHaarMeasure νC] (μC : Measure HC) [IsTwoSidedHaarMeasure μC] (iC : TC →* HC)
    (hC : Topology.IsClosedEmbedding iC) (FA : HA → ℂ) (FB : HB → ℂ) (FC : HC → ℂ)
    (mA : Measurable FA) (vA : Inv iA FA) (jA : Integrable FA (qm iA νA μA))
    (mB : Measurable FB) (vB : Inv iB FB) (jB : Integrable FB (qm iB νB μB))
    (mC : Measurable FC) (vC : Inv iC FC) (jC : Integrable FC (qm iC νC μC)) :
    Integrable (fun y : (HA × HB) × HC => FA y.1.1 * FB y.1.2 * FC y.2)
      (qm ((iA.prodMap iB).prodMap iC) ((νA.prod νB).prod νC) ((μA.prod μB).prod μC)) ∧
    ∫ y, FA y.1.1 * FB y.1.2 * FC y.2 ∂qm ((iA.prodMap iB).prodMap iC) ((νA.prod νB).prod νC) ((μA.prod μB).prod μC) =
      (∫ x, FA x ∂qm iA νA μA) * (∫ x, FB x ∂qm iB νB μB) * ∫ x, FC x ∂qm iC νC μC := by
  have h1 := (hQT TA HA νA μA iA hA TB HB νB μB iB hB).2.2 FA FB mA vA mB vB jA jB
  have h2 := (hQT (TA × TB) (HA × HB) (νA.prod νB) (μA.prod μB) (iA.prodMap iB) (hA.prodMap hB) TC HC νC μC iC hC).2.2
    (fun x => FA x.1 * FB x.2) FC ((mA.comp measurable_fst).mul (mB.comp measurable_snd)) (inv_prod vA vB) mC vC h1.1 jC
  exact ⟨h2.1, h2.2.trans (by rw [h1.2])⟩
end fac
end SimpleTraceFormula.GeometricComparison
end
end
