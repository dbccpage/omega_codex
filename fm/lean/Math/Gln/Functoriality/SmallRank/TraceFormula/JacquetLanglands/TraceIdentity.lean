import Gln.Functoriality.SmallRank.TraceFormula.JacquetLanglands.ApproximateIdentities
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.PadicGroups.DivisionAlgebraUnits.Topology
open scoped NumberField TensorProduct Topology InnerProductSpace ComplexConjugate Classical
open MeasureTheory Filter
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA finitePlaceEmbeddingGL Cusp)
open DefiniteUnitaryGroup (LocalAlgebraAt Spl)
open scoped DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula
open LocalHarmonicAnalysis SymplecticTransfer SimpleTraceFormulaKernel TensorTestFunction SimpleTraceFormula.Sep JacquetLanglandsIdentity
theorem JacquetLanglandsIdentity.adm_B {H G G' : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H] [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [LG G] [Group G'] [TopologicalSpace G'] [MeasurableSpace G'] [LG G']
    {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [IsTwoSidedHaarMeasure μ] {D : Set H} (hD : IsFundamentalDomain Γ D μ)
    {K : Type} [Field K] [NumberField K] {n : ℕ} [LG (ArchimedeanGL₄ K n)] (e : H ≃ₜ* (ArchimedeanGL₄ K n × G) × G') (sf : Soft K n) (lg : HasCompactOpenSubgroupBasis G)
    (lg' : HasCompactOpenSubgroupBasis G') (m₀ : Measure (ArchimedeanGL₄ K n)) [IsTwoSidedHaarMeasure m₀] (m : Measure G) [IsTwoSidedHaarMeasure m] (m' : Measure G') [IsTwoSidedHaarMeasure m']
    (disc : ∀ Q : Set H, IsCompact Q → (Q ∩ Γ).Finite) {D₀ Q : Set H} (h₀ : IsFundamentalDomain Γ D₀ μ) (hQ : IsCompact Q)
    (s₀ : D₀ ⊆ Q) {A : ArchimedeanGL₄ K n → ℂ} (hA : T4 m₀ A) {F : G → ℂ} (hF : IsLocallyConstantCompactSupport₂ F) {P : G' → ℂ} (hP : IsLocallyConstantCompactSupport₂ P) (g : ArchimedeanGL₄ K n × G) :
    μ D < ⊤ ∧ Adm ∅ hD (tp e (fun y => (fun y : ArchimedeanGL₄ K n × G => A y.1 * F y.2) (g⁻¹ * y)) P) := by
  let e' : H ≃ₜ* ArchimedeanGL₄ K n × (G × G') :=
    { toFun := fun x => ((e x).1.1, (e x).1.2, (e x).2), invFun := fun y => e.symm ((y.1, y.2.1), y.2.2)
      left_inv := fun x => by simp, right_inv := fun y => by simp, map_mul' := fun x y => by simp
      continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }
  obtain ⟨a₁, b₁, b₂, a₂, h1, h2, c1, s1, c2, s2, q⟩ := hA.left sf g.1
  have l : IsLocallyConstantCompactSupport₂ fun y : G × G' => F (g.2⁻¹ * y.1) * P y.2 := isLocallyConstantCompactSupport_tensor (ContinuousMulEquiv.refl (G × G')) (SmoothConvolutionOperator.IsLocallyConstantCompactSupport.left hF g.2) hP
  have := adm_cpt hD e' (lGrp_prod_of_lGrp lg lg') m₀ (m.prod m') disc h₀ hQ s₀
    ⟨(sf.smoothInverse _ h1).1, h1.1⟩ ⟨c1, s1⟩ ⟨c2, s2⟩ ⟨(sf.smoothInverse _ h2).1, h2.1⟩ l
  rw [← q] at this
  exact ⟨this.1, (congrArg (Adm ∅ hD) (funext fun x => (mul_assoc _ _ _).symm)).mp this.2⟩
section
variable {H H' G G₁ G₂ : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H] [Group G] [TopologicalSpace G]
  [MeasurableSpace G] [LG G] [Group G₁] [TopologicalSpace G₁] [MeasurableSpace G₁] [LG G₁] [Group H'] [TopologicalSpace H']
  [MeasurableSpace H'] [LG H'] [Group G₂] [TopologicalSpace G₂] [MeasurableSpace G₂] [LG G₂]
def JacquetLanglandsIdentity.TT (e : H ≃ₜ* G × G₁) (π : UnitaryContinuousRep H) (m : Measure G) (m₁ : Measure G₁) (h : G → ℂ) (f : G₁ → ℂ) (g : G) : π.E →L[ℂ] π.E :=
  (π.comp (j1 e) (j1_cont e)).L g * Op (π.comp (j1 e) (j1_cont e)) m h * Op (π.comp (j2 e) (j2_cont e)) m₁ f
def JacquetLanglandsIdentity.operatorOnMultiplicitySpace (e : H ≃ₜ* G × G₁) (X : URep G) (π : UnitaryContinuousRep H) {m₁ : Measure G₁} [IsTwoSidedHaarMeasure m₁] {f : G₁ → ℂ} (i : Integrable f m₁) :
    Module.End ℂ (BoundedIntertwiners X (π.comp (j1 e) (j1_cont e)) (MonoidHom.id G)) := onM X _ _ (comm12 e π i)
theorem JacquetLanglandsIdentity.cmp' (e : H ≃ₜ* G × G₁) (e' : H' ≃ₜ* G × G₂) (X : URep G) (π : UnitaryContinuousRep H) (π' : UnitaryContinuousRep H') {m : Measure G} [IsTwoSidedHaarMeasure m]
    {m₁ : Measure G₁} [IsTwoSidedHaarMeasure m₁] {m₂ : Measure G₂} [IsTwoSidedHaarMeasure m₂] {h f f'} (ih : Integrable h m) (i : Integrable f m₁)
    (i' : Integrable f' m₂) (h0 : Op (ur X) m h ≠ 0)
    (tr : ∀ g, ∃ t, HasTr (TT e π m m₁ h f g) t ∧ HasTr (TT e' π' m m₂ h f' g) t)
    (fd : FiniteDimensional ℂ (LinearMap.range (operatorOnMultiplicitySpace e X π i))) (fd' : FiniteDimensional ℂ (BoundedIntertwiners X π' (j1 e'))) :
    finiteRankTrace₃ (operatorOnMultiplicitySpace e X π i) = ∫ b, f' b * LinearMap.trace ℂ _ (MultiplicitySpaceRep e' X π' b) ∂m₂ := by
  have : FiniteDimensional ℂ (BoundedIntertwiners X (π'.comp (j1 e') (j1_cont e')) (MonoidHom.id G)) := fd'
  rw [← trM e' X π' i']
  exact @cmp G _ _ _ _ m _ X (π.comp (j1 e) (j1_cont e)) (π'.comp (j1 e') (j1_cont e')) _ _ (comm12 e π i)
    (comm12 e' π' i') h ih h0 tr fd inferInstance
theorem JacquetLanglandsIdentity.ftr_oM_eq_zero_of_hom_trivial (e : H ≃ₜ* G × G₁) (X : URep G) (π : UnitaryContinuousRep H) {m₁ : Measure G₁} [IsTwoSidedHaarMeasure m₁] {f : G₁ → ℂ} (i : Integrable f m₁)
    (z : ∀ T ∈ BoundedIntertwiners X π (j1 e), ∀ u, T u ∈ (⊥ : Submodule ℂ π.E)) :
    FiniteDimensional ℂ (LinearMap.range (operatorOnMultiplicitySpace e X π i)) ∧ finiteRankTrace₃ (operatorOnMultiplicitySpace e X π i) = 0 := by
  have z' : operatorOnMultiplicitySpace e X π i = 0 := LinearMap.ext fun T => Subtype.ext (ContinuousLinearMap.ext fun u => z _ (operatorOnMultiplicitySpace e X π i T).2 u)
  rw [z', LinearMap.range_zero]
  exact ⟨inferInstance, SmoothConvolutionOperator.finiteRankTrace_zero⟩
end
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
theorem jacquetLanglands_component_identity (smo : AutomorphicRepresentationsGL.StrongMultiplicityOne₃) (soft : AdelicGroupProperties) (smt : SmoothedCuspFormsBounded₂) (brg : CuspidalModelComparison) (sfb : DivisionIdeleGroupProperties) (finb : FiniteMultiplicityAwayFromS) (geo : JacquetLanglandsGeometricSidesEqual) (ten : TensorTraceProduct) :
    JacquetLanglandsComponentIdentity := by
  intro n E _ _ _ B _ _ _ A S hn cen dim dv sp _ _ μ' _ D' hD' fr e he _ _ μ _ D hD m m' hm hm' X hX f f' hf ell cu r j
  have sf := soft E n
  have n0 : 0 < n := by omega
  have c0 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have := sf.lgI
  have := sf.lgS S
  have := sf.hasCompactOpenSubgroupBasis_local
  obtain ⟨-, -, lgw, mt, cd, -, uw, -, disc', -, ⟨D₀, -, ⟨Q, hQ, sQ⟩, fd₀⟩, -⟩ := sfb n E B A S hn cen dim dv sp
  have : ∀ w, IsTwoSidedHaarMeasure (m w) := fun w => sf.localHaarTwoSided _ _ (hm w)
  have : ∀ w, IsTwoSidedHaarMeasure (m' w) := fun w => uw _ w.2 _ (hm' w)
  obtain ⟨m₀, _⟩ : ∃ m₀ : Measure (ArchimedeanGL₄ E n), IsTwoSidedHaarMeasure m₀ := ⟨Measure.haar, sf.uhI _ inferInstance⟩
  obtain ⟨m₁, _⟩ : ∃ m₁ : Measure (FiniteAdelicGLAwayFrom₂ n S), IsTwoSidedHaarMeasure m₁ := ⟨Measure.haar, sf.uhS _ _ inferInstance⟩
  obtain ⟨A₀, F, hA, hF, ne, cu⟩ : ∃ A₀ F, T4 m₀ A₀ ∧ IsLocallyConstantCompactSupport₂ F ∧ Op (ur X) (m₀.prod m₁) (fun g => A₀ g.1 * F g.2) ≠ 0 ∧
      ((∃ w, CuspLoc (f w)) ∨ ∃ u ∉ S, ∃ (ψ : FiniteAdelicGLAwayFrom₂ n S → ℂ) (f : GLv (Fin n) u → ℂ), CuspLoc f ∧
        (∀ g, F g = ψ g * f (cp u g.1)) ∧ ∀ g b, ψ (g * (e (finitePlaceEmbeddingGL u b)).1.2) = ψ g) := by
    rcases cu with h | ⟨u, hu, ρ, φ, sc, φ0, it⟩
    · have := X.nontriv
      obtain ⟨x, x0⟩ := exists_ne (0 : X.E)
      obtain ⟨A₀, F, a, b, c⟩ := exists_integratedOperator_apply_ne_zero m₀ (fun A t => T4.cc sf t) (fun U => ex_T4 sf m₀) (sf.tdS S) m₁ (ur X) x0
      exact ⟨A₀, F, a, b, fun z => c (by rw [z]; rfl), .inl h⟩
    · obtain ⟨A₀, F, a, b, c, d⟩ := exists_test_function_cuspidal_factor sf he m₀ n0 m₁ X hu ρ φ sc φ0 it
      exact ⟨A₀, F, a, b, c, .inr ⟨u, hu, d⟩⟩
  have cc := continuous_and_hasCompactSupport_fst_mul_snd (hA.cc sf) hF
  have ih := cc.1.integrable_of_hasCompactSupport (μ := m₀.prod m₁) cc.2
  have lP := lcc_prod_pi fun w => (hf w).1
  have lP' := lcc_prod_pi fun w => (hf w).2.1
  have iP : Integrable _ (Measure.pi m) := SmoothConvolutionOperator.IsLocallyConstantCompactSupport.int lP
  have iP' : Integrable _ (Measure.pi m') := SmoothConvolutionOperator.IsLocallyConstantCompactSupport.int lP'
  have lgB : HasCompactOpenSubgroupBasis (∀ w : S, (LocalAlgebraAt B w.1)ˣ) := lGrp_pi_of_lGrp fun w =>
    have := mt w.1
    (div E w.1 n (LocalAlgebraAt B w.1) n0 (dv _ w.2) (cd _).1 (cd _).2).2.2.2.2.1
  have aB := fun g : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S => adm_B hD' fr.e sf (sf.tdS S) lgB m₀ m₁ (Measure.pi m') disc' (fd₀ μ') hQ sQ hA hF lP' g
  obtain ⟨c, k0, km, k⟩ := side' (𝒩 := AdelicUnipotentRadicals E n) hD e (m₀.prod m₁) (Measure.pi m)
    ((sf.fd n0 _ c0 μ inferInstance).2 D hD) (sf.disc n0 _ c0)
  obtain ⟨c', k0', km', k'⟩ := side' (𝒩 := ∅) hD' fr.e (m₀.prod m₁) (Measure.pi m') (aB 1).1 disc'
  have : NeZero c' := ⟨k0'⟩
  have tr : ∀ g, ∃ t, HasTr (TT e (LC (AdelicUnipotentRadicals E n) hD) (m₀.prod m₁) (Measure.pi m) (fun g => A₀ g.1 * F g.2)
      (fun x => ∏ w, f w (x w)) g) t ∧ HasTr (TT fr.e (LC ∅ hD') (m₀.prod m₁) (Measure.pi m') (fun g => A₀ g.1 * F g.2)
      (fun x => ∏ w, f' w (x w)) g) t := fun g => by
    have t1 := k _ _ ih iP g (adm_G sf smt n0 c0 hD he hA hF (fun w => (hf w).1) cu g)
    have t2 := k' _ _ ih iP' g (aB g).2
    have t3 := geo n E B A S hn cen dim dv sp (c' • μ') D' (hD'.mono Measure.smul_absolutelyContinuous) fr e he (c • μ) D
      (hD.mono Measure.smul_absolutelyContinuous) m₀ m₁ m m' inferInstance inferInstance hm hm' km km'
      (fun y => (fun y : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S => A₀ y.1 * F y.2) (g⁻¹ * y)) f f'
      (cc.1.comp (continuous_const_mul g⁻¹)) (cc.2.comp_homeomorph (Homeomorph.mulLeft g⁻¹)) hf ell
    exact ⟨_, t1, (congrArg (HasTr _) t3).mpr t2⟩
  have key := fun fd => cmp' e fr.e X (LC (AdelicUnipotentRadicals E n) hD) (LC ∅ hD') ih iP iP' ne tr fd
    (finb n E B A S hn cen dim dv sp μ' D' hD' fr X hX)
  have b := brg E n _ μ D hD n0 c0
  have dc := disc_gl sf smt n0 c0 hD
  refine ⟨fun P t a => ?_, fun h => ?_⟩
  · have hZ := (b.2.2.1 _).2 ⟨P, t, rfl⟩
    choose φ hφ using fun w : S => (b.2.2.2.2.2.2.1 P t w.1).2
    obtain ⟨fd, q, -⟩ := ten _ _ S (fun w => GLv (Fin n) w.1) m e (LC (AdelicUnipotentRadicals E n) hD) _ X (fun w => P.loc w.1) φ
      (fun _ => lGrp_GLv) hZ a (iso_le' e X dc hZ.1 fun Z hZ' a' => by
        obtain ⟨P', t', rfl⟩ := (b.2.2.1 _).1 hZ'
        rw [cuspidal_eq_of_common_component sf smt n0 c0 hD he smo brg X t' t a' a])
      (fun w => have g := (b.2.2.2.2.2.2.1 P t w.1).1.1
        ⟨g, adm_gl g, (hφ w).1, (hφ w).2.1, fun g y => by
          rw [(hφ w).2.2]
          exact congrArg (fun g => (LC (AdelicUnipotentRadicals E n) hD).ρ g (φ w y)) (splitting_symm_mulSingle sf he w g).symm⟩)
      f (fun w => (hf w).1) _ (comm12 e _ iP) rfl
    exact (key fd).symm.trans q
  · have z := iso_le' e X dc (Z₀ := ⊥) ⟨by simp, fun g x hx => by simp [show x = 0 from hx]⟩ fun Z hZ' a' => by
      obtain ⟨P', t', rfl⟩ := (b.2.2.1 _).1 hZ'
      exact (h P' t' a').elim
    have z' := ftr_oM_eq_zero_of_hom_trivial e X _ iP z
    exact (key z'.1).symm.trans z'.2
end SimpleTraceFormula
