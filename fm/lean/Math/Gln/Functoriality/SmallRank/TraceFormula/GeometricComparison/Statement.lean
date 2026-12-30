import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.CyclicBaseChange
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.QuotientIntegrals
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.GlobalJacquetLanglands
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.Traces
section
open scoped NumberField Topology Classical
open MeasureTheory Filter Matrix Polynomial NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA rationalToAdelicGL₄ scA aI)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula
def CyclicGlobalAlgebra : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [IsGalois F L] (σ : L ≃ₐ[F] L) (m n : ℕ), (m + 1).Prime → Module.finrank F L = m + 1 → orderOf σ = m + 1 →
  0 < n → (∀ β : GL (Fin n) L, ∃ P : F[X],
      (nrm (GeneralLinearGroup.map σ.toRingHom) (m + 1) β).val.charpoly = P.map (algebraMap F L)) ∧
    ∀ γ : GL (Fin n) F, Irreducible γ.val.charpoly →
    (∀ δ β : GL (Fin n) L, Commute δ (GeneralLinearGroup.map (algebraMap F L) γ) →
      nrm (GeneralLinearGroup.map σ.toRingHom) (m + 1) δ = GeneralLinearGroup.map (algebraMap F L) γ →
      (GeneralLinearGroup.map σ.toRingHom β)⁻¹ * δ * β = δ →
      ∃ b : GL (Fin n) F, Commute b γ ∧ β = GeneralLinearGroup.map (algebraMap F L) b) ∧
    (∀ δ δ' : GL (Fin n) L, Commute δ (GeneralLinearGroup.map (algebraMap F L) γ) →
      Commute δ' (GeneralLinearGroup.map (algebraMap F L) γ) →
      nrm (GeneralLinearGroup.map σ.toRingHom) (m + 1) δ = GeneralLinearGroup.map (algebraMap F L) γ →
      nrm (GeneralLinearGroup.map σ.toRingHom) (m + 1) δ' = GeneralLinearGroup.map (algebraMap F L) γ →
      ∃ k : GL (Fin n) L, δ' = (GeneralLinearGroup.map σ.toRingHom k)⁻¹ * δ * k) ∧
    ∀ g : GL (Fin n) L, g.val.charpoly = (GeneralLinearGroup.map (algebraMap F L) γ).val.charpoly →
      IsConj g (GeneralLinearGroup.map (algebraMap F L) γ)
def HasseNormTheoremForMatrices : Prop := ForallPrimeCyclicExtension fun F L _ _ _ _ _ σ m n => ∀ (T N : Finset (Pl F)) (b : BaseChangeDecomposition σ m n T N),
  (∀ u ∉ T ∪ N, Unram L u) → ∀ γ : GL (Fin n) F, Irreducible γ.val.charpoly →
  (∀ u : N, ∃ δ, Commute δ ((b.le u).j n ((b.eF (rationalToAdelicGL₄ F _ γ)).1.2 u)) ∧
    nrm ((b.le u).θ n) (m + 1) δ = (b.le u).j n ((b.eF (rationalToAdelicGL₄ F _ γ)).1.2 u)) →
  (∃ δ, Commute δ (b.jS (b.eF (rationalToAdelicGL₄ F _ γ)).2) ∧ nrm b.θS (m + 1) δ = b.jS (b.eF (rationalToAdelicGL₄ F _ γ)).2) →
  ∃ δ : GL (Fin n) L, Commute δ (GeneralLinearGroup.map (algebraMap F L) γ) ∧
    nrm (GeneralLinearGroup.map σ.toRingHom) (m + 1) δ = GeneralLinearGroup.map (algebraMap F L) γ
end SimpleTraceFormula
end
end
section
open scoped Topology ENNReal Classical
open MeasureTheory Topology
noncomputable section
namespace SimpleTraceFormula
def UnitOrbitalMatching : Prop := ∀ (G G' : Type) [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] [Group G'] [TopologicalSpace G']
  [MeasurableSpace G'] [LG G'] (μ : Measure G) [IsTwoSidedHaarMeasure μ] (μ' : Measure G') [IsTwoSidedHaarMeasure μ'] (j : G →* G') (θ : G' →* G') (K : Subgroup G)
  (K' : Subgroup G') (f : G → ℂ) (f' : G' → ℂ) (γ : G) (d : G') (ν : Measure (ElementCentralizer γ)), IsClosedEmbedding j → Continuous θ →
  IsCompact (K : Set G) → IsOpen (K : Set G) → IsCompact (K' : Set G') → IsOpen (K' : Set G') → (∀ g, j g ∈ K' ↔ g ∈ K) →
  (∀ g, θ (j g) = j g) → (∀ g, f g = if g ∈ K then 1 else 0) → (∀ x, f' x = if x ∈ K' then 1 else 0) →
  IsClosed (ElementCentralizer γ : Set G) → (∀ a ∈ ElementCentralizer γ, ∀ b ∈ ElementCentralizer γ, a * b = b * a) → ν.IsHaarMeasure → IsTwistedConjProperMod (ElementCentralizer γ).subtype id γ →
  (∀ t ∈ ElementCentralizer γ, Commute d (j t)) → (∀ x, (θ x)⁻¹ * d * x ∈ K' ↔ ∃ y, y⁻¹ * γ * y ∈ K ∧ ∃ κ ∈ K', x = j y * κ) →
  TwistedOrbitalIntegral₂ (j.comp (ElementCentralizer γ).subtype) ν μ' θ d f' = ((μ'.real K' / μ.real K : ℝ) : ℂ) * TwistedOrbitalIntegral₂ (ElementCentralizer γ).subtype ν μ id γ f
def TwistedConjugationInvariance : Prop := ∀ (G G' : Type) [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] [Group G'] [TopologicalSpace G']
  [MeasurableSpace G'] [LG G'] (μ' : Measure G') [IsTwoSidedHaarMeasure μ'] (j : G →* G') (θ : G' →* G') (f' : G' → ℂ) (γ : G) (d k : G')
  (ν : Measure (ElementCentralizer γ)), IsClosedEmbedding j → Continuous θ → (∀ g, θ (j g) = j g) → Continuous f' →
  IsClosed (ElementCentralizer γ : Set G) → (∀ a ∈ ElementCentralizer γ, ∀ b ∈ ElementCentralizer γ, a * b = b * a) → ν.IsHaarMeasure →
  (∀ t ∈ ElementCentralizer γ, Commute d (j t)) → (∀ t ∈ ElementCentralizer γ, Commute k (j t)) →
  TwistedOrbitalIntegral₂ (j.comp (ElementCentralizer γ).subtype) ν μ' θ ((θ k)⁻¹ * d * k) f' = TwistedOrbitalIntegral₂ (j.comp (ElementCentralizer γ).subtype) ν μ' θ d f'
end SimpleTraceFormula
end
end
section
open scoped Topology ENNReal Classical
open MeasureTheory Topology
noncomputable section
namespace SimpleTraceFormula
theorem omB : TwistedConjugationInvariance := by
  intro G G' _ _ _ _ _ _ _ _ μ' _ j θ f' γ d k ν hj cθ fx cf cl cm hν hd hk
  have := LG.sub _ cl
  have : IsTwoSidedHaarMeasure ν := IsTwoSidedHaarMeasure.of_comm' ν fun x y => Subtype.ext (cm _ x.2 _ y.2)
  have ce : IsClosedEmbedding (j.comp (ElementCentralizer γ).subtype) := hj.comp cl.isClosedEmbedding_subtypeVal
  have := ((qt _ _ ν μ' _ ce _ _ ν μ' _ ce).1 (.refl _) (MeasurableEquiv.mulLeft k) 1 1 one_ne_zero one_ne_zero
    (by rw [one_smul]; exact Measure.map_id) (by simp [map_mul_left_eq_self]) (fun t x => by
      show k * (j t * x) = j t * (k * x)
      rw [← mul_assoc, (hk _ t.2).eq, mul_assoc]) (fun x => f' ((θ x)⁻¹ * d * x)) (by fun_prop) fun t x => by
      show f' ((θ (j t * x))⁻¹ * d * (j t * x)) = _
      rw [map_mul, fx, mul_inv_rev, mul_assoc, mul_assoc, ← mul_assoc d, (hd _ t.2).eq]; simp [mul_assoc]).2
  simpa [TwistedOrbitalIntegral₂, mul_assoc] using this
theorem omA : UnitOrbitalMatching := by
  intro G G' _ _ _ _ _ _ _ _ μ _ μ' _ j θ K K' f f' γ d ν hj cθ kK oK kK' oK' jK fx hf hf' cl cm hν pr hd key
  have := LG.sub _ cl
  have : IsTwoSidedHaarMeasure ν := IsTwoSidedHaarMeasure.of_comm' ν fun x y => Subtype.ext (cm _ x.2 _ y.2)
  have ce : IsClosedEmbedding (j.comp (ElementCentralizer γ).subtype) := hj.comp cl.isClosedEmbedding_subtypeVal
  have ce₀ : IsClosedEmbedding (ElementCentralizer γ).subtype := cl.isClosedEmbedding_subtypeVal
  have p : 0 < μ.real K := ENNReal.toReal_pos (oK.measure_pos μ ⟨1, K.one_mem⟩).ne' kK.measure_lt_top.ne
  have ef : f = (K : Set G).indicator 1 := funext fun g => by simp [hf, Set.indicator_apply]
  have ef' : f' = (K' : Set G').indicator 1 := funext fun g => by simp [hf', Set.indicator_apply]
  have mf : Measurable f := ef ▸ measurable_one.indicator oK.measurableSet
  have mf' : Measurable f' := ef' ▸ measurable_one.indicator oK'.measurableSet
  have iv : Inv (ElementCentralizer γ).subtype fun g => f (g⁻¹ * γ * g) := fun t x => by
    have : γ * t.1 = t.1 * γ := t.2 γ rfl
    show f ((t.1 * x)⁻¹ * γ * (t.1 * x)) = _
    rw [mul_inv_rev, mul_assoc, mul_assoc, ← mul_assoc γ, this]; simp [mul_assoc]
  have mF : Measurable fun g => f (g⁻¹ * γ * g) := mf.comp (by fun_prop)
  have it := (qm' _ _ ν μ _ ce₀).2.2.1 _ mF iv ⟨1, fun x => by rw [hf]; split_ifs <;> simp⟩ (by
    obtain ⟨Q, hQ, h⟩ := pr K kK
    exact ⟨Q, hQ, fun x hx => h x (by by_contra n; exact hx ((hf _).trans (if_neg n)))⟩)
  have := ((qt _ _ ν μ _ ce₀ _ _ ν μ' _ ce).2.1 (.refl _) j ((K' : Set G').indicator 1) Measure.map_id hj.continuous
    (fun _ => rfl) (measurable_one.indicator oK'.measurableSet) (fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x)
    ((integrable_indicator_iff oK'.measurableSet).2 (integrableOn_const kK'.measure_lt_top.ne)) _
    (fun x => (μ.real K : ℂ) * f' ((θ x)⁻¹ * d * x)) mF iv it (measurable_const.mul (mf'.comp (by fun_prop))) fun x => by
      by_cases h : (θ x)⁻¹ * d * x ∈ K'
      · obtain ⟨y, hy, κ, hκ, rfl⟩ := (key x).1 h
        rw [hf', if_pos h, mul_one, ← integral_mul_left_eq_self _ y, ← mul_one (μ.real K : ℂ), ← Complex.real_smul,
          ← integral_indicator_const _ oK.measurableSet]
        refine integral_congr_ae (.of_forall fun g => ?_)
        have e : (j (y * g))⁻¹ * (j y * κ) ∈ K' ↔ g ∈ K := by
          rw [map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel_left, K'.mul_mem_cancel_right hκ, inv_mem_iff, jK]
        by_cases hg : g ∈ K
        · have : (y * g)⁻¹ * γ * (y * g) ∈ K := by
            simpa [mul_assoc] using K.mul_mem (K.mul_mem (K.inv_mem hg) hy) hg
          simp only [hf, if_pos this, Set.indicator_of_mem (e.2 hg), Set.indicator_of_mem hg]; simp
        · simp only [Set.indicator_of_notMem (fun h => hg (e.1 h)), Set.indicator_of_notMem hg]; simp
      · rw [hf', if_neg h, mul_zero]
        refine (integral_eq_zero_of_ae (.of_forall fun g => ?_)).symm
        by_cases a : g⁻¹ * γ * g ∈ K
        · have : (j g)⁻¹ * x ∉ (K' : Set G') := fun b => h ((key x).2 ⟨g, a, _, b, by simp⟩)
          simp [Set.indicator_of_notMem this]
        · simp [hf, a]).2
  rw [integral_const_mul, integral_indicator_one oK'.measurableSet] at this
  have q : (μ.real K : ℂ) ≠ 0 := by exact_mod_cast p.ne'
  rw [TwistedOrbitalIntegral₂, TwistedOrbitalIntegral₂, Complex.ofReal_div, div_mul_eq_mul_div, eq_div_iff q, mul_comm]
  exact this
end SimpleTraceFormula
end
end
section
open scoped Topology
open MeasureTheory
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula
def DescAsm : Prop := ForAllLocalCyclicExtensions fun _ _ _ _ _ _ u w d e n μ μ' => ∀ (J J0 K : Subgroup (GLv (Fin n) u))
  (K' J' : Subgroup (GLv (Fin n) w)),
  IsOpen (J : Set (GLv (Fin n) u)) → IsCompact (J : Set (GLv (Fin n) u)) → IsCompact (J0 : Set (GLv (Fin n) u)) →
  IsOpen (K : Set (GLv (Fin n) u)) → IsCompact (K : Set (GLv (Fin n) u)) →
  IsOpen (K' : Set (GLv (Fin n) w)) → IsCompact (K' : Set (GLv (Fin n) w)) →
  (∀ g, e.j n g ∈ K' ↔ g ∈ K) → (∀ g, e.j n g ∈ J' ↔ g ∈ J) →
  (∀ k ∈ K', ∀ x ∈ J', k * x * k⁻¹ ∈ J') → (∀ k ∈ K, ∀ x ∈ J, k * x * k⁻¹ ∈ J) →
  (∀ γ ∈ J, ∃ v ∈ J0, v ^ d = γ) → (∀ v ∈ J0, v ^ d ∈ J) →
  (∀ v v' : GLv (Fin n) u, Commute v v' → (∃ h, h⁻¹ * v * h ∈ J0) → (∃ h, h⁻¹ * v' * h ∈ J0) →
    v ^ d = v' ^ d → v = v') →
  IsOpen {y | ∃ k ∈ K', ∃ v ∈ J0, y = (e.θ n k)⁻¹ * e.j n v * k} →
  ∃ φ : GLv (Fin n) w → ℂ, IsLocallyConstantCompactSupport₂ φ ∧ OrbitalIntegralsMatch (e.j n) (e.θ n) d μ μ' Sep 1 φ (doubleCosetIndicator₄ J 1)
end SimpleTraceFormula
end
end
section
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
open MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SimpleTraceFormula
namespace Ker
open LocalHarmonicAnalysis SymplecticTransfer EisensteinContinuation.N UnitaryTraceComparison.Tr SimpleTraceFormulaKernel
theorem inner_rho {G E : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E] (ρ : G →* (E ≃ₗᵢ[ℂ] E))
    (h : G) (a w : E) : ⟪ρ h a, w⟫_ℂ = ⟪a, ρ h⁻¹ w⟫_ℂ := by
  have e : ρ h (ρ h⁻¹ w) = w := by
    have := DFunLike.congr_fun (map_mul ρ h h⁻¹) w
    rw [mul_inv_cancel, map_one] at this
    exact this.symm
  conv_lhs => rw [← e]
  exact (ρ h).inner_map_map _ _
section ker
variable {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H] {Γ : Subgroup H}
  [Countable Γ] {μ : Measure H} [IsTwoSidedHaarMeasure μ] {D : Set H}
theorem automorphicKernel_adjoint (φ : H → ℂ) (x y : H) : AutomorphicKernel Γ (adj φ) x y = conj (AutomorphicKernel Γ φ y x) := by
  have := (Equiv.inv Γ).tsum_eq fun δ : Γ => conj (φ (y⁻¹ * δ * x))
  rw [AutomorphicKernel, AutomorphicKernel, Complex.conj_tsum, ← this]
  refine tsum_congr fun δ => ?_
  simp [adj, mul_assoc]
theorem integrable_Kr_mul_restrict (hD : IsFundamentalDomain Γ D μ) {φ B : H → ℂ} (m : Measurable φ) (mB : Measurable B)
    (i : ∀ γ ∈ Γ, ∀ x, B (γ * x) = B x) {x} (h : Integrable (fun g => φ g * B (x * g)) μ) :
    Integrable (fun z => AutomorphicKernel Γ φ x z * B z) (μ.restrict D) := by
  have hF := h.comp_mul_left x⁻¹
  simp only [mul_inv_cancel_left] at hF
  have mF : Measurable fun z => φ (x⁻¹ * z) * B z := (m.comp (measurable_const_mul _)).mul mB
  have e : ∀ z, AutomorphicKernel Γ φ x z * B z = ∑' γ : Γ, φ (x⁻¹ * (γ * z)) * B (γ * z) := fun z => by
    simp only [AutomorphicKernel, ← tsum_mul_right, i _ (Subtype.prop _), mul_assoc]
  simp only [e]
  have mγ : ∀ γ : Γ, AEMeasurable (fun z => φ (x⁻¹ * (γ * z)) * B (γ * z)) (μ.restrict D) := fun γ =>
    (mF.comp (measurable_const_mul γ.1)).aemeasurable
  refine ⟨(AEMeasurable.tsum mγ).aestronglyMeasurable, ?_⟩
  refine lt_of_le_of_lt (lintegral_mono fun z => enorm_tsum_le_tsum_enorm) ?_
  rw [lintegral_tsum fun γ => (mγ γ).enorm]
  exact (hD.lintegral_eq_tsum'' fun z => ‖φ (x⁻¹ * z) * B z‖ₑ).symm.trans_lt hF.2
theorem ae_int (hD : IsFundamentalDomain Γ D μ) (hf : μ D < ⊤) {φ : H → ℂ} (hφ : Integrable φ μ)
    {𝒩 : Set (Subgroup H)} (f : C2S Γ μ D 𝒩) :
    ∀ᵐ x ∂μ.restrict D, Integrable (fun g => φ g * f.1 (x * g)) μ := by
  have : IsFiniteMeasure (μ.restrict D) := ⟨by simpa using hf⟩
  have mr := WhittakerL2Bounds.measurable_uncurry_mul_right (j := id) measurable_id f.2.1
  have hB := fun x (_ : φ x ≠ 0) => (WhittakerL2Bounds.eLpNorm_mul_right_restrict hD f.2.2.1 x).le
  have p := WhittakerL2Bounds.pair_int hφ mr f.2.2.2.1.eLpNorm_ne_top hB (memLp_const (1 : ℂ))
  simp only [mul_one] at p
  exact p.prod_left_ae
end ker
end Ker
namespace PoissonOperatorIdentity
open LocalHarmonicAnalysis SymplecticTransfer EisensteinContinuation.N UnitaryTraceComparison.Tr SimpleTraceFormulaKernel Ker
theorem zer : IntertwinerOrthogonalFixedVectors := by
  intro G H _ _ _ _ X π j N hN ⟨g, hg, hne⟩ T hT f hf u
  let W : Submodule ℂ X.E :=
    { carrier := {a | ∀ h ∈ N, X.ρ h a = a}
      zero_mem' := fun h _ => map_zero _
      add_mem' := fun {a b} ha hb h hh => by rw [map_add, ha h hh, hb h hh]
      smul_mem' := fun c a ha h hh => by rw [map_smul, ha h hh] }
  have cW : IsClosed (W : Set X.E) := by
    have : (W : Set X.E) = ⋂ h ∈ N, {a | X.ρ h a = a} := by
      ext a; simp [W]
    rw [this]
    exact isClosed_biInter fun h _ => isClosed_eq (X.ρ h).continuous continuous_id
  have iW : ∀ g, ∀ x ∈ W, X.ρ g x ∈ W := fun g x hx h hh => by
    have h1 := hx (g⁻¹ * h * g) (by simpa using hN.conj_mem h hh g⁻¹)
    have e : ∀ (a b : G) y, X.ρ (a * b) y = X.ρ a (X.ρ b y) := fun a b y => by rw [map_mul]; rfl
    have h2 := congrArg (X.ρ g) h1
    rw [← e] at h2
    have e3 : h * g = g * (g⁻¹ * h * g) := by group
    rw [← e, e3, h2]
  have mem : ContinuousLinearMap.adjoint T f ∈ W := fun h hh => ext_inner_right ℂ fun w => by
    rw [inner_rho, ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
      show T (X.ρ h⁻¹ w) = π.ρ (j h⁻¹) (T w) from hT h⁻¹ w, map_inv j, ← inner_rho, hf h hh]
  rcases X.irr W cW iW with e | e
  · have z : ContinuousLinearMap.adjoint T f = 0 := by
      rw [e] at mem
      exact (Submodule.mem_bot ℂ).1 mem
    rw [← ContinuousLinearMap.adjoint_inner_right, z, inner_zero_right]
  · exact absurd (LinearIsometryEquiv.ext fun a => (e ▸ Submodule.mem_top : a ∈ W) g hg) hne
theorem ker : KernelDifferenceOperator := by
  intro H _ _ _ _ Γ _ μ _ D hD hf ℓ cℓ aℓ φ φ' mφ mφ' iφ iφ' κ cκ ⟨C, hC⟩ hK v hv
  have : IsFiniteMeasure (μ.restrict D) := ⟨by simpa using hf⟩
  have per : ∀ γ ∈ Γ, ∀ z x, κ (ℓ (z⁻¹ * (γ * x))) = κ (ℓ (z⁻¹ * x)) := fun γ hγ z x => by
    rw [← hK, ← hK]; exact congrArg₂ (· - ·) (K_r φ hγ z x) (K_r φ' hγ z x)
  have ma : Measurable (adj φ) := Complex.continuous_conj.measurable.comp (mφ.comp measurable_inv)
  have ma' : Measurable (adj φ') := Complex.continuous_conj.measurable.comp (mφ'.comp measurable_inv)
  have ia := adj_int iφ
  have ia' := adj_int iφ'
  have key : ∀ f : C2S Γ μ D ∅, ⟪Op (LC ∅ hD) μ φ v - Op (LC ∅ hD) μ φ' v, jH (cuspidalL2Space_closed_invariant hD) f⟫_ℂ = 0 := fun f => by
    let g : H → ℂ := fun x => ∫ z in D, conj (κ (ℓ (z⁻¹ * x))) * f.1 z ∂μ
    have fi : Integrable f.1 (μ.restrict D) := f.2.2.2.1.integrable one_le_two
    have bi : Integrable (fun z => C * ‖f.1 z‖) (μ.restrict D) := fi.norm.const_mul C
    have bd : ∀ x z, ‖conj (κ (ℓ (z⁻¹ * x))) * f.1 z‖ ≤ C * ‖f.1 z‖ := fun x z => by
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
    have cz : ∀ x, Continuous fun z : H => conj (κ (ℓ (z⁻¹ * x))) * f.1 z := fun x =>
      (Complex.continuous_conj.comp (cκ.comp (cℓ.comp (continuous_inv.mul continuous_const)))).mul f.2.1
    have cont : Continuous g := continuous_of_dominated (fun x => (cz x).aestronglyMeasurable)
      (fun x => .of_forall (bd x)) bi (.of_forall fun z =>
        (Complex.continuous_conj.comp (cκ.comp (cℓ.comp (continuous_const.mul continuous_id)))).mul continuous_const)
    have mem : g ∈ C2S Γ μ D ∅ := ⟨cont, fun γ hγ x => by simp only [g, per γ hγ],
      MemLp.of_bound cont.aestronglyMeasurable (∫ z in D, C * ‖f.1 z‖ ∂μ)
        (.of_forall fun x => norm_integral_le_of_norm_le bi (.of_forall (bd x))),
      fun U hU => absurd hU (Set.notMem_empty _)⟩
    have fix : ∀ h, ℓ h = 0 → (LC ∅ hD).ρ h (jH (cuspidalL2Space_closed_invariant hD) ⟨g, mem⟩) = jH (cuspidalL2Space_closed_invariant hD) ⟨g, mem⟩ := fun h hh =>
      (π0_j _ hD h _).trans (congrArg _ (Subtype.ext (funext fun x => by
        show g (x * h) = g x
        simp only [g, ← mul_assoc, aℓ _ h, hh, add_zero])))
    have e : Op (LC ∅ hD) μ (adj φ) (jH (cuspidalL2Space_closed_invariant hD) f) - Op (LC ∅ hD) μ (adj φ') (jH (cuspidalL2Space_closed_invariant hD) f) =
        jH (cuspidalL2Space_closed_invariant hD) ⟨g, mem⟩ := by
      refine Subtype.ext (Lp.ext ?_)
      filter_upwards [Lp.coeFn_sub (Op (LC ∅ hD) μ (adj φ) (jH (cuspidalL2Space_closed_invariant hD) f)).1
          (Op (LC ∅ hD) μ (adj φ') (jH (cuspidalL2Space_closed_invariant hD) f)).1, op_ae hD hf ma ia f, op_ae hD hf ma' ia' f,
        jH_ae_eq_restrict (cuspidalL2Space_closed_invariant hD) ⟨g, mem⟩, ae_int hD hf ia f, ae_int hD hf ia' f] with x h0 h1 h2 h3 h4 h5
      refine h0.trans ?_
      rw [Pi.sub_apply, h1, h2, h3, ← integral_sub (integrable_Kr_mul_restrict hD ma f.2.1.measurable f.2.2.1 h4)
        (integrable_Kr_mul_restrict hD ma' f.2.1.measurable f.2.2.1 h5)]
      refine integral_congr_ae (.of_forall fun z => ?_)
      show AutomorphicKernel Γ (adj φ) x z * f.1 z - AutomorphicKernel Γ (adj φ') x z * f.1 z = conj (κ (ℓ (z⁻¹ * x))) * f.1 z
      rw [← sub_mul, automorphicKernel_adjoint, automorphicKernel_adjoint, ← map_sub, hK]
    rw [inner_sub_left, ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint, ← Op_adj _ iφ, ← Op_adj _ iφ',
      ← inner_sub_right, e]
    exact hv _ fix
  have all : ∀ u : (LC ∅ hD).E, ⟪Op (LC ∅ hD) μ φ v - Op (LC ∅ hD) μ φ' v, u⟫_ℂ = 0 := fun u =>
    (denseRange_jH (cuspidalL2Space_closed_invariant hD)).induction_on u (isClosed_eq (by fun_prop) continuous_const) key
  exact sub_eq_zero.1 (inner_self_eq_zero.1 (all _))
end PoissonOperatorIdentity
end SimpleTraceFormula
end
end
