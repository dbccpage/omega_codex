import Gln.Functoriality.SmallRank.AutomorphicForms.FiniteMultiplicity.ShellOperatorMatrix
import Gln.Functoriality.SmallRank.PadicGroups.DivisionAlgebraUnits.Topology
import Gln.Functoriality.SmallRank.PadicGroups.Characters.SupercuspidalCoefficients
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.AdelicGeneralLinearGroup
import Gln.Functoriality.SmallRank.PadicGroups.DivisionAlgebraRepresentations.TameCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules
section
open scoped Topology Classical
open MeasureTheory Filter Matrix Polynomial
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open DefiniteUnitaryGroup (HasChar Match reducedNorm₂ IsUnramifiedTwist)
open WeilDeligneTheory (Mat)
open AutomorphicRepresentationsGL (twC IsIsomorphicRep SC)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SimpleTraceFormula.LocalJacquetLanglandsExistence
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {D : Type} [Ring D] [Algebra (Fv F v) D]
  [FiniteDimensional (Fv F v) D] [TopologicalSpace D] [IsModuleTopology (Fv F v) D]
variable (v n D) in
structure DivisionAlgebraHypotheses : Prop where
  hn : 0 < n
  hu : ∀ x : D, x ≠ 0 → IsUnit x
  hc : Algebra.IsCentral (Fv F v) D
  hf : Module.finrank (Fv F v) D = n ^ 2
abbrev zD (v : Pl F) (D : Type) [Ring D] [Algebra (Fv F v) D] : Dˣ :=
  Units.map (algebraMap (Fv F v) D).toMonoidHom (SymplecticTransfer.unif v)
abbrev uniformizerScalar₂ (v : Pl F) (n : ℕ) : GLv (Fin n) v := GeneralLinearGroup.scalar _ (SymplecticTransfer.unif v)
theorem conj_mem_uniformizerFundamentalDomain_iff (x g : Dˣ) : x⁻¹ * g * x ∈ UniformizerFundamentalDomain v D ↔ g ∈ UniformizerFundamentalDomain v D := by
  have : Algebra.norm (Fv F v) (x⁻¹ * g * x).val = Algebra.norm (Fv F v) g.val := by
    simp only [Units.val_mul, map_mul]
    rw [mul_right_comm, ← map_mul, Units.inv_mul, map_one, one_mul]
  simp only [UniformizerFundamentalDomain, Set.mem_setOf_eq, this]
variable (h : DivisionAlgebraHypotheses v n D)
include h
theorem DivisionAlgebraHypotheses.lg : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis Dˣ := (div F v n D h.hn h.hu h.hc h.hf).2.2.2.2.1
theorem DivisionAlgebraHypotheses.cW : IsCompact (UniformizerFundamentalDomain v D) := (div F v n D h.hn h.hu h.hc h.hf).2.2.2.2.2.1
theorem DivisionAlgebraHypotheses.oW : IsOpen (UniformizerFundamentalDomain v D) := (div F v n D h.hn h.hu h.hc h.hf).2.2.2.2.2.2.1
theorem DivisionAlgebraHypotheses.pw (x : D) : reducedNorm₂ n (Fv F v) x ^ n = Algebra.norm (Fv F v) x :=
  (div F v n D h.hn h.hu h.hc h.hf).2.2.2.2.2.2.2.2.2.1 x
theorem DivisionAlgebraHypotheses.dense : Dense {g : Dˣ | IsEllipticRegularDivision v n g} := (div F v n D h.hn h.hu h.hc h.hf).2.2.2.2.2.2.2.2.2.2.2.1
theorem DivisionAlgebraHypotheses.iff (g : GLv (Fin n) v) (g' : Dˣ) : Match g g' ↔ IsEllipticRegularDivision v n g' ∧ g.val.charpoly = minpoly (Fv F v) g'.val :=
  (div F v n D h.hn h.hu h.hc h.hf).2.2.2.2.2.2.2.2.2.2.2.2.1 g g'
theorem DivisionAlgebraHypotheses.m {g : GLv (Fin n) v} {g' : Dˣ} (m : Match g g') : Ell g ∧ Match g⁻¹ g'⁻¹ ∧ (g ∈ GLUniformizerDomain v n ↔ g' ∈ UniformizerFundamentalDomain v D) ∧
    g.val.det = reducedNorm₂ n (Fv F v) g'.val ∧ ∀ g'', Match g g'' → IsConj g' g'' :=
  (div F v n D h.hn h.hu h.hc h.hf).2.2.2.2.2.2.2.2.2.2.2.2.2.1 g g' m
theorem DivisionAlgebraHypotheses.ex {g' : Dˣ} (e : IsEllipticRegularDivision v n g') : ∃ g : GLv (Fin n) v, Match g g' :=
  (div F v n D h.hn h.hu h.hc h.hf).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g' e
theorem DivisionAlgebraHypotheses.one : (1 : Dˣ) ∈ UniformizerFundamentalDomain v D := by
  simp only [UniformizerFundamentalDomain, Set.mem_setOf_eq, Units.val_one, map_one, norm_one, le_refl, and_true, h.hf]
  exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (SymplecticTransfer.one_lt_residueCard₇ v) (pow_pos h.hn 2).ne')
theorem DivisionAlgebraHypotheses.ext {a b : Dˣ → ℂ} (ca : Continuous a) (cb : Continuous b)
    (e : ∀ (g : GLv (Fin n) v) g', Match g g' → a g' = b g') : a = b :=
  Continuous.ext_on h.dense ca cb fun x hx => let ⟨g, m⟩ := h.ex hx; e g x m
theorem DivisionAlgebraHypotheses.smul {g : GLv (Fin n) v} {g' : Dˣ} (m : Match g g') : Match (uniformizerScalar₂ v n * g) (zD v D * g') := by
  obtain ⟨e1, e2⟩ := (h.iff g g').1 m
  have : Nonempty (Fin n) := ⟨⟨0, h.hn⟩⟩
  have ig : ∀ x : D, IsIntegral (Fv F v) x := fun x => Algebra.IsIntegral.isIntegral x
  have e3 : g.val.charpoly = minpoly (Fv F v) g.val :=
    minpoly.eq_of_irreducible_of_monic (h.m m).1 g.val.aeval_self_charpoly g.val.charpoly_monic
  have e : ∀ {A : Type} [Ring A] [Algebra (Fv F v) A] (u : Fv F v) (y : A) (p : (Fv F v)[X]),
      aeval (algebraMap _ A u * y) p = aeval y (p.comp (C u * X)) := fun u y p => by simp [aeval_comp]
  set u := SymplecticTransfer.unif v
  have s : aeval (algebraMap _ D u.val * g'.val) (uniformizerScalar₂ v n * g).val.charpoly = 0 := by
    rw [e, ← minpoly.dvd_iff, ← e2, e3, minpoly.dvd_iff, ← e]
    exact (uniformizerScalar₂ v n * g).val.aeval_self_charpoly
  have d : n ≤ (minpoly (Fv F v) (algebraMap _ D u.val * g'.val)).natDegree := by
    set p := minpoly (Fv F v) (algebraMap _ D u.val * g'.val)
    have p0 : p ≠ 0 := minpoly.ne_zero (ig _)
    have dg : (p.comp (C u.val * X)).natDegree = p.natDegree := by
      rw [natDegree_comp, natDegree_C_mul_X _ u.ne_zero, mul_one]
    have : minpoly (Fv F v) g'.val ∣ p.comp (C u.val * X) := minpoly.dvd _ _ ((e _ _ _).symm.trans (minpoly.aeval _ _))
    rw [← dg, ← show _ = n from e1]
    refine natDegree_le_of_dvd this fun z => p0 ?_
    have := congrArg (fun q => q.comp (C u⁻¹.val * X)) z
    simpa [comp_assoc, ← mul_assoc, ← C_mul] using this
  have k : (uniformizerScalar₂ v n * g).val.charpoly = minpoly (Fv F v) (algebraMap _ D u.val * g'.val) :=
    eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (ig _)) (charpoly_monic _) (minpoly.dvd _ _ s) (by simpa using d)
  exact (h.iff _ _).2 ⟨(congrArg natDegree k).symm.trans (by simp), k⟩
theorem DivisionAlgebraHypotheses.psi {χ : (Fv F v)ˣ →* ℂˣ} (u : ∀ a : (Fv F v)ˣ, ‖a.val‖ = 1 → χ a = 1) : ∃ ψ : Dˣ →* ℂˣ,
    (∀ᶠ x in 𝓝 (1 : Dˣ), ψ x = 1) ∧ ∀ (g : GLv (Fin n) v) g', Match g g' → ψ g' = χ (GeneralLinearGroup.det g) := by
  have n0 : ∀ x : Dˣ, reducedNorm₂ n (Fv F v) x.val ≠ 0 := fun x e => (x.isUnit.map (Algebra.norm (Fv F v))).ne_zero (by
    rw [← h.pw, e, zero_pow h.hn.ne'])
  have k : ∀ a b : (Fv F v)ˣ, ‖a.val‖ ^ n = ‖b.val‖ ^ n → χ a = χ b := fun a b e => by
    rw [← mul_inv_eq_one, ← map_inv, ← map_mul]
    refine u _ ?_
    rw [Units.val_mul, norm_mul, (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) h.hn.ne').1 e, ← norm_mul]; simp
  have p : ∀ x : D, ‖reducedNorm₂ n (Fv F v) x‖ ^ n = ‖Algebra.norm (Fv F v) x‖ := fun x => by rw [← norm_pow, h.pw]
  refine ⟨MonoidHom.mk' (fun x => χ (Units.mk0 _ (n0 x))) fun a b => ?_, ?_, fun g g' m => ?_⟩
  · rw [← map_mul]; apply k; simp [p, mul_pow]
  · obtain ⟨J, o, -, s⟩ := h.lg _ (h.oW.mem_nhds h.one)
    filter_upwards [o.mem_nhds J.one_mem] with x hx
    refine (k _ 1 ?_).trans χ.map_one
    have a := (s hx).2
    have b := (s (J.inv_mem hx)).2
    have c : ‖Algebra.norm (Fv F v) x.val‖ * ‖Algebra.norm (Fv F v) x⁻¹.val‖ = 1 := by rw [← norm_mul, ← map_mul]; simp
    rw [Units.val_mk0, p, Units.val_one, norm_one, one_pow]
    nlinarith [norm_nonneg (Algebra.norm (Fv F v) x.val), norm_nonneg (Algebra.norm (Fv F v) x⁻¹.val)]
  · exact congrArg χ (Units.ext (h.m m).2.2.2.1.symm)
variable [MeasurableSpace Dˣ] [LG Dˣ] (μ' : Measure Dˣ) [IsTwoSidedHaarMeasure μ']
theorem DivisionAlgebraHypotheses.wd : SupercuspidalOrbitalVanishing.IsCentralZpowersDomain (zD v D) (UniformizerFundamentalDomain v D) := ⟨fun x => Units.ext (Algebra.commutes _ _), ⟨h.cW.isClosed, h.oW⟩,
  (div F v n D h.hn h.hu h.hc h.hf).2.2.2.2.2.2.2.1, h.one, fun _ _ => ⟨_, h.cW, fun _ a _ _ _ _ => a⟩⟩
theorem DivisionAlgebraHypotheses.vol : (μ'.real (UniformizerFundamentalDomain v D) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ENNReal.toReal_ne_zero.2
  ⟨(h.oW.measure_pos μ' ⟨1, h.one⟩).ne', h.cW.measure_lt_top.ne⟩)
omit h in
theorem lc_left {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : Type} {f : G → X}
    (h : ∀ᶠ k in 𝓝 (1 : G), ∀ x, f (k * x) = f x) : IsLocallyConstant f :=
  (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
    have : Tendsto (fun y => y * x⁻¹) (𝓝 x) (𝓝 1) := by
      simpa using (continuous_mul_right x⁻¹).tendsto x
    filter_upwards [this h] with y hy
    simpa using hy x
theorem DivisionAlgebraHypotheses.mean : ∃ Λ : (Dˣ → ℂ) →ₗ[ℂ] ℂ,
    (∀ f, Continuous f → Λ f = (μ'.real (UniformizerFundamentalDomain v D) : ℂ)⁻¹ * ∫ x in UniformizerFundamentalDomain v D, f x ∂μ') ∧
    ∀ N : Subgroup Dˣ, (N : Set Dˣ) ∈ 𝓝 1 → zD v D ∈ N → Mean N Λ := by
  let C : Submodule ℂ (Dˣ → ℂ) :=
    { carrier := {f | Continuous f}, add_mem' := fun a b => a.add b, zero_mem' := continuous_const
      smul_mem' := fun c _ a => a.const_smul c }
  have i : ∀ f : C, IntegrableOn f.1 (UniformizerFundamentalDomain v D) μ' := fun f => f.2.continuousOn.integrableOn_compact h.cW
  obtain ⟨Λ, hΛ⟩ := LinearMap.exists_extend (p := C) (V' := ℂ)
    ⟨⟨fun f => (μ'.real (UniformizerFundamentalDomain v D) : ℂ)⁻¹ * ∫ x in UniformizerFundamentalDomain v D, f.1 x ∂μ', fun a b => by
      rw [← mul_add, ← integral_add (i a) (i b)]; rfl⟩, fun c a => by
      simp only [smul_eq_mul, RingHom.id_apply]
      rw [mul_left_comm, ← integral_const_mul c]; rfl⟩
  have k : ∀ f, Continuous f → Λ f = (μ'.real (UniformizerFundamentalDomain v D) : ℂ)⁻¹ * ∫ x in UniformizerFundamentalDomain v D, f x ∂μ' := fun f c =>
    DFunLike.congr_fun hΛ (⟨f, c⟩ : C)
  refine ⟨Λ, k, fun N o z => ⟨?_, fun f hf g => ?_⟩⟩
  · rw [k _ continuous_const]; simp [inv_mul_cancel₀ (h.vol μ')]
  · have c : Continuous f := (lc_left (Filter.mem_of_superset o hf)).continuous
    rw [k _ c, k _ (by fun_prop), (h.wd).I_left (hf _ z)]
end SimpleTraceFormula.LocalJacquetLanglandsExistence
end
end
section
open scoped Topology Classical
open MeasureTheory Filter Matrix Polynomial
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open DefiniteUnitaryGroup (HasChar Match reducedNorm₂ IsUnramifiedTwist)
open WeilDeligneTheory (Mat)
open AutomorphicRepresentationsGL (twC IsIsomorphicRep SC)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SimpleTraceFormula.LocalJacquetLanglandsExistence
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {D : Type} [Ring D] [Algebra (Fv F v) D]
  [FiniteDimensional (Fv F v) D] [TopologicalSpace D] [IsModuleTopology (Fv F v) D]
variable [LG (GLv (Fin n) v)] {μ : Measure (GLv (Fin n) v)} [IsTwoSidedHaarMeasure μ] [MeasurableSpace Dˣ] [LG Dˣ] {μ' : Measure Dˣ} [IsTwoSidedHaarMeasure μ']
  {σ σ' : Rp (GLv (Fin n) v)} {θ θ' : Dˣ → ℂ} {f : GLv (Fin n) v → ℂ} {f' : Dˣ → ℂ}
variable (μ μ') in
def PP (σ : Rp (GLv (Fin n) v)) (θ : Dˣ → ℂ) : Prop :=
  ∀ f f', IsLocallyConstantCompactSupport₂ f → IsLocallyConstantCompactSupport₂ f' → AreMatchingFunctions μ μ' f f' → trR μ σ f = ∫ x, f' x * θ x ∂μ'
def Cls {G : Type} [Group G] [TopologicalSpace G] (θ : G → ℂ) : Prop :=
  IsLocallyConstant θ ∧ ∀ x g, θ (x⁻¹ * g * x) = θ g
theorem int_loc {G : Type} [MeasurableSpace G] {m : Measure G} {a b : G → ℂ} {c : ℂ} (h : ∫ x, a x ∂m = 1)
    (e : ∀ x, a x ≠ 0 → b x = c) : ∫ x, a x * b x ∂m = c := by
  rw [← one_mul c, ← h, ← integral_mul_const]
  congr 1; ext x; by_cases k : a x = 0
  · simp [k]
  · rw [e x k]
theorem isLocallyConstantCompactSupport_mul {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] {a b : G → ℂ} (h : IsLocallyConstantCompactSupport₂ a)
    (k : IsLocallyConstant b) : IsLocallyConstantCompactSupport₂ fun x => a x * b x := ⟨h.1.mul k, h.2.mul_right⟩
theorem areMatchingFunctions_mul_classFunction (m : AreMatchingFunctions μ μ' f f') {κ : GLv (Fin n) v → ℂ} {κ' : Dˣ → ℂ} (c : Cls κ) (c' : Cls κ')
    (e : ∀ g g', Match g g' → κ g = κ' g') : AreMatchingFunctions μ μ' (fun x => f x * κ x) fun x => f' x * κ' x := by
  refine ⟨fun g a b ν hν => ?_, fun g g' k => ?_⟩
  · have := m.1 g a b ν hν
    simp only [TwistedOrbitalIntegral₂, id, c.2, integral_mul_const] at this ⊢
    rw [this, zero_mul]
  · have := m.2 g g' k
    simp only [OrbitalIntegralModUniformizer, c.2, c'.2, integral_mul_const] at this ⊢
    rw [this, e g g' k]
theorem sc_zero (s : SC σ) (hn : 1 < n) {Y : Type} [AddCommGroup Y] [Module ℂ Y] (φ : σ.Y →ₗ[ℂ] Y)
    (h : ∀ u : GLv (Fin n) v, u.val.det = 1 → ∀ y, φ (σ.π u y) = φ y) : φ = 0 := LinearMap.ext fun y => by
  refine (Submodule.span_le (p := LinearMap.ker φ)).2 ?_ (s.2.2 ⟨0, s.1⟩ ⟨⟨1, hn⟩, Fin.lt_def.2 one_pos⟩ y)
  rintro _ ⟨u, hu, y, rfl⟩
  simp [h u (SymplecticTransfer.mem_unipotentRadicalGL.1 hu).det]
theorem has_cen {z g a} (c : UniformizerActsBy σ z) (k : HasChar σ g a) : HasChar σ (uniformizerScalar₂ v n * g) (z * a) :=
  k.tr (.refl _) (.refl ℂ) (.refl σ.Y) (fun _ _ => rfl) (.of_forall fun _ _ => rfl) fun y => by
    rw [map_mul, c]; rfl
variable (h : DivisionAlgebraHypotheses v n D)
include h
theorem DivisionAlgebraHypotheses.pair (clozel_harris_taylor : MatchingFunctionsIntegralEq) (s : SC σ) {g : GLv (Fin n) v} {g' : Dˣ} (m : Match g g') {V} (hV : V ∈ 𝓝 g') :
    ∃ f f', IsLocallyConstantCompactSupport₂ f ∧ IsLocallyConstantCompactSupport₂ f' ∧ AreMatchingFunctions μ μ' f f' ∧ ((∀ x, f x ≠ 0 → Ell x) ∧ ∀ x, f' x ≠ 0 → IsEllipticRegularDivision v n x) ∧
      (∀ x, f' x ≠ 0 → x ∈ V) ∧ ∫ x, f' x ∂μ' = 1 ∧ trR μ σ f = chr σ g := by
  obtain ⟨-, -, a, b, -⟩ := (supercuspidalCoefficients_holds F v n μ h.hn).2 σ s
  obtain ⟨f, f', l, l', t, t', mt, i, i'⟩ := (clozel_harris_taylor F v n D h.hn h.hu h.hc h.hf μ μ').1 g g' m _ (a g (h.m m).1).2.2 V hV
  exact ⟨f, f', l, l', mt, ⟨fun x k => (t x (subset_tsupport _ k)).2, fun x k => (t' x (subset_tsupport _ k)).2⟩,
    fun x k => (t' x (subset_tsupport _ k)).1, i',
    (b f l fun x k => (t x k).2).trans (int_loc i fun x k => (t x (subset_tsupport _ k)).1)⟩
theorem DivisionAlgebraHypotheses.has (clozel_harris_taylor : MatchingFunctionsIntegralEq) (s : SC σ) (p : PP μ μ' σ θ) (l : IsLocallyConstant θ) (g : GLv (Fin n) v) (g' : Dˣ)
    (m : Match g g') : chr σ g = θ g' ∧ HasChar σ g (θ g') := by
  obtain ⟨f, f', a, a', mt, -, t, i, e⟩ := h.pair (μ := μ) (μ' := μ') clozel_harris_taylor s m (l.eventually_eq g')
  have : chr σ g = θ g' := by rw [← e, p f f' a a' mt, int_loc i t]
  exact ⟨this, this ▸ (((supercuspidalCoefficients_holds F v n μ h.hn).2 σ s).2.2.1 g (h.m m).1).1⟩
theorem DivisionAlgebraHypotheses.cen (s : SymplecticTransfer.Smooth σ.π) (l : Continuous θ) (k : ∀ g g', Match g g' → HasChar σ g (θ g')) {z} (c : UniformizerActsBy σ z) (x) :
    θ (zD v D * x) = z * θ x :=
  congrFun (h.ext (a := fun x => θ (zD v D * x)) (b := fun x => z * θ x) (by fun_prop) (by fun_prop) fun g g' m =>
    (k _ _ (h.smul m)).uniq s (has_cen c (k _ _ m))) x
theorem DivisionAlgebraHypotheses.fw (s : SC σ) (c : Cls θ) (k : ∀ g g', Match g g' → chr σ g = θ g') :
    ∃ f f' e, e ≠ 0 ∧ IsLocallyConstantCompactSupport₂ f ∧ IsLocallyConstantCompactSupport₂ f' ∧ AreMatchingFunctions μ μ' f f' ∧ trR μ σ f = e ∧
      (∀ θ' : Dˣ → ℂ, ∫ x, f' x * θ' x ∂μ' = e * ((μ'.real (UniformizerFundamentalDomain v D) : ℂ)⁻¹ * ∫ x in UniformizerFundamentalDomain v D, θ x⁻¹ * θ' x ∂μ')) ∧
      ∀ ρ' : Rp (GLv (Fin n) v), ρ'.Good → opR μ ρ' f ≠ 0 → IsUnramifiedTwist ρ' σ ∧ ∀ z, UniformizerActsBy σ z → UniformizerActsBy ρ' z → IsIsomorphicRep σ ρ' := by
  obtain ⟨van, b⟩ := supercuspidalCoefficients_holds F v n μ h.hn
  obtain ⟨-, ⟨l, y, sl, ly⟩, -, -, e, e0, b⟩ := b σ s
  obtain ⟨b1, b2, -, b4, b5, b6⟩ := b l y sl
  rw [ly, mul_one] at b4 b5
  set w : ℂ := ((μ'.real (UniformizerFundamentalDomain v D) : ℝ) : ℂ)
  refine ⟨_, (UniformizerFundamentalDomain v D).indicator fun x => e * w⁻¹ * θ x⁻¹, e, e0, b1, ⟨?_, ?_⟩, ⟨van _ b1 b2, fun g g' m => ?_⟩, b4,
    fun θ' => ?_, b6⟩
  · refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
    by_cases hx : x ∈ UniformizerFundamentalDomain v D
    · filter_upwards [h.oW.mem_nhds hx, (c.1.comp_continuous continuous_inv).eventually_eq x] with y a b
      rw [Set.indicator_of_mem a, Set.indicator_of_mem hx, show θ y⁻¹ = θ x⁻¹ from b]
    · filter_upwards [h.cW.isClosed.isOpen_compl.mem_nhds hx] with y a
      rw [Set.indicator_of_notMem a, Set.indicator_of_notMem hx]
  · exact HasCompactSupport.intro h.cW fun x hx => Set.indicator_of_notMem hx _
  · obtain ⟨m1, m2, m3, -⟩ := h.m m
    have : ∀ x, (UniformizerFundamentalDomain v D).indicator (fun x => e * w⁻¹ * θ x⁻¹) (x⁻¹ * g' * x) =
        if g' ∈ UniformizerFundamentalDomain v D then e * w⁻¹ * θ g'⁻¹ else 0 := fun x => by
      rw [Set.indicator_apply, show (x⁻¹ * g' * x)⁻¹ = x⁻¹ * g'⁻¹ * x by group, c.2]
      simp only [conj_mem_uniformizerFundamentalDomain_iff]
    rw [b5 g m1, OrbitalIntegralModUniformizer]
    simp only [this, m3, k _ _ m2, setIntegral_const, Complex.real_smul]
    have := h.vol μ'
    split_ifs
    · show _ = w * _; rw [← mul_assoc, mul_comm w, inv_mul_cancel_right₀ this]
    · simp
  · rw [← mul_assoc, ← integral_const_mul, ← integral_indicator h.oW.measurableSet]
    congr 1; ext x; by_cases hx : x ∈ UniformizerFundamentalDomain v D <;> simp [hx, mul_assoc]
theorem DivisionAlgebraHypotheses.nrm (clozel_harris_taylor : MatchingFunctionsIntegralEq) (s : SC σ) (p : PP μ μ' σ θ) (c : Cls θ) :
    (μ'.real (UniformizerFundamentalDomain v D) : ℂ)⁻¹ * ∫ x in UniformizerFundamentalDomain v D, θ x⁻¹ * θ x ∂μ' = 1 := by
  obtain ⟨f, f', e, e0, a, a', mt, t, i, -⟩ := h.fw (μ := μ) (μ' := μ') s c fun g g' m => (h.has clozel_harris_taylor s p c.1 g g' m).1
  have := p f f' a a' mt
  rw [t, i] at this
  exact mul_left_cancel₀ e0 (by rw [← this, mul_one])
theorem DivisionAlgebraHypotheses.ne (clozel_harris_taylor : MatchingFunctionsIntegralEq) (s : SC σ) (p : PP μ μ' σ θ) (c : Cls θ) :
    ∃ (g : GLv (Fin n) v) (g' : Dˣ), Match g g' ∧ θ g' ≠ 0 := by
  by_contra! k
  have := h.nrm clozel_harris_taylor s p c
  rw [h.ext c.1.continuous (continuous_const (y := 0)) k] at this
  simp at this
omit h in
theorem cls_hom {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (ψ : G →* ℂˣ)
    (o : ∀ᶠ x in 𝓝 (1 : G), ψ x = 1) : Cls fun x => (ψ x : ℂ) :=
  ⟨lc_left (o.mono fun k e x => by rw [map_mul, e, one_mul]), fun x g => by
    simp only [map_mul, map_inv]; rw [mul_right_comm, inv_mul_cancel, one_mul]⟩
omit h in
theorem cls_tr {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {d} {r : G →* Mat d ℂ}
    (o : IsOpen {g | r g = 1}) (a : ℂ) : Cls fun x => a * (r x).trace :=
  ⟨lc_left (Filter.mem_of_superset (o.mem_nhds r.map_one) fun k e x => by rw [map_mul, show r k = 1 from e, one_mul]),
    fun x g => by simp only [map_mul]; rw [trace_mul_cycle, ← map_mul, mul_inv_cancel, map_one, one_mul]⟩
omit h in
theorem unr_norm {χ : (Fv F v)ˣ →* ℂˣ} (u : ∀ a : (Fv F v)ˣ, Valued.v a.val = 1 → χ a = 1) (a : (Fv F v)ˣ)
    (k : ‖a.val‖ = 1) : χ a = 1 := u a (le_antisymm (Valued.toNormedField.norm_le_one_iff.1 k.le)
      (Valued.toNormedField.one_le_norm_iff.1 k.ge))
omit h in
theorem unr_ev {χ : (Fv F v)ˣ →* ℂˣ} (u : ∀ a : (Fv F v)ˣ, ‖a.val‖ = 1 → χ a = 1) :
    ∀ᶠ g in 𝓝 (1 : GLv (Fin n) v), (χ.comp GeneralLinearGroup.det) g = 1 := by
  filter_upwards [SymplecticTransfer.integralGLSubgroup_open.mem_nhds (SymplecticTransfer.IntegralGLSubgroup v _).one_mem] with g b
  exact u _ (SymplecticTransfer.mem_integralGL_iff_norm_det.1 b).2
variable (μ μ') in
def Core (σ : Rp (GLv (Fin n) v)) : Prop :=
  ∃ (d : ℕ) (r : Dˣ →* Mat d ℂ) (a : ℂ), IsIrreducibleSmoothDivisionRep r ∧ ‖a‖ = 1 ∧ PP μ μ' σ fun x => a * (r x).trace
theorem DivisionAlgebraHypotheses.tw (s : SymplecticTransfer.Smooth σ.π) (s' : SymplecticTransfer.Smooth σ'.π) (u : IsUnramifiedTwist σ' σ) (c : Core μ μ' σ') : Core μ μ' σ := by
  obtain ⟨χ, u, i⟩ := u
  obtain ⟨d, r, a, ⟨o, ir⟩, a1, p⟩ := c
  have u' : ∀ a : (Fv F v)ˣ, ‖a.val‖ = 1 → χ⁻¹ a = 1 := fun a k => by simp [unr_norm u a k]
  obtain ⟨ψ, o', e⟩ := h.psi u'
  let r' : Dˣ →* Mat d ℂ := ⟨⟨fun x => (ψ x : ℂ) • r x, by simp⟩, fun a b => by simp [smul_smul, mul_comm]⟩
  refine ⟨d, r', a, ⟨Subgroup.isOpen_of_mem_nhds r'.ker (g := 1) ?_, ir.1, fun V hV => ir.2 V fun g y hy => ?_⟩, a1,
    fun f f' l l' m => ?_⟩
  · filter_upwards [o', o.mem_nhds r.map_one] with x a b
    show (ψ x : ℂ) • r x = 1
    rw [a, show r x = 1 from b]; simp
  · have := hV g y hy
    rw [show r' g = (ψ g : ℂ) • r g from rfl, smul_mulVec] at this
    exact (V.smul_mem_iff (ψ g).ne_zero).1 this
  · have c := cls_hom _ (unr_ev (n := n) u')
    have lf := isLocallyConstantCompactSupport_mul l c.1
    have := p _ _ lf (isLocallyConstantCompactSupport_mul l' (cls_hom ψ o').1) (areMatchingFunctions_mul_classFunction m c (cls_hom ψ o') fun g g' m => by rw [e g g' m]; rfl)
    rw [SmoothConvolutionOperator.tr_iso s' i lf, trR, ← SmoothConvolutionOperator.uniq (SmoothConvolutionOperator.smooth_iso s' i) lf (A := opR μ σ f) fun l₀ y => ?_] at this
    · refine this.trans (by congr 1; ext x; simp only [show r' x = (ψ x : ℂ) • r x from rfl, trace_smul, smul_eq_mul]; ring)
    · refine (SmoothConvolutionOperator.isOp s l l₀ y).trans ?_
      congr 1; ext g
      show _ = _ * l₀ ((_ : ℂ) • σ.π g y)
      refine Eq.trans ?_ (congrArg _ (l₀.map_smul _ _).symm)
      simp [mul_assoc]
      exact .inl rfl
end SimpleTraceFormula.LocalJacquetLanglandsExistence
end
end
section
open scoped Topology Classical
open MeasureTheory Filter Matrix Polynomial
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open DefiniteUnitaryGroup (HasChar Match reducedNorm₂ IsUnramifiedTwist)
open WeilDeligneTheory (Mat)
open AutomorphicRepresentationsGL (twC IsIsomorphicRep SC)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SimpleTraceFormula.LocalJacquetLanglandsExistence
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {D : Type} [Ring D] [Algebra (Fv F v) D]
  [FiniteDimensional (Fv F v) D] [TopologicalSpace D] [IsModuleTopology (Fv F v) D]
variable (D) in
def ExistsJacquetLanglandsTransfer (σ : Rp (GLv (Fin n) v)) : Prop :=
  ∃ (d : ℕ) (r : Dˣ →* Mat d ℂ), IsIrreducibleSmoothDivisionRep r ∧ JLs (fun g => (r g).trace) σ ∧ (1 < n → ¬ ∃ χ : (Fv F v)ˣ →* ℂˣ,
    Continuous χ ∧ ∀ (g : GLv (Fin n) v) (g' : Dˣ), Match g g' → (r g').trace = χ (GeneralLinearGroup.det g)) ∧
    ∀ σ' : Rp (GLv (Fin n) v), AutomorphicRepresentationsGL.SC σ' → JLs (fun g => (r g).trace) σ' → AutomorphicRepresentationsGL.IsIsomorphicRep σ σ'
theorem nz {a : ℂ} (h : ‖a‖ = 1) : a ≠ 0 := fun e => by simp [e] at h
theorem DivisionAlgebraHypotheses.uq (h : DivisionAlgebraHypotheses v n D) {σ : Rp (GLv (Fin n) v)} (s : SymplecticTransfer.Smooth σ.π) {d d'} {r : Dˣ →* Mat d ℂ} {r' : Dˣ →* Mat d' ℂ}
    (i : IsIrreducibleSmoothDivisionRep r) (i' : IsIrreducibleSmoothDivisionRep r') (j : JLs (fun g => (r g).trace) σ) (j' : JLs (fun g => (r' g).trace) σ) (g) :
    (r' g).trace = (r g).trace := by
  obtain ⟨a, a1, j⟩ := j
  obtain ⟨a', -, j'⟩ := j'
  by_contra ne
  have := (div F v n D h.hn h.hu h.hc h.hf).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 Bool (fun b => Bool.rec d d' b)
    (fun b => Bool.rec r r' b) (fun b => Bool.rec a (-a') b) (fun b => Bool.rec i i' b) (fun k k' e => by
      cases k <;> cases k' <;> first | rfl | exact absurd (e g) ne | exact absurd (e g).symm ne) fun x hx => by
      obtain ⟨y, m⟩ := h.ex hx
      have := (j _ _ m).uniq s (j' _ _ m)
      simp only [Fintype.sum_bool]
      linear_combination this
  exact nz a1 (congrFun this false)
variable [LG (GLv (Fin n) v)] {μ : Measure (GLv (Fin n) v)} [IsTwoSidedHaarMeasure μ] [MeasurableSpace Dˣ] [LG Dˣ] {μ' : Measure Dˣ} [IsTwoSidedHaarMeasure μ']
  {σ σ' : Rp (GLv (Fin n) v)} {θ θ' : Dˣ → ℂ}
theorem DivisionAlgebraHypotheses.jl0 (h : DivisionAlgebraHypotheses v n D) (clozel_harris_taylor : MatchingFunctionsIntegralEq) (c : ∀ σ : Rp (GLv (Fin n) v), SC σ → Core μ μ' σ) (s : SC σ) : ExistsJacquetLanglandsTransfer D σ := by
  obtain ⟨d, r, a, i, a1, p⟩ := c σ s
  have cl := cls_tr i.1 a
  have hs := h.has clozel_harris_taylor s p cl.1
  obtain ⟨f, f', e, e0, l, l', mt, t, -, u⟩ := h.fw (μ := μ) (μ' := μ') s cl fun g g' m => (hs g g' m).1
  refine ⟨d, r, i, ⟨a, a1, fun g g' m => (hs g g' m).2⟩, fun hn ⟨χ, k, nr⟩ => ?_, fun σ' s' ⟨b, b1, j⟩ => ?_⟩
  · let κ := χ.comp (GeneralLinearGroup.det (n := Fin n))
    have k1 : ∀ᶠ g in 𝓝 1, κ g = 1 :=
      (AutomorphicRepresentationsGL.Loc.char_open κ (k.comp GeneralLinearGroup.continuous_det)).mono fun _ hg => Units.ext hg
    have ck := cls_hom κ k1
    have c1 := cls_tr i.1 1
    have := (clozel_harris_taylor F v n D h.hn h.hu h.hc h.hf μ μ').2 _ _ (isLocallyConstantCompactSupport_mul l ck.1) (isLocallyConstantCompactSupport_mul l' c1.1)
      (areMatchingFunctions_mul_classFunction mt ck c1 fun g g' m => by rw [one_mul]; exact (nr g g' m).symm)
    have e1 := p f f' l l' mt
    simp only [mul_left_comm _ a, integral_const_mul, t] at e1
    simp only [one_mul] at this
    let ρ := twC (AutomorphicRepresentationsGL.triv _) κ
    have G : ρ.Good := ⟨LocalHarmonicAnalysis.Jac.smooth_iff.2 fun y => k1.mono fun g e => by
      show (κ g : ℂ) • y = y
      rw [e, Units.val_one, one_smul],
      LocalHarmonicAnalysis.Jac.irr_tw ⟨(inferInstance : Nontrivial ℂ), fun W _ => (eq_bot_or_eq_top (α := Submodule ℂ ℂ) W)⟩⟩
    obtain ⟨⟨χ', -, φ, hφ⟩, -⟩ := u ρ G fun z => e0 (by
      have q := SmoothConvolutionOperator.isOp (μ := μ) G.1 l (LinearMap.id : ℂ →ₗ[ℂ] ℂ) (1 : ℂ)
      rw [z] at q
      rw [e1, ← this, show ∫ x, f x * κ x ∂μ = 0 from Eq.trans (by congr 1; ext x; congr 1; exact (mul_one _).symm) q.symm,
        mul_zero])
    have z := sc_zero s hn (Y := ρ.Y) φ.symm.toLinearMap fun g hg y => φ.injective (by
      have d1 : GeneralLinearGroup.det g = 1 := Units.ext hg
      have q := hφ g (φ.symm y)
      have q1 : ρ.π g (φ.symm y) = φ.symm y := by
        show (χ (GeneralLinearGroup.det g) : ℂ) • φ.symm y = _
        rw [d1, map_one, Units.val_one, one_smul]
      have q2 : ∀ y, (twC σ (χ'.comp GeneralLinearGroup.det)).π g y = σ.π g y := fun y => by
        show (χ' (GeneralLinearGroup.det g) : ℂ) • σ.π g y = _
        rw [d1, map_one, Units.val_one]; exact one_smul _ _
      rw [q1, q2] at q
      exact (φ.apply_symm_apply _).trans (((congrArg (σ.π g) (φ.apply_symm_apply y)).symm.trans q.symm)))
    obtain ⟨y, y0⟩ := @exists_ne _ s.2.1.2.1 0
    exact y0 (φ.symm.injective ((DFunLike.congr_fun z y).trans (map_zero _).symm))
  · obtain ⟨d', r', a', i', -, p'⟩ := c σ' s'
    have cl' := cls_tr i'.1 a'
    have hs' := h.has clozel_harris_taylor s' p' cl'.1
    have e1 : (fun x => a' * (r' x).trace) = fun x => b * (r x).trace :=
      h.ext cl'.1.continuous (cls_tr i.1 b).1.continuous fun g g' m => (hs' g g' m).2.uniq s'.2.1.1 (j g g' m)
    have e2 := p f f' l l' mt
    have e3 := p' f f' l l' mt
    rw [e1] at e3
    simp only [mul_left_comm _ a, mul_left_comm _ b, integral_const_mul, t] at e2 e3
    refine (u σ' s'.2.1 fun z => ?_).2 _ ((supercuspidalCoefficients_holds F v n μ h.hn).2 σ s).1.choose_spec.2 ?_
    · rw [trR, z, SmoothConvolutionOperator.finiteRankTrace_zero] at e3
      rw [(mul_eq_zero.1 e3.symm).resolve_left (nz b1), mul_zero] at e2
      exact e0 e2
    · obtain ⟨z', -, c'⟩ := ((supercuspidalCoefficients_holds F v n μ h.hn).2 σ' s').1
      obtain ⟨-, g', -, ne⟩ := h.ne clozel_harris_taylor s p cl
      have x1 := h.cen s.2.1.1 cl.1.continuous (fun g g' m => (hs g g' m).2) ((supercuspidalCoefficients_holds F v n μ h.hn).2 σ s).1.choose_spec.2 g'
      have x2 := h.cen s'.2.1.1 (cls_tr i.1 b).1.continuous j c' g'
      convert c'
      refine mul_right_cancel₀ (mul_ne_zero ne (nz b1)) ?_
      linear_combination a * x2 - b * x1
section two
variable {v₂ : Pl F} {D₂ : Type} [Ring D₂] [Algebra (Fv F v₂) D₂] [FiniteDimensional (Fv F v₂) D₂] [TopologicalSpace D₂]
  [IsModuleTopology (Fv F v₂) D₂] [LG (GLv (Fin n) v₂)] {μ₂ : Measure (GLv (Fin n) v₂)} [IsTwoSidedHaarMeasure μ₂] [MeasurableSpace D₂ˣ]
  [LG D₂ˣ] {μ₂' : Measure D₂ˣ} [IsTwoSidedHaarMeasure μ₂'] {σ₂ : Rp (GLv (Fin n) v₂)}
theorem half (h₂ : DivisionAlgebraHypotheses v₂ n D₂) (clozel_harris_taylor : MatchingFunctionsIntegralEq) (s₂ : SC σ₂) {T : Dˣ → D₂ˣ → ℂ}
    (lc : ∀ b₀, ∀ᶠ b in 𝓝 b₀, ∀ a, T a b = T a b₀)
    (ID : ∀ f f' f₂ f₂' (θ : Dˣ → ℂ), IsLocallyConstantCompactSupport₂ f → IsLocallyConstantCompactSupport₂ f' → AreMatchingFunctions μ μ' f f' → IsLocallyConstantCompactSupport₂ f₂ → IsLocallyConstantCompactSupport₂ f₂' → AreMatchingFunctions μ₂ μ₂' f₂ f₂' →
      ((∀ x, f₂ x ≠ 0 → Ell x) ∧ ∀ x, f₂' x ≠ 0 → IsEllipticRegularDivision v₂ n x) → (∀ a b, f₂' b ≠ 0 → T a b = θ a) →
      (∫ x, f' x * θ x ∂μ') * ∫ x, f₂' x ∂μ₂' = trR μ σ f * trR μ₂ σ₂ f₂) {g g'} (m : Match g g')
    {f f'} (l : IsLocallyConstantCompactSupport₂ f) (l' : IsLocallyConstantCompactSupport₂ f') (mt : AreMatchingFunctions μ μ' f f') : ∫ x, f' x * T x g' ∂μ' = trR μ σ f * chr σ₂ g := by
  obtain ⟨f₂, f₂', a, a', b, c, d, e, t⟩ := h₂.pair (μ := μ₂) (μ' := μ₂') clozel_harris_taylor s₂ m (lc g')
  have := ID f f' f₂ f₂' _ l l' mt a a' b c fun x y k => d y k x
  rwa [e, t, mul_one] at this
theorem two (h : DivisionAlgebraHypotheses v n D) (h₂ : DivisionAlgebraHypotheses v₂ n D₂) (clozel_harris_taylor : MatchingFunctionsIntegralEq) (s : SC σ) (s₂ : SC σ₂) {g₂ g₂'} (m₂ : Match g₂ (g₂' : D₂ˣ))
    (n₂ : chr σ₂ g₂ ≠ 0) {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (R : Representation ℂ (Dˣ × D₂ˣ) V) (o : ∀ᶠ x in 𝓝 1, R x = 1)
    (U : ∀ x (c : ℂ), (∀ y, R.character (x * y) = c * R.character y) → R x = c • 1)
    (ID : ∀ f f' f₂ f₂', IsLocallyConstantCompactSupport₂ f → IsLocallyConstantCompactSupport₂ f' → AreMatchingFunctions μ μ' f f' → IsLocallyConstantCompactSupport₂ f₂ → IsLocallyConstantCompactSupport₂ f₂' → AreMatchingFunctions μ₂ μ₂' f₂ f₂' →
      (((∀ x, f x ≠ 0 → Ell x) ∧ ∀ x, f' x ≠ 0 → IsEllipticRegularDivision v n x) ∨
      ((∀ x, f₂ x ≠ 0 → Ell x) ∧ ∀ x, f₂' x ≠ 0 → IsEllipticRegularDivision v₂ n x)) →
      ∫ x, f' x.1 * f₂' x.2 * R.character x ∂μ'.prod μ₂' = trR μ σ f * trR μ₂ σ₂ f₂) : Core μ μ' σ := by
  have o1 : ∀ᶠ x in 𝓝 (1 : Dˣ), R (x, 1) = 1 := (Continuous.prodMk_left 1).continuousAt.eventually o
  have o2 : ∀ᶠ x in 𝓝 (1 : D₂ˣ), R (1, x) = 1 := (Continuous.prodMk_right 1).continuousAt.eventually o
  have l1 : IsLocallyConstant fun a : Dˣ => fun b : D₂ˣ => R.character (a, b) := lc_left (o1.mono fun k e a => funext fun b => by
    rw [show (k * a, b) = (k, 1) * (a, b) by simp, Representation.character, map_mul, e, one_mul]; rfl)
  have l2 : IsLocallyConstant fun b : D₂ˣ => fun a : Dˣ => R.character (a, b) := lc_left (o2.mono fun k e b => funext fun a => by
    rw [show (a, k * b) = (1, k) * (a, b) by simp, Representation.character, map_mul, e, one_mul]; rfl)
  have c1 : ∀ b (c : ℂ), Cls fun a => R.character (a, b) * c := fun b c => ⟨l1.comp fun t => t b * c, fun x g => by
    simpa using congrArg (· * c) (R.char_conj (g, b) (x⁻¹, 1))⟩
  have c2 : ∀ a (c : ℂ), Cls fun b => R.character (a, b) * c := fun a c => ⟨l2.comp fun t => t a * c, fun x g => by
    simpa using congrArg (· * c) (R.char_conj (a, g) (1, x⁻¹))⟩
  have H1 := @half F _ _ v n D _ _ _ _ _ _ μ _ _ _ μ' _ σ v₂ D₂ _ _ _ _ _ _ μ₂ _ _ _ μ₂' _ σ₂ h₂ clozel_harris_taylor s₂
    (fun a b => R.character (a, b)) (fun b₀ => (l2.eventually_eq b₀).mono fun b e a => congrFun e a)
    fun f f' f₂ f₂' θ a b c a' b' c' e t => by
      rw [← ID f f' f₂ f₂' a b c a' b' c' (.inr e), ← integral_prod_mul (fun x => f' x * θ x)]
      congr 1; ext x; by_cases k : f₂' x.2 = 0
      · simp [k]
      · rw [← t x.1 x.2 k]; ring
  have H2 := @half F _ _ v₂ n D₂ _ _ _ _ _ _ μ₂ _ _ _ μ₂' _ σ₂ v D _ _ _ _ _ _ μ _ _ _ μ' _ σ h clozel_harris_taylor s
    (fun b a => R.character (a, b)) (fun b₀ => (l1.eventually_eq b₀).mono fun b e a => congrFun e a)
    fun f₂ f₂' f f' θ a' b' c' a b c e t => by
      rw [mul_comm (trR _ _ _), ← ID f f' f₂ f₂' a b c a' b' c' (.inl e), mul_comm, ← integral_prod_mul f' fun x => f₂' x * θ x]
      congr 1; ext x; by_cases k : f' x.1 = 0
      · simp [k]
      · rw [← t x.2 x.1 k]; ring
  have p1 : PP μ μ' σ fun a => R.character (a, g₂') * (chr σ₂ g₂)⁻¹ := fun f f' a b c => by
    simp only [← mul_assoc, integral_mul_const, H1 m₂ a b c, mul_inv_cancel_right₀ n₂]
  obtain ⟨g₁, g₁', m₁, n₁⟩ := h.ne clozel_harris_taylor s p1 (c1 _ _)
  have hs1 := h.has clozel_harris_taylor s p1 (c1 _ _).1
  rw [← (hs1 _ _ m₁).1] at n₁
  have p2 : PP μ₂ μ₂' σ₂ fun b => R.character (g₁', b) * (chr σ g₁)⁻¹ := fun f f' a b c => by
    simp only [← mul_assoc, integral_mul_const, H2 m₁ a b c, mul_inv_cancel_right₀ n₁]
  have hs2 := h₂.has clozel_harris_taylor s₂ p2 (c2 _ _).1
  set θ₁ := fun a => R.character (a, g₂') * (chr σ₂ g₂)⁻¹
  set θ₂ := fun b => R.character (g₁', b) * (chr σ g₁)⁻¹
  have T : ∀ x, R.character x = θ₁ x.1 * θ₂ x.2 := fun ⟨a, b⟩ => by
    refine congrFun (h₂.ext (a := fun b => R.character (a, b)) (b := fun b => θ₁ a * θ₂ b) (l2.comp fun t => t a).continuous
      (continuous_const.mul (c2 _ _).1.continuous) fun g g' m => ?_) b
    refine congrFun (h.ext (a := fun a => R.character (a, g')) (b := fun a => θ₁ a * θ₂ g') (l1.comp fun t => t g').continuous
      ((c1 _ _).1.continuous.mul continuous_const) fun k k' m' => ?_) a
    obtain ⟨f, f', x1, x2, x3, -, x4, x5, x6⟩ := h.pair (μ := μ) (μ' := μ') clozel_harris_taylor s m' (l1.eventually_eq k')
    have := H1 m x1 x2 x3
    rwa [int_loc x5 fun x y => congrFun (x4 x y) g', x6, (hs1 _ _ m').1, (hs2 _ _ m).1] at this
  obtain ⟨z₁, -, k₁⟩ := ((supercuspidalCoefficients_holds F v n μ h.hn).2 σ s).1
  obtain ⟨z₂, -, k₂⟩ := ((supercuspidalCoefficients_holds F v₂ n μ₂ h.hn).2 σ₂ s₂).1
  have Z₁ := U (zD v D, 1) z₁ fun y => by
    rw [T, T, Prod.fst_mul, Prod.snd_mul, one_mul, h.cen (θ := θ₁) s.2.1.1 (c1 _ _).1.continuous (fun g g' m => (hs1 g g' m).2) k₁,
      mul_assoc]
  have Z₂ := U (1, zD v₂ D₂) z₂ fun y => by
    rw [T, T, Prod.fst_mul, Prod.snd_mul, one_mul, h₂.cen (θ := θ₂) s₂.2.1.1 (c2 _ _).1.continuous (fun g g' m => (hs2 g g' m).2) k₂,
      mul_left_comm]
  let N : Subgroup (Dˣ × D₂ˣ) :=
    { carrier := {x | ∃ c : ℂ, R x = c • 1}, one_mem' := ⟨1, by simp⟩
      mul_mem' := fun ⟨a, e⟩ ⟨b, e'⟩ => ⟨a * b, by rw [map_mul, e, e']; simp [smul_smul, mul_comm]⟩
      inv_mem' := fun {x} ⟨a, e⟩ => by
        have k : a • R x⁻¹ = 1 := by
          have := show R x * R x⁻¹ = 1 by rw [← map_mul, mul_inv_cancel, map_one]
          rwa [e, smul_mul_assoc, one_mul] at this
        by_cases a0 : a = 0
        · exact ⟨0, by rw [← one_mul (R x⁻¹), ← k, a0, zero_smul, zero_mul, zero_smul]⟩
        · exact ⟨a⁻¹, by rw [← k, smul_smul, inv_mul_cancel₀ a0, one_smul]⟩ }
  obtain ⟨Λ, a1, a2⟩ := h.mean μ'
  obtain ⟨Λ', b1, b2⟩ := h₂.mean μ₂'
  obtain ⟨d, r, a, ir, kr, a0, e⟩ := alg (a2 (N.comap (MonoidHom.inl _ _)) (o1.mono fun x e => ⟨1, by simpa using e⟩) ⟨_, Z₁⟩)
    (b2 (N.comap (MonoidHom.inr _ _)) (o2.mono fun x e => ⟨1, by simpa using e⟩) ⟨_, Z₂⟩) R
    (fun k hk => by
      obtain ⟨c, e⟩ := N.mul_mem hk.1 hk.2
      have : R k = c • 1 := by simpa using e
      exact ⟨c, this, this⟩) T
    ((a1 _ (((c1 _ _).1.continuous.comp continuous_inv).mul (c1 _ _).1.continuous)).trans (h.nrm clozel_harris_taylor s p1 (c1 _ _)))
    ((b1 _ (((c2 _ _).1.continuous.comp continuous_inv).mul (c2 _ _).1.continuous)).trans (h₂.nrm clozel_harris_taylor s₂ p2 (c2 _ _)))
  exact ⟨d, r, a, ⟨Subgroup.isOpen_of_mem_nhds r.ker (g := 1) (o1.mono kr), ir⟩, a0, funext e ▸ p1⟩
end two
end SimpleTraceFormula.LocalJacquetLanglandsExistence
end
end
section
open scoped Topology Classical
open MeasureTheory Filter Matrix Function
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open DefiniteUnitaryGroup (HasChar Match reducedNorm₂ IsUnramifiedTwist)
open WeilDeligneTheory (Mat)
open AutomorphicRepresentationsGL (IsIsomorphicRep SC)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.GlobalJacquetLanglandsLemmas
open LocalJacquetLanglandsExistence
section one
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {D : Type} [Ring D] [Algebra (Fv F v) D]
  [FiniteDimensional (Fv F v) D] [TopologicalSpace D] [IsModuleTopology (Fv F v) D]
  [LG (GLv (Fin n) v)] (μ : Measure (GLv (Fin n) v)) [IsTwoSidedHaarMeasure μ] [MeasurableSpace Dˣ] [LG Dˣ] (μ' : Measure Dˣ) [IsTwoSidedHaarMeasure μ']
  {σ : Rp (GLv (Fin n) v)} {θ : Dˣ → ℂ} (h : DivisionAlgebraHypotheses v n D)
include h
theorem fw (s : SC σ) (c : Cls θ) (k : ∀ g g', Match g g' → HasChar σ g (θ g')) :
    ∃ f f' e, e ≠ 0 ∧ IsLocallyConstantCompactSupport₂ f ∧ IsLocallyConstantCompactSupport₂ f' ∧ AreMatchingFunctions μ μ' f f' ∧ CuspLoc f ∧ trR μ σ f = e ∧
      (∀ θ' : Dˣ → ℂ, ∫ x, f' x * θ' x ∂μ' = e * ((μ'.real (UniformizerFundamentalDomain v D) : ℂ)⁻¹ * ∫ x in UniformizerFundamentalDomain v D, θ x⁻¹ * θ' x ∂μ')) ∧
      ∀ ρ' : Rp (GLv (Fin n) v), ρ'.Good → opR μ ρ' f ≠ 0 → ∀ z, UniformizerActsBy σ z → UniformizerActsBy ρ' z → IsIsomorphicRep σ ρ' := by
  obtain ⟨van, b⟩ := supercuspidalCoefficients_holds F v n μ h.hn
  obtain ⟨-, ⟨l, y, sl, ly⟩, u, -, e, e0, b⟩ := b σ s
  replace k : ∀ g g', Match g g' → chr σ g = θ g' := fun g g' m => ((u g (h.m m).1).2.1 _ (k g g' m)).symm
  obtain ⟨b1, b2, -, b4, b5, b6⟩ := b l y sl
  rw [ly, mul_one] at b4 b5
  set w : ℂ := ((μ'.real (UniformizerFundamentalDomain v D) : ℝ) : ℂ)
  refine ⟨_, (UniformizerFundamentalDomain v D).indicator fun x => e * w⁻¹ * θ x⁻¹, e, e0, b1, ⟨?_, ?_⟩, ⟨van _ b1 b2, fun g g' m => ?_⟩, b2, b4,
    fun θ' => ?_, fun a b c => (b6 a b c).2⟩
  · refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
    by_cases hx : x ∈ UniformizerFundamentalDomain v D
    · filter_upwards [h.oW.mem_nhds hx, (c.1.comp_continuous continuous_inv).eventually_eq x] with y a b
      rw [Set.indicator_of_mem a, Set.indicator_of_mem hx, show θ y⁻¹ = θ x⁻¹ from b]
    · filter_upwards [h.cW.isClosed.isOpen_compl.mem_nhds hx] with y a
      rw [Set.indicator_of_notMem a, Set.indicator_of_notMem hx]
  · exact HasCompactSupport.intro h.cW fun x hx => Set.indicator_of_notMem hx _
  · obtain ⟨m1, m2, m3, -⟩ := h.m m
    have : ∀ x, (UniformizerFundamentalDomain v D).indicator (fun x => e * w⁻¹ * θ x⁻¹) (x⁻¹ * g' * x) =
        if g' ∈ UniformizerFundamentalDomain v D then e * w⁻¹ * θ g'⁻¹ else 0 := fun x => by
      rw [Set.indicator_apply, show (x⁻¹ * g' * x)⁻¹ = x⁻¹ * g'⁻¹ * x by group, c.2]
      simp only [conj_mem_uniformizerFundamentalDomain_iff]
    rw [b5 g m1, OrbitalIntegralModUniformizer]
    simp only [this, m3, k _ _ m2, setIntegral_const, Complex.real_smul]
    have := h.vol μ'
    split_ifs
    · show _ = w * _
      have : w ≠ 0 := this
      field_simp
    · simp
  · rw [← mul_assoc, ← integral_const_mul, ← integral_indicator h.oW.measurableSet]
    congr 1; ext x; by_cases hx : x ∈ UniformizerFundamentalDomain v D <;> simp [hx, mul_assoc]
omit h in
theorem cen_ne (g : σ.Good) {c} (k : UniformizerActsBy σ c) : c ≠ 0 := fun z => by
  obtain ⟨y, y0⟩ := @exists_ne _ g.2.1 0
  have := congrArg (fun T => T y) ((map_mul σ.π _ _).symm.trans ((congrArg σ.π (inv_mul_cancel (uniformizerScalar₂ v n))).trans σ.π.map_one))
  rw [show σ.π (uniformizerScalar₂ v n) = _ from k, z] at this
  exact y0 (by simpa using this.symm)
theorem tr_pair (s : SC σ) {g} {f} (l : IsLocallyConstantCompactSupport₂ f) (t : ∀ x ∈ tsupport f, chr σ x = chr σ g ∧ Ell x) (i : ∫ x, f x ∂μ = 1) :
    trR μ σ f = chr σ g :=
  (((supercuspidalCoefficients_holds F v n μ h.hn).2 σ s).2.2.2.1 f l fun x k => (t x k).2).trans (int_loc i fun x k => (t x (subset_tsupport _ k)).1)
theorem rz {d} {r : Dˣ →* Mat d ℂ} (s : SC σ) (i : IsIrreducibleSmoothDivisionRep r) (j : JLs (fun g => (r g).trace) σ) {z} (c : UniformizerActsBy σ z) :
    mR r (zD v D) = z • 1 := by
  obtain ⟨a, a1, j⟩ := j
  obtain ⟨t, ht⟩ := end_scal (mR r) (by simp [schur i.2]) (mR r (zD v D)) fun g y => by
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]
    exact congrArg (fun x => mR r x y) (Units.ext (Algebra.commutes _ _))
  have e : mR r (zD v D) = t • 1 := LinearMap.ext ht
  have := h.cen s.2.1.1 (cls_tr i.1 a).1.continuous j c 1
  rw [mul_one, ← character_mR_eq_trace, Representation.character, e, map_one] at this
  have a0 : a ≠ 0 := fun e => by simp [e] at a1
  simp only [map_smul, LinearMap.trace_one, Module.finrank_fin_fun, trace_one, Fintype.card_fin, smul_eq_mul] at this
  rw [e, mul_right_cancel₀ (mul_ne_zero a0 (Nat.cast_ne_zero.2 i.2.1.ne')) (show t * _ = z * _ by linear_combination this)]
end one
variable {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → Pl F} {n : ℕ} {D : ι → Type}
  [∀ k, Ring (D k)] [∀ k, Algebra (Fv F (v k)) (D k)] [∀ k, FiniteDimensional (Fv F (v k)) (D k)]
  [∀ k, TopologicalSpace (D k)] [∀ k, IsModuleTopology (Fv F (v k)) (D k)] [∀ k, LG (GLv (Fin n) (v k))]
  (m : ∀ k, Measure (GLv (Fin n) (v k))) [∀ k, IsTwoSidedHaarMeasure (m k)] [∀ k, MeasurableSpace (D k)ˣ] [∀ k, LG (D k)ˣ]
  (m' : ∀ k, Measure (D k)ˣ) [∀ k, IsTwoSidedHaarMeasure (m' k)]
  {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (R : Representation ℂ (∀ k, (D k)ˣ) V)
def Hyp (f : ∀ k, GLv (Fin n) (v k) → ℂ) (f' : ∀ k, (D k)ˣ → ℂ) : Prop :=
  (∀ w, IsLocallyConstantCompactSupport₂ (f w) ∧ IsLocallyConstantCompactSupport₂ (f' w) ∧ AreMatchingFunctions (v := v w) (m w) (m' w) (f w) (f' w)) ∧
  (∃ w, (∀ g, f w g ≠ 0 → Ell g) ∧ ∀ g, f' w g ≠ 0 → IsEllipticRegularDivision (v w) n g) ∧ ∃ w, CuspLoc (f w)
def ProductCharacterIntegral (f' : ∀ k, (D k)ˣ → ℂ) : ℂ := ∫ b, (∏ w, f' w (b w)) * R.character b ∂Measure.pi m'
def IsLocalJacquetLanglandsPair (k : ι) {d} (r : (D k)ˣ →* Mat d ℂ) (σ : Rp (GLv (Fin n) (v k))) : Prop :=
  SC σ ∧ IsIrreducibleSmoothDivisionRep r ∧ JLs (fun g => (r g).trace) σ ∧ ∃ c, UniformizerActsBy σ c ∧ R (Pi.mulSingle k (zD (v k) (D k))) = c • 1
theorem inv_sc {G : Type} [Group G] (ρ : Representation ℂ G V) {x} {a : ℂˣ} (e : ρ x = (a : ℂ) • 1) :
    ρ x⁻¹ = ((a⁻¹ : ℂˣ) : ℂ) • 1 := by
  have := show ρ x * ρ x⁻¹ = 1 by rw [← map_mul, mul_inv_cancel, map_one]
  rw [e, smul_mul_assoc, one_mul] at this
  rw [← this, smul_smul, a.inv_mul, one_smul]
def NN (k : ι) {d} (r : (D k)ˣ →* Mat d ℂ) : Subgroup (D k)ˣ where
  carrier := {x | ∃ c : ℂˣ, mR r x = (c : ℂ) • 1 ∧ FactorRepresentation₂ R k x = (c : ℂ) • 1}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := fun ⟨a, e, f⟩ ⟨b, e', f'⟩ => ⟨a * b, by simp [e, e', f, f', smul_smul, mul_comm]⟩
  inv_mem' := fun ⟨a, e, f⟩ => ⟨a⁻¹, inv_sc _ e, inv_sc _ f⟩
instance (k : ι) {d} (r : (D k)ˣ →* Mat d ℂ) : (NN R k r).Normal := ⟨fun x ⟨c, e, f⟩ g => ⟨c, by
  rw [map_mul, map_mul, e]; simp [← map_mul], by rw [map_mul, map_mul, f]; simp [← map_mul]⟩⟩
theorem NN_sc (k : ι) {d} (r : (D k)ˣ →* Mat d ℂ) : ActsBySameScalars (NN R k r) (mR r) (FactorRepresentation₂ R k) := fun _ ⟨c, h⟩ => ⟨c, h⟩
variable {R} {k : ι} {d : ℕ} {r : (D k)ˣ →* Mat d ℂ} {σ : Rp (GLv (Fin n) (v k))}
theorem eval {f' : ∀ k, (D k)ˣ → ℂ} {b : ∀ k, (D k)ˣ} (i : ∀ w, w ≠ k → ∫ x, f' w x ∂m' w = 1)
    (s : ∀ w, w ≠ k → ∀ x, f' w x ≠ 0 → R (Pi.mulSingle w (x * (b w)⁻¹)) = 1) :
    ProductCharacterIntegral m' R f' = ∫ g, f' k g * R.character (update b k g) ∂m' k := by
  have : ∀ x : ∀ k, (D k)ˣ, (∏ w, f' w (x w)) * R.character x =
      ∏ w, update f' k (fun g => f' k g * R.character (update b k g)) w (x w) := fun x => by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k), ← Finset.prod_erase_mul _ _ (Finset.mem_univ k), update_self,
      Finset.prod_congr rfl (f := fun w => update f' k _ w (x w)) (g := fun w => f' w (x w)) fun w hw => by
        rw [update_of_ne (Finset.ne_of_mem_erase hw)], mul_assoc]
    by_cases z : ∏ w ∈ Finset.univ.erase k, f' w (x w) = 0
    · rw [z, zero_mul, zero_mul]
    have := pi_ind (P := fun y => R y = 1) R.map_one (fun a b p q => by rw [map_mul, p, q, mul_one])
      (x * (update b k (x k))⁻¹) fun w => by
        by_cases e : w = k
        · subst e; simp
        · simpa [e] using s w e _ (Finset.prod_ne_zero_iff.1 z w (by simp [e]))
    conv_lhs => rw [← inv_mul_cancel_right x (update b k (x k)), Representation.character, map_mul, this, one_mul]
    simp [Representation.character]
  simp only [ProductCharacterIntegral, this]
  rw [integral_fintype_prod_eq_prod, Finset.prod_eq_single k (fun w _ e => by rw [update_of_ne e, i w e]) (by simp),
    update_self]
variable (h : ∀ k, DivisionAlgebraHypotheses (v k) n (D k)) (o : ∀ᶠ x in 𝓝 1, R x = 1)
include o
theorem o1 (k : ι) : ∀ᶠ x in 𝓝 1, R (Pi.mulSingle k x) = 1 :=
  ((continuous_mulSingle (A := fun k => (D k)ˣ) k).tendsto' 1 1 (by simp)).eventually o
theorem lcW : IsLocallyConstant (IntertwinerSpaceRepresentation R k r).character := lc_left
  ((((continuous_id.update k (continuous_const (y := 1))).tendsto' 1 1 (by simp)).eventually o).mono fun x e y => by
    have : IntertwinerSpaceRepresentation R k r x = 1 := LinearMap.ext fun φ => Subtype.ext (LinearMap.ext fun z => by
      rw [RW_ap, show R (kl k x) = 1 from e]; rfl)
    simp only [Representation.character, map_mul, this, one_mul])
include h
theorem mean (l : IsLocalJacquetLanglandsPair R k r σ) : ∃ Λ : ((D k)ˣ → ℂ) →ₗ[ℂ] ℂ, Mean (NN R k r) Λ ∧ ∀ b, (IntertwinerSpaceRepresentation R k r).character b =
    ((m' k).real (UniformizerFundamentalDomain (v k) (D k)) : ℂ)⁻¹ * ∫ x in UniformizerFundamentalDomain (v k) (D k), (r x⁻¹).trace * R.character (update b k x) ∂m' k := by
  obtain ⟨Λ, a, b⟩ := (h k).mean (m' k)
  obtain ⟨s, i, j, c, c1, c2⟩ := l
  have M := b (NN R k r) (by
    filter_upwards [o1 o k, i.1.mem_nhds r.map_one] with x p q
    exact ⟨1, by simp [mR, show r x = 1 from q], by simpa [FactorRepresentation₂] using p⟩) ⟨Units.mk0 c (cen_ne s.2.1 c1), rz (h k) s i j c1, c2⟩
  refine ⟨Λ, M, fun b => (char_W (N := update (fun _ => ⊤) k (NN R k r)) (Λ := update (fun _ => 0) k Λ)
    (by simpa using M) (by simpa using NN_sc R k r) b).trans ?_⟩
  rw [update_self]
  refine a _ (((cls_tr i.1 1).1.continuous.comp continuous_inv).congr (fun x => one_mul _) |>.mul ?_)
  exact (lc_left (f := R.character) (o.mono fun x e y => by
    simp only [Representation.character, map_mul, e, one_mul])).continuous.comp (continuous_const.update k continuous_id)
theorem step [Nontrivial ι] (clozel_harris_taylor : MatchingFunctionsIntegralEq) (l : IsLocalJacquetLanglandsPair R k r σ) {a : ℂ} (j : ∀ g g', Match g g' → HasChar σ g (a * (r g').trace))
    (g : ∀ k, GLv (Fin n) (v k)) (b : ∀ k, (D k)ˣ) (hm : ∀ w, Match (g w) (b w)) (U : ∀ k, Set (GLv (Fin n) (v k)))
    (hU : ∀ w, U w ∈ 𝓝 (g w)) : ∃ f f' e, e ≠ 0 ∧ Hyp m m' f f' ∧ ProductCharacterIntegral m' R f' = e * (a * (IntertwinerSpaceRepresentation R k r).character b) ∧
      trR (m k) σ (f k) = e ∧ (∀ ρ' : Rp (GLv (Fin n) (v k)), ρ'.Good → opR (m k) ρ' (f k) ≠ 0 →
        ∀ z, UniformizerActsBy σ z → UniformizerActsBy ρ' z → IsIsomorphicRep σ ρ') ∧
      ∀ w, w ≠ k → (∀ x ∈ tsupport (f w), x ∈ U w ∧ Ell x) ∧ ∫ x, f w x ∂m w = 1 := by
  obtain ⟨f₀, f₀', e, e0, l1, l2, mt, cu, t, i, u⟩ := fw (m k) (m' k) (h k) l.1 (cls_tr l.2.1.1 a) j
  choose f f' p1 p2 p3 p4 p5 p6 p7 using fun w => (clozel_harris_taylor F (v w) n (D w) (h w).hn (h w).hu (h w).hc (h w).hf (m w) (m' w)).1
    _ _ (hm w) _ (hU w) {x | R (Pi.mulSingle w (x * (b w)⁻¹)) = 1}
    (((continuous_id.mul continuous_const).tendsto' _ 1 (by simp)).eventually (o1 o w))
  obtain ⟨w, wk⟩ := exists_ne k
  obtain ⟨Λ, -, q⟩ := mean m' h o l
  refine ⟨update f k f₀, update f' k f₀', e, e0, ⟨fun w => ?_, ⟨w, ?_⟩, k, by simpa⟩, ?_, by simpa, by simpa using u,
    fun w z => by rw [update_of_ne z]; exact ⟨p3 w, p6 w⟩⟩
  · by_cases z : w = k
    · subst z; simpa using ⟨l1, l2, mt⟩
    · simpa [z] using ⟨p1 w, p2 w, p5 w⟩
  · rw [update_of_ne wk, update_of_ne wk]
    exact ⟨fun x z => (p3 w x (subset_tsupport _ z)).2, fun x z => (p4 w x (subset_tsupport _ z)).2⟩
  · rw [eval (k := k) (b := b) m' (fun w z => by rw [update_of_ne z, p7]) fun w z x => by
      rw [update_of_ne z]; exact fun y => (p4 w x (subset_tsupport _ y)).1, update_self, i, q]
    simp only [mul_assoc, integral_const_mul]; ring
omit o in
theorem dense : Dense {b : ∀ k, (D k)ˣ | ∃ g : ∀ k, GLv (Fin n) (v k), ∀ w, Match (g w) (b w)} :=
  (dense_pi Set.univ fun k _ => (h k).dense).mono fun b hb => by
    choose g hg using fun w => (h w).ex (hb w trivial)
    exact ⟨g, hg⟩
theorem up_loc [Nontrivial ι] (clozel_harris_taylor : MatchingFunctionsIntegralEq) (l : IsLocalJacquetLanglandsPair R k r σ) (n0 : W R k r ≠ ⊥) : ∃ f f', Hyp m m' f f' ∧ ProductCharacterIntegral m' R f' ≠ 0 ∧
    ∀ ρ' : Rp (GLv (Fin n) (v k)), ρ'.Good → trR (m k) ρ' (f k) ≠ 0 → (∀ z, UniformizerActsBy σ z → UniformizerActsBy ρ' z) → IsIsomorphicRep σ ρ' := by
  obtain ⟨a, a1, j⟩ := l.2.2.1
  obtain ⟨b, b0, g, hg⟩ := (dense h).inter_open_nonempty {b | (IntertwinerSpaceRepresentation R k r).character b ≠ 0}
    (lcW (r := r) o {0}ᶜ) ⟨1, by
      show _ ≠ _
      rw [Representation.char_one, Nat.cast_ne_zero, Ne, Submodule.finrank_eq_zero]; exact n0⟩
  obtain ⟨f, f', e, e0, p, q, -, u, -⟩ := step m m' h o clozel_harris_taylor l j g b hg _ fun _ => univ_mem
  obtain ⟨c, c1, -⟩ := l.2.2.2
  exact ⟨f, f', p, q ▸ mul_ne_zero e0 (mul_ne_zero (fun e => by simp [e] at a1) b0), fun ρ G t z =>
    u ρ G (fun y => t (by rw [trR, y, SmoothConvolutionOperator.finiteRankTrace_zero])) c c1 (z c c1)⟩
theorem key [Nontrivial ι] (clozel_harris_taylor : MatchingFunctionsIntegralEq) {d : ι → ℕ} {r : ∀ k, (D k)ˣ →* Mat (d k) ℂ} {σ : ∀ k, Rp (GLv (Fin n) (v k))}
    (l : ∀ k, IsLocalJacquetLanglandsPair R k (r k) (σ k)) (ID : ∀ f f', Hyp m m' f f' → ProductCharacterIntegral m' R f' = ∏ w, trR (m w) (σ w) (f w)) (k : ι) :
    W R k (r k) ≠ ⊥ ∧ (∀ p : Module.End ℂ V, (∀ b, p * R b = R b * p) → ∃ c : ℂ, ∀ φ ∈ W R k (r k), p ∘ₗ φ = c • φ) ∧
    ∀ u, u ≠ k → ∃ ψ ∈ W R u (r u), ψ ≠ 0 ∧ ∀ y, ∃ φ ∈ W R k (r k), ∃ y', ψ y = φ y' := by
  choose a a1 j using fun k => (l k).2.2.1
  choose Λ M _ using fun k => mean m' h o (l k)
  have a0 : a k ≠ 0 := fun e => by simpa [e] using a1 k
  have ha : ‖(a k)⁻¹ * ∏ u ∈ Finset.univ.erase k, a u‖ = 1 := by simp [a1]
  have e : ∀ b, (IntertwinerSpaceRepresentation R k (r k)).character b = ((a k)⁻¹ * ∏ u ∈ Finset.univ.erase k, a u) *
      ∏ u, if u = k then 1 else (r u (b u)).trace := by
    refine congrFun (Continuous.ext_on (dense h) (lcW o).continuous (continuous_const.mul
      (continuous_finset_prod _ fun u _ => ?_)) fun b ⟨g, hg⟩ => ?_)
    · split_ifs
      · exact continuous_const
      · exact ((cls_tr (l u).2.1.1 1).1.continuous.congr fun x => one_mul _).comp (continuous_apply u)
    have S := fun w => ((supercuspidalCoefficients_holds F _ n (m w) (h w).hn).2 _ (l w).1).2.2.1 _ ((h w).m (hg w)).1
    obtain ⟨f, f', e, e0, p, q, t, -, s⟩ := step m m' h o clozel_harris_taylor (l k) (j k) g b hg _ fun w => (S w).2.2
    rw [ID f f' p, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k), t, mul_right_inj' e0,
      Finset.prod_congr rfl (g := fun w => a w * (r w (b w)).trace) fun w hw => by
        have z := Finset.ne_of_mem_erase hw
        rw [tr_pair (m w) (h w) (l w).1 (p.1 w).1 (s w z).1 (s w z).2]
        exact ((S w).2.1 _ (j w _ _ (hg w))).symm, Finset.prod_mul_distrib] at q
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), if_pos rfl, one_mul, Finset.prod_congr rfl
      (g := fun w => (r w (b w)).trace) fun w hw => if_neg (Finset.ne_of_mem_erase hw), mul_assoc, q, inv_mul_cancel_left₀ a0]
  have s := fun k => NN_sc R k (r k)
  have i := fun k => (l k).2.1.2
  exact ⟨key_ne M s i ha e, fun p hp => key_scal M s i ha e hp, fun u hu => key_loc M s i ha e hu⟩
omit o in
include m in
theorem isLocalJacquetLanglandsPair_and_central_eq (s : SC σ) (i : IsIrreducibleSmoothDivisionRep r) (j : JLs (fun g => (r g).trace) σ) {c : ℂ}
    (hc : R (Pi.mulSingle k (zD (v k) (D k))) = c • 1) (n0 : W R k r ≠ ⊥) : IsLocalJacquetLanglandsPair R k r σ ∧ ∀ z, UniformizerActsBy σ z → z = c := by
  have : ∀ z, UniformizerActsBy σ z → z = c := fun z hz => by
    obtain ⟨φ, p, φ0⟩ := (Submodule.ne_bot_iff _).1 n0
    obtain ⟨y, y0⟩ := DFunLike.ne_iff.1 φ0
    have := mem_W.1 p (zD (v k) (D k)) y
    rw [← matrixRep_apply, rz (h k) s i j hz, hc] at this
    exact smul_left_injective ℂ y0 (by simpa using this)
  obtain ⟨z, -, hz⟩ := ((supercuspidalCoefficients_holds F _ n (m k) (h k).hn).2 σ s).1
  exact ⟨⟨s, i, j, z, hz, this z hz ▸ hc⟩, this⟩
end SimpleTraceFormula.GlobalJacquetLanglandsLemmas
end
end
