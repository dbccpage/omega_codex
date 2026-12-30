import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.FiniteFunctions
import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.NonzeroSection
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryWhittaker.FlathHypotheses
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.WhittakerCoefficients
import Gln.Functoriality.SmallRank.LFunctions.UnitaryUnfolding.SiegelSetsEmbedding
section
open NumberField Matrix MeasureTheory Filter Topology Set BoundedContinuousFunction
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.ZetaIntegralNonvanishing₂
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct eC jG tG jG_tG_eq_self)
theorem van_poly {Y X κ : Type} [Fintype κ] [MeasurableSpace Y] {μ : Measure Y} {a : Y → ℂ} (ha : Integrable a μ)
    (e : Y → X) (Q : StarSubalgebra ℂ (X → ℂ)) {θ : X → κ → ℂ} (hθ : ∀ i, (θ · i) ∈ Q) {C : ℝ} (hC : ∀ x, ‖θ x‖ ≤ C)
    (hm : Measurable fun y => θ (e y)) (h : ∀ c ∈ Q, ∫ y, a y * c (e y) ∂μ = 0) :
    E5.Van (MeasurableSpace.comap (fun y => θ (e y)) inferInstance) μ a := by
  let B := Metric.closedBall (0 : κ → ℂ) C
  have : CompactSpace B := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have : PolishSpace B := Metric.isClosed_closedBall.polishSpace
  let θ' : X → B := fun x => ⟨θ x, mem_closedBall_zero_iff.2 (hC x)⟩
  let g : κ → B →ᵇ ℂ := fun i => mkOfCompact ⟨fun b => b.1 i, (continuous_apply i).comp continuous_subtype_val⟩
  have := E5.refine (𝒜 := ⊥) bot_le ha (θ := fun y => θ' (e y)) hm.subtype_mk (A := StarAlgebra.adjoin ℂ (range g))
    (fun b b' hb => by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 (fun e => hb (Subtype.ext e) : b.1 ≠ b'.1)
      exact ⟨_, ⟨_, ⟨g i, StarAlgebra.subset_adjoin _ _ ⟨i, rfl⟩, rfl⟩, rfl⟩, hi⟩) fun f hf E hE => by
      have m : (fun x => f (θ' x)) ∈ Q := by
        induction hf using StarAlgebra.adjoin_induction with
        | mem f hf => obtain ⟨i, rfl⟩ := hf; exact hθ i
        | algebraMap r => exact algebraMap_mem Q r
        | add f f' _ _ a b => exact add_mem a b
        | mul f f' _ _ a b => exact mul_mem a b
        | star f _ a => exact star_mem a
      rcases MeasurableSpace.measurableSet_bot_iff.1 hE with rfl | rfl
      · simp
      · rw [Measure.restrict_univ]; exact h _ m
  rintro _ ⟨S, hS, rfl⟩
  exact this _ ((le_sup_right : MeasurableSpace.comap _ _ ≤ _) _ ⟨_, measurable_subtype_coe hS, rfl⟩)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n}
  {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} {du : Bool} {f : AdelicUnitaryNN E n → ℂ} {φ : AdelicOddUnitary E n → ℂ}
instance fcU {ι : Type} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι (AdeleRingProduct E)} : FirstCountableTopology (UG S) :=
  TopologicalSpace.SecondCountableTopology.to_firstCountableTopology _
theorem W_cont (hc : Continuous φ) : Continuous (UnitaryLift.Wφ ψ m φ) :=
  ConstantTermBlocks.SymplecticTransfer.IsQ.cont m.q ((hc.comp ((continuous_subtype_val.comp continuous_snd).mul continuous_fst)).mul
    (FlathDecomposition.chi_cont.comp (continuous_subtype_val.comp continuous_snd)))
theorem W_left (me : StMeas (unitaryDatumG E n)) (hf : ∀ γ ∈ ΓG E n, ∀ g, φ (γ * g) = φ g) {a : AdelicOddUnitary E n}
    (ha : a ∈ OddUnitaryBorelRadical n (AdeleRingProduct E)) (g : AdelicOddUnitary E n) : UnitaryLift.Wφ ψ m φ (a * g) = (ψ.χ (UnitaryLift.whittakerArgument a))⁻¹ * UnitaryLift.Wφ ψ m φ g := by
  have := m.q.1
  have : m.ν.IsMulRightInvariant := (me.2.2.2.2 (wG (wtB n)) (fun i => (unitaryDatumG E n).neg i) fun i j h => h).2 m.ν m.q.1
  have := WhittakerL2Bounds.setIntegral_fundamentalDomain_mul_right m.q.2.1 (f := fun u : OddUnitaryBorelRadical n (AdeleRingProduct E) => φ (u.1 * g) * ψ.χ (UnitaryLift.whittakerArgument u.1)) (fun γ h u => by
    have h' : γ.1 ∈ ΓG E n := h
    simp only [Subgroup.coe_mul, mul_assoc, hf _ h', FlathDecomposition.chi_mul γ.2 u.2, FlathDecomposition.chi_rat h', one_mul]) ⟨a, ha⟩
  rw [UnitaryLift.Wφ, UnitaryLift.Wφ, ← this, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [Subgroup.coe_mul, mul_assoc, FlathDecomposition.chi_mul u.2 ha]
  have : ψ.χ (UnitaryLift.whittakerArgument a) ≠ 0 := ψ.ps.ne _
  field_simp
theorem continuous_sectionWhittakerValue (hc : Continuous f) : Continuous (SectionWhittakerValue₂ ψ f) := by
  rw [funext (UnfoldingPlaceByPlace.sectionWhittakerValue_eq_integral ψ f)]
  exact ConstantTermBlocks.SymplecticTransfer.IsQ.cont (LocalHarmonicAnalysis.StrongMultiplicityOne₂.qV 1) ((hc.comp ((continuous_adelicSiegelLevi₂.comp (continuous_subtype_val.comp
    (continuous_subtype_val.comp continuous_snd))).mul continuous_fst)).mul
    (Complex.continuous_conj.comp (ψ.ps.cont.comp (LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA_cont.comp (continuous_subtype_val.comp continuous_snd)))))
theorem absDet_eq_one_of_unitriangular₂ {u : GL (Fin n) (AdeleRingProduct E)} (hu : UniT u) : adL (tG u) = 1 := by
  have : AutomorphicRepresentationsGL.adelicDet (tG u) = 1 := Prod.ext (Prod.ext (funext fun w => Units.ext (hu.map _).det)
    (funext fun w => Units.ext (hu.map _).det)) (Units.ext (hu.map _).det)
  rw [adL, this, AutomorphicRepresentationsGL.ideleNorm_one₂]
theorem N_dec {ν : AdelicUnitaryNN E n} (hν : ν ∈ EvenUnitaryBorelRadical n (AdeleRingProduct E)) : ∃ u b, UniT u ∧ ν = mA (tG u) * UnitaryLift.nH b := by
  obtain ⟨u, b, hu, rfl⟩ := mem_evenUnitaryBorelRadical_iff.1 hν
  exact ⟨u, b, hu, by rw [mA, MonoidHom.comp_apply, jG_tG_eq_self]⟩
theorem hH_mul_left_of_mem_NH (hs : SiegelHeightProperties E n) {ν : AdelicUnitaryNN E n} (hν : ν ∈ EvenUnitaryBorelRadical n (AdeleRingProduct E)) (x) : hH (ν * x) = hH x := by
  obtain ⟨u, b, hu, rfl⟩ := N_dec hν
  rw [hs.2.2.2.1 _ _ (UnitaryWhittaker.mem_siegelRadical_iff₂.2 ⟨b, rfl⟩), absDet_eq_one_of_unitriangular₂ hu, one_mul]
theorem whittaker_mul_left_of_mem_NH (hf : Sec π du f) {ν : AdelicUnitaryNN E n} (hν : ν ∈ EvenUnitaryBorelRadical n (AdeleRingProduct E)) (x) :
    SectionWhittakerValue₂ ψ f (ν * x) = ψ.χ (UnitaryLift.whittakerArgument (emb ν)) * SectionWhittakerValue₂ ψ f x := by
  obtain ⟨u, b, hu, rfl⟩ := N_dec hν
  have e1 : SectionWhittakerValue₂ ψ f (UnitaryLift.nH b * x) = SectionWhittakerValue₂ ψ f x := by
    simp only [UnfoldingPlaceByPlace.sectionWhittakerValue_eq_integral]
    congr 1; funext v
    rw [← hf.2.2.1 _ (Hh.mA_conj_mem_UH v.1.1 (UnitaryWhittaker.mem_siegelRadical_iff₂.2 ⟨b, rfl⟩)) (mA v.1.1 * x)]
    congr 2; group
  let v : AutomorphicRepresentationsGL.G1 E (Fin n) := ⟨tG u, AutomorphicRepresentationsGL.mem_normOneSubgroup.2 (absDet_eq_one_of_unitriangular₂ hu)⟩
  have jv : LocalHarmonicAnalysis.StrongMultiplicityOne₂.jH v = u := jG_tG_eq_self u
  have hv : v ∈ LocalHarmonicAnalysis.StrongMultiplicityOne₂.AdelicColumnRadical n E 1 := LocalHarmonicAnalysis.StrongMultiplicityOne₂.mem_adelicColumnRadical.2 (by
    rw [jv]; intro i j h
    rw [hu i j (by rcases h with h | h <;> (rw [Fin.le_def]; omega)), one_apply]; simp [eq_comm])
  have := RankinSelbergTheory.C2.W_V ψ.ps (RankinSelbergTheory.C2.pa_of_au (Φ := fun a => f (mA a * (UnitaryLift.nH b * x)))
    ⟨hf.1.comp (continuous_adelicSiegelLevi₂.mul continuous_const), fun γ g => by simp only [map_mul, mul_assoc, UnfoldingPlaceByPlace.sec_rat hf]⟩) hv 1
  rw [← e1, show mA (tG u) = UnitaryLift.mH u by rw [mA, MonoidHom.comp_apply, jG_tG_eq_self], whittakerArg_emb_siegelLevi_mul_unipotent, SectionWhittakerValue₂, SectionWhittakerValue₂,
    show supA u.val = LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA v by rw [LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA, jv], ← this]
  simp only [RankinSelbergTheory.PartialWhittakerCoefficient, mul_one, map_mul, mul_assoc]
  rw [show mA v.1 = UnitaryLift.mH u by rw [mA, MonoidHom.comp_apply, jG_tG_eq_self]]
def QP' (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) : StarSubalgebra ℂ (AdelicUnitaryNN E n → ℂ) where
  carrier := {c | Continuous c ∧ AutomorphicRepresentationsGL.IsRightTranslationFinite (AdelicMaximalCompactH E n : Set (AdelicUnitaryNN E n)) c ∧ ∀ a, ∀ u ∈ SiegelUnipotentRadical n (AdeleRingProduct E), ∀ x, c (mA a * u * x) = c x}
  mul_mem' a b := ⟨a.1.mul b.1, finite_under_mul a.2.1 b.2.1, fun t u hu x => by simp only [Pi.mul_apply, a.2.2 t u hu, b.2.2 t u hu]⟩
  add_mem' a b := ⟨a.1.add b.1, UnfoldingPlaceByPlace.finU_add a.2.1 b.2.1, fun t u hu x => by
    simp only [Pi.add_apply, a.2.2 t u hu, b.2.2 t u hu]⟩
  algebraMap_mem' r := ⟨continuous_const, finite_under_of_right_invariant fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  star_mem' a := ⟨a.1.star, finite_under_star a.2.1, fun t u hu x => by simp only [Pi.star_apply, a.2.2 t u hu]⟩
theorem sec_mul (hf : Sec π du f) {c} (hc : c ∈ QP' E n) : Sec π du (c * f) ∧ ∀ x, SectionWhittakerValue₂ ψ (c * f) x = c x * SectionWhittakerValue₂ ψ f x := by
  have cm : ∀ a x, c (mA a * x) = c x := fun a x => by simpa using hc.2.2 a 1 (one_mem _) x
  refine ⟨⟨hc.1.mul hf.1, finite_under_mul hc.2.1 hf.2.1, fun u hu x => ?_, fun x => ?_⟩, fun x => ?_⟩
  · have := hc.2.2 1 u hu x
    rw [map_one, one_mul] at this
    simp only [Pi.mul_apply, this, hf.2.2.1 u hu]
  · obtain ⟨φ, h1, h2⟩ := hf.2.2.2 x
    exact ⟨c x • φ, Submodule.smul_mem _ _ h1, fun a => by simp only [Pi.mul_apply, cm, h2, Pi.smul_apply, smul_eq_mul]; ring⟩
  · simp only [UnfoldingPlaceByPlace.sectionWhittakerValue_eq_integral, Pi.mul_apply, cm, mul_assoc, integral_const_mul]
variable (c : EvenUnitaryGroup n (RC E))
def TT (x : AdelicUnitaryNN E n) (i : Option (Fin n × Fin n) × AutomorphicRepresentationsGL.CP E) : ℂ := i.1.elim (T1 c (unitaryToComplexPlaces x)) (T2 c (unitaryToComplexPlaces x)) i.2
theorem TT_P (a : LA E n) {u} (hu : u ∈ SiegelUnipotentRadical n (AdeleRingProduct E)) (x) : TT c (mA a * u * x) = TT c x := by
  obtain ⟨b, rfl⟩ := UnitaryWhittaker.mem_siegelRadical_iff₂.1 hu
  unfold TT
  rw [map_mul, map_mul, mA, MonoidHom.comp_apply, unitaryToComplexPlaces, mapEvenUnitary_siegelLevi, mapEvenUnitary_siegelUnipotent, (T_P c _ _ _).1, (T_P c _ _ _).2]
theorem TT_mem (i) : (TT c · i) ∈ QP' E n := by
  obtain ⟨_ | p, w⟩ := i
  · exact ⟨(continuous_apply w).comp (QR_T1 c).1, (QR_T1 c).2 w, fun a u hu x => congrFun (TT_P c a hu x) _⟩
  · exact ⟨(continuous_apply w).comp (QR_T2 c p).1, (QR_T2 c p).2 w, fun a u hu x => congrFun (TT_P c a hu x) _⟩
theorem TT_cont : Continuous (TT c) := continuous_pi fun i => (TT_mem c i).1
theorem TT_bd (hK : IsCompact (AdelicMaximalCompactH E n : Set (AdelicUnitaryNN E n))) (hs : SiegelHeightProperties E n) : ∃ C, ∀ x, ‖TT c x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (TT_cont c).continuousOn
  refine ⟨C, fun x => ?_⟩
  obtain ⟨a, u, hu, k, hk, rfl⟩ := hs.2.2.1 x
  rw [TT_P c a hu]; exact hC k hk
end UnitaryWhittaker.ZetaIntegralNonvanishing₂
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
open SymplecticTransfer UnitaryLift ZetaIntegralNonvanishing₂
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct)
namespace ZetaIntegralNonvanishing₂
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {ψ : UnramifiedTraceCharacter E} {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} {du : Bool}
instance : SecondCountableTopology (ArchimedeanPartUnitaryNN E n) := TopologicalSpace.Subtype.secondCountableTopology _
instance : BorelSpace (ArchimedeanPartUnitaryNN E n) := borelSpace_subgroup _
instance : (haarAny (ArchimedeanPartUnitaryNN E n)).IsHaarMeasure := haarAny_haar
theorem sigmaFinite_of_isHaarMeasure₂ {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [μ.IsHaarMeasure] : SigmaFinite μ :=
  inferInstance
instance : SigmaFinite (haarAny (ArchimedeanPartUnitaryNN E n)) := sigmaFinite_of_isHaarMeasure₂ _
theorem sFinite_of_sigmaFinite {H : Type} [MeasurableSpace H] (μ : Measure H) [SigmaFinite μ] : SFinite μ := inferInstance
instance : SFinite (haarAny (ArchimedeanPartUnitaryNN E n)) := sFinite_of_sigmaFinite _
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem core (hK : IsCompact (AdelicMaximalCompactH E n : Set (AdelicUnitaryNN E n))) (hs : SiegelHeightProperties E n) (βc : Continuous (βI E n)) (l : Measure (UnitaryLift.AdelicOddUnitary E n))
    [l.IsHaarMeasure] {W : UnitaryLift.AdelicOddUnitary E n → ℂ} (Wc : Continuous W)
    (WN : ∀ a ∈ OddUnitaryBorelRadical n (AdeleRingProduct E), ∀ g, W (a * g) = (ψ.χ (UnitaryLift.whittakerArgument a))⁻¹ * W g) {f : AdelicUnitaryNN E n → ℂ} (hf : Sec π du f) {x0 : AdelicUnitaryNN E n}
    (r0 : unitaryToComplexPlaces x0 = 1) {y0 : ArchimedeanPartUnitaryNN E n} (β0 : βI E n y0 ≠ 0) (F0 : SectionWhittakerValue₂ ψ f (y0.1 * x0) ≠ 0) (s : ℂ)
    (hi : ∀ x, Integrable (zI (fun g => W (g * x)) (fun y => SectionWhittakerValue₂ ψ f (y * x0)) s) (haarAny _))
    (hz : ∀ x f', Sec π du f' → ArchimedeanZetaIntegral₂ (fun g => W (g * x)) (fun y => SectionWhittakerValue₂ ψ f' (y * x0)) s = 0) (x : UnitaryLift.AdelicOddUnitary E n) : W x = 0 := by
  have : SigmaFinite l := sigmaFinite_of_isHaarMeasure₂ l
  obtain ⟨c, hc⟩ : ∃ c : EvenUnitaryGroup n (RC E), unitaryToComplexPlaces y0.1 * c = wH n _ := ⟨(unitaryToComplexPlaces y0.1)⁻¹ * wH n _, by group⟩
  have jc : Continuous (archimedeanEmbeddingG : GG n (RC E) → _) := continuous_unitaryArchimedeanEmbedding _ SG_mul_self₂
  have jc' : Continuous (archimedeanEmbeddingH : EvenUnitaryGroup n (RC E) → _) := continuous_unitaryArchimedeanEmbedding _ SH_mul_self
  let ι : ArchimedeanPartUnitaryNN E n → EvenUnitaryGroup n (RC E) := fun y => unitaryToComplexPlaces y.1 * c
  have ιc : Continuous ι := (continuous_rH.comp continuous_subtype_val).mul continuous_const
  let Φ : EvenUnitaryGroup n (RC E) → ℂ := fun h => (hH (archimedeanEmbeddingH (h * c⁻¹)) : ℂ) ^ s * SectionWhittakerValue₂ ψ f (archimedeanEmbeddingH (h * c⁻¹) * x0)
  have c1 : Continuous fun h : EvenUnitaryGroup n (RC E) => archimedeanEmbeddingH (h * c⁻¹) := jc'.comp (continuous_mul_const _)
  have Φc : Continuous Φ := ((Complex.continuous_ofReal.comp (hs.1.comp c1)).cpow continuous_const fun h =>
    Complex.ofReal_mem_slitPlane.2 (hs.2.1 _)).mul ((continuous_sectionWhittakerValue hf.1).comp (c1.mul continuous_const))
  have Φι : ∀ y, Φ (ι y) = (hH y.1 : ℂ) ^ s * SectionWhittakerValue₂ ψ f (y.1 * x0) := fun y => by
    simp only [Φ, ι, mul_inv_cancel_right, archimedeanEmbeddingH_retraction y.2]
  have βc' : Continuous fun y => (βI E n y : ℝ) := NNReal.continuous_coe.comp βc
  let a : ArchimedeanPartUnitaryNN E n → ℂ := fun y => (βI E n y : ℝ) * Φ (ι y)
  let b : ArchimedeanPartUnitaryNN E n × UnitaryLift.AdelicOddUnitary E n → ℂ := fun z => a z.1 * W (archimedeanEmbeddingG (emb (ι z.1)) * z.2)
  have bc : Continuous b := (((Complex.continuous_ofReal.comp βc').mul (Φc.comp ιc)).comp continuous_fst).mul
    (Wc.comp ((jc.comp (UnitaryLift.emb_cont.comp (ιc.comp continuous_fst))).mul continuous_snd))
  have be : ∀ x y, b (y, x) = zI (fun g => W (g * (archimedeanEmbeddingG (emb c) * x))) (fun y => SectionWhittakerValue₂ ψ f (y * x0)) s y := fun x y => by
    simp only [b, a, zI, Φι]
    simp only [ι, map_mul, ← emb_archimedeanEmbeddingH, archimedeanEmbeddingH_retraction y.2, mul_assoc]; ring
  have bi : ∀ x, Integrable (fun y => b (y, x)) (haarAny _) := fun x => by simp only [be]; exact hi _
  obtain ⟨ρ, ρm, ρ0, hA⟩ := weight (l := l) bc.measurable bi
  let D : FlagInductionData (chr ψ) n (haarAny (ArchimedeanPartUnitaryNN E n)) l :=
    { ι := ι, ιc := ιc, y0 := y0, ι0 := hc, j := archimedeanEmbeddingG, jc := jc, W := W, Wc := Wc
      WhittakerUnipotentEquivariant := fun ν hν g => by rw [WN (archimedeanEmbeddingG ν) (jU_mem_radU _ hν)]; exact congrArg (fun t => (ψ.χ t)⁻¹ * W g) (argN_archimedeanEmbeddingG ν)
      a := a, ρ := ρ, ρm := ρm, ρ0 := ρ0, int := hA }
  have θm : Measurable fun y : ArchimedeanPartUnitaryNN E n => TT c (y.1 * x0) :=
    ((TT_cont c).comp (continuous_subtype_val.mul continuous_const)).measurable
  have θi : ∀ i, Measurable[MeasurableSpace.comap (fun y : ArchimedeanPartUnitaryNN E n => TT c (y.1 * x0)) inferInstance]
      fun y : ArchimedeanPartUnitaryNN E n => TT c y.1 i := fun i => by
    have := (measurable_pi_apply i).comp (comap_measurable fun y : ArchimedeanPartUnitaryNN E n => TT c (y.1 * x0))
    convert this using 2 with y
    simp only [Function.comp, TT, map_mul, r0, mul_one]
  obtain ⟨C, hC⟩ := TT_bd c hK hs
  have top := D.top ⟨_, θm.comap_le⟩ (c := fun y => cT c (unitaryToComplexPlaces y.1)) ((comp_retraction_mem_continuousKFiniteSubring c).1.comp continuous_subtype_val)
    (fun y h => (IsUnit.of_mul_eq_one (Δ (unitaryToComplexPlaces y.1)) (funext fun w => inv_mul_cancel₀ (Δ_ne _ w))).mul h.star)
    (@measurable_pi_lambda _ _ _ (_) _ _ fun w => θi (none, w))
    (@measurable_pi_lambda _ _ _ (_) _ _ fun p => @measurable_pi_lambda _ _ _ (_) _ _ fun w => θi (some p, w))
    (VanishesOnProductOver.init _ hA fun x S hS => by
      have := van_poly (bi x) (fun y => y.1 * x0) (QP' E n) (TT_mem c) hC θm (fun c' hc' => by
        rw [← hz (archimedeanEmbeddingG (emb c) * x) _ (sec_mul (ψ := ψ) hf hc').1, ArchimedeanZetaIntegral₂]
        congr 1; funext y
        simp only [be, zI, (sec_mul hf hc').2]; ring) S hS
      exact (integral_const_mul (ρ x : ℂ) fun y => b (y, x)).trans (mul_eq_zero_of_right _ this))
  refine D.fin (D.zero top) βc' (fun y => NNReal.coe_nonneg _) Φc (fun ν hν h => ?_) (fun y => rfl) (by simpa using β0) ?_ x
  · have m : archimedeanEmbeddingH ν ∈ EvenUnitaryBorelRadical n (AdeleRingProduct E) := jU_mem_radU _ hν
    simp only [Φ, mul_assoc, map_mul archimedeanEmbeddingH ν, hH_mul_left_of_mem_NH hs m, whittaker_mul_left_of_mem_NH hf m, emb_archimedeanEmbeddingH, argN_archimedeanEmbeddingG, chr]; ring
  · rw [← hc]
    refine (Φι y0).trans_ne (mul_ne_zero ?_ F0)
    exact Complex.cpow_ne_zero_iff.2 (.inl (Complex.ofReal_ne_zero.2 (hs.2.1 _).ne'))
end ZetaIntegralNonvanishing₂
theorem tNonvan : ArchimedeanZetaNonvanishingAll := by
  intro hB E _ _ _ n ψ m hU hn pl sm hs hex hg hc σ π du hσ hgen descentField1 X
  obtain ⟨X0, hc⟩ := hc
  by_contra hne
  have hK := (hB.1 E _ _ (unitaryDatumH E n) hU).1
  have me := hB.2.2.2.1 E _ _ (unitaryDatumG E n) hU
  obtain ⟨WR, ⟨φ, hφ, h0, hh0, e⟩, W1⟩ := (sm σ hσ).2.2.2 hgen
  obtain ⟨φc, φΓ, -⟩ := hσ.1.1 hφ.1
  have oW : ∀ x, ArchimedeanWhittakerOccurs ψ m σ fun g => UnitaryLift.Wφ ψ m φ (g * x) := fun x =>
    ⟨rt x φ, ((sm σ hσ).1 φ φ 1 x hφ hφ).2.2.1, 1, one_mem _, fun g _ => by simp only [UnitaryLift.Wφ, rt, mul_one, mul_assoc]⟩
  obtain ⟨f, hf, f0⟩ := ex_sec hK hs π du
  obtain ⟨x1, hx1⟩ := Function.ne_iff.1 fun h => f0 (((hg.2.2 π descentField1 du).2.2.2 f hf).1 h)
  have oF : ∀ f', Sec π du f' → ArchimedeanSectionOccurs ψ π du fun y => SectionWhittakerValue₂ ψ f' (y * ((archimedeanEmbeddingH (unitaryToComplexPlaces x1))⁻¹ * x1)) := fun f' h =>
    ⟨f', h, _, fin_mem x1, fun _ _ => rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν : ArchimedeanUnipotentNN E n, βI E n (ν.1 * ⟨_, archimedeanEmbeddingH_mem (unitaryToComplexPlaces x1)⟩) ≠ 0 := by
    by_contra h
    push Not at h
    have := hex.2.2.2.2 ⟨_, archimedeanEmbeddingH_mem (unitaryToComplexPlaces x1)⟩
    simp [h] at this
  have := m.haar
  have s1 : X < ((max X X0 + 1 : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; linarith [le_max_left X X0]
  have s2 : X0 < ((max X X0 + 1 : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; linarith [le_max_right X X0]
  refine W1 ((e 1 (one_mem _)).trans (core hK hs hex.2.2.2.1 m.μ (W_cont φc) (fun a ha g => W_left me φΓ ha g) hf
    (x0 := (archimedeanEmbeddingH (unitaryToComplexPlaces x1))⁻¹ * x1) (by rw [map_mul, map_inv, rH_archimedeanEmbeddingH, inv_mul_cancel]) hν ?_ _
    (fun x => (hc σ π du _ _ hσ descentField1 (oW x) (oF f hf)).1 _ s2) (fun x f' h => ?_) _))
  · show SectionWhittakerValue₂ ψ f (ν.1.1 * archimedeanEmbeddingH (unitaryToComplexPlaces x1) * _) ≠ 0
    rw [mul_assoc, mul_inv_cancel_left, whittaker_mul_left_of_mem_NH hf (ν := ν.1.1) ν.2]
    exact mul_ne_zero (ψ.ps.ne _) hx1
  · by_contra h'
    exact hne ⟨_, _, _, oW x, oF f' h, s1, h'⟩
end UnitaryWhittaker
end
end
