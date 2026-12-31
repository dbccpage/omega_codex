import Gln.Functoriality.SmallRank.AutomorphicForms.SiegelEisenstein.Defs
import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.RapidDecay
import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.LocalEmbeddings
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryWhittaker.FlathHypotheses
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryWhittaker.FlathStatements
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.SmoothedVectors
open SymplecticTransfer UnitaryLift LocalHarmonicAnalysis.CuspFormDecay
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂ matL pF pI mL eC)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
  {S : Matrix ι ι (AdeleRingProduct E)}
theorem test_cs {α : UnitaryLift.UG S → ℂ} (h : α ∈ UnitaryTestFunctions S) : Continuous α ∧ HasCompactSupport α := by
  induction h using Submodule.span_induction with
  | mem _ h => exact ⟨UnitaryCuspidalDecay.IsGen.cont h, h.1⟩
  | zero => exact ⟨continuous_zero, HasCompactSupport.zero⟩
  | add _ _ _ _ a b => exact ⟨a.1.add b.1, a.2.add b.2⟩
  | smul c _ _ a => exact ⟨a.1.const_smul c, a.2.smul_left (f := fun _ => c)⟩
theorem contDiff_mL : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun q : (ι → ι → ArchimedeanCompletionProduct E) × (ι → ι → ArchimedeanCompletionProduct E) => mL q.1 q.2 := by
  have : (fun q : (ι → ι → ArchimedeanCompletionProduct E) × (ι → ι → ArchimedeanCompletionProduct E) => mL q.1 q.2) = fun q i j => ∑ l, q.1 i l * q.2 l j :=
    funext fun q => funext fun i => funext fun j => Matrix.mul_apply
  rw [this]
  refine contDiff_pi.2 fun i => contDiff_pi.2 fun j => ContDiff.sum fun l _ => ContDiff.mul ?_ ?_
  · exact contDiff_apply_apply ℝ (ArchimedeanCompletionProduct E) i l |>.comp contDiff_fst
  · exact contDiff_apply_apply ℝ (ArchimedeanCompletionProduct E) l j |>.comp contDiff_snd
theorem test_left (y : UnitaryLift.UG S) {α : UnitaryLift.UG S → ℂ} (h : α ∈ UnitaryTestFunctions S) : (fun z => α (y⁻¹ * z)) ∈ UnitaryTestFunctions S := by
  induction h using Submodule.span_induction with
  | mem α h =>
    obtain ⟨hs, a, b, ha, hb, e⟩ := h
    refine Submodule.subset_span ⟨hs.comp_homeomorph (Homeomorph.mulLeft y⁻¹),
      fun M => a (mL (matL (y⁻¹).1) M), fun B => b (pF (y⁻¹).1 * B), ?_,
      hb.comp_continuous (continuous_const.mul continuous_id), fun g => ?_⟩
    · exact ha.comp (contDiff_mL.comp (contDiff_const.prodMk contDiff_id))
    · show α (y⁻¹ * g) = _
      rw [e, Subgroup.coe_mul, LocalHarmonicAnalysis.FlathNumberField.archimedeanMatrix_mul₂, map_mul]
  | zero => exact zero_mem _
  | add _ _ _ _ a b => exact add_mem a b
  | smul c _ _ a => exact Submodule.smul_mem _ c a
theorem test_fin {α : UnitaryLift.UG S → ℂ} (h : α ∈ UnitaryTestFunctions S) : ∃ V ∈ 𝓝 (1 : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)), ∀ y : UnitaryLift.UG S, pI y.1 = 1 →
    pF y.1 ∈ V → ∀ z, α (y⁻¹ * z) = α z := by
  induction h using Submodule.span_induction with
  | mem α h => exact (UnitaryCuspidalDecay.ker_and_exists_nhds_left_invariant h).2
  | zero => exact ⟨Set.univ, univ_mem, fun _ _ _ _ => rfl⟩
  | add _ _ _ _ a b =>
    obtain ⟨V, hV, e⟩ := a
    obtain ⟨V', hV', e'⟩ := b
    exact ⟨V ∩ V', inter_mem hV hV', fun y h1 h2 z => by
      simp only [Pi.add_apply, e y h1 h2.1 z, e' y h1 h2.2 z]⟩
  | smul c _ _ a =>
    obtain ⟨V, hV, e⟩ := a
    exact ⟨V, hV, fun y h1 h2 z => by simp only [Pi.smul_apply, e y h1 h2 z]⟩
theorem exists_continuous_latticeCountLocalBound (u : UnitaryBorelDatum S) (hH : StHt E ι) (hMs : StMeas u) {μ : Measure (UnitaryLift.UG S)} [μ.IsHaarMeasure]
    [μ.IsMulRightInvariant] {D : Set (UnitaryLift.UG S)} (hD : IsFundamentalDomain (ΓU S) D μ) {K : Set (UnitaryLift.UG S)}
    (hK : IsCompact K) : ∃ w : UnitaryLift.UG S → ℝ, Continuous w ∧ (∀ g, 0 ≤ w g) ∧ LatticeCountLocalBound (ΓU S) μ D K w := by
  obtain ⟨Cc, rr, Cc1, rr0, hcnt⟩ := UnitaryCuspidalDecay.count u hH hMs hK
  have C0 : 0 ≤ Cc := zero_le_one.trans Cc1
  have N0 : ∀ g : UnitaryLift.UG S, 0 ≤ Cc * ht g.1 ^ rr := fun g =>
    mul_nonneg C0 (Real.rpow_nonneg (zero_le_one.trans (hH.1 g.1)) _)
  exact ⟨_, continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.mul
    ((hH.2.2.1.comp continuous_subtype_val).rpow_const fun g => Or.inl (one_pos.trans_le (hH.1 g.1)).ne'))),
    fun g => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), latticeCountLocalBound_of_ncard_le hD hK N0 hcnt⟩
variable {n : ℕ}
theorem pI_eq_one_of_mem_finiteAdelicSubgroup {h : AdelicOddUnitary E n} (hh : h ∈ FiniteAdelicSubgroup E n) : pI h.1 = 1 := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  show (h.1.val i j).1 = (1 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (ArchimedeanCompletionProduct E)) i j
  refine Prod.ext (funext fun w => isEmptyElim w) (funext fun w => ?_)
  have e := congrFun (congrFun (congrArg UnitaryLift.mat (MonoidHom.mem_ker.1 (Subgroup.mem_iInf.1 hh w))) i) j
  have e' : eC w (h.1.val i j) = (1 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) ℂ) i j := e
  refine e'.trans ?_
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
theorem fin_open {φ : AdelicOddUnitary E n → ℂ} (h : ∀ᶠ x in 𝓝 (1 : FiniteAdelicSubgroup E n), rt x.1 φ = φ) : IsFiniteSmooth φ := by
  let St : Subgroup (FiniteAdelicSubgroup E n) :=
    { carrier := {h | rt h.1 φ = φ}
      one_mem' := funext fun g => congrArg φ (mul_one g)
      mul_mem' := fun {a b} ha hb => funext fun g => by
        have e1 := congrFun hb (g * a.1)
        have e2 := congrFun ha g
        simp only [rt] at e1 e2 ⊢
        rw [Subgroup.coe_mul, ← mul_assoc, e1, e2]
      inv_mem' := fun {a} ha => funext fun g => by
        have e := congrFun ha (g * (a⁻¹).1)
        simp only [rt] at e ⊢
        rw [← e]; simp }
  exact St.isOpen_of_mem_nhds h
@[instance_reducible] def linearOrderIndexG (n : ℕ) : LinearOrder (OddUnitaryIndex n) :=
  LinearOrder.lift' (Fintype.equivFin (OddUnitaryIndex n)) (Fintype.equivFin _).injective
attribute [local instance] linearOrderIndexG
theorem fin_gen {μ : Measure (AdelicOddUnitary E n)} [μ.IsHaarMeasure] {α : AdelicOddUnitary E n → ℂ} (hα : α ∈ UnitaryTestFunctions _) (v : AdelicOddUnitary E n → ℂ) :
    ∀ᶠ h in 𝓝 (1 : FiniteAdelicSubgroup E n), rt h.1 (cv μ α v) = cv μ α v := by
  obtain ⟨V, hV, e⟩ := test_fin hα
  have c : Continuous fun h : FiniteAdelicSubgroup E n => (pF h.1.1 : GL (OddUnitaryIndex n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) := UnitaryCuspidalDecay.continuous_finiteProjection.comp continuous_subtype_val
  filter_upwards [c.tendsto' 1 1 (by simp) hV] with h hh
  rw [rt_cv_eq_cv_translate]
  exact congrArg (fun a => cv μ a v) (funext (e h.1 (pI_eq_one_of_mem_finiteAdelicSubgroup h.2) hh))
end UnitaryWhittaker.SmoothedVectors
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.SmoothedVectors
open SymplecticTransfer UnitaryLift LocalHarmonicAnalysis.CuspFormDecay
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂ matL pF pI mL eC)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n}
  {σ : Rep E n} {α : AdelicOddUnitary E n → ℂ} {v : AdelicOddUnitary E n → ℂ}
attribute [local instance] linearOrderIndexG
structure Ctx (ψ : UnramifiedTraceCharacter E) (m : BorelRadicalQuotientMeasure E n) : Prop where
  pl : PlaceDecomposition ψ n
  ht : StHt E (OddUnitaryIndex n)
  me : StMeas (unitaryDatumG E n)
  de : StDec (unitaryDatumG E n)
  sg : StSieg (unitaryDatumG E n)
theorem Ctx.Γ (P : Ctx ψ m) : ΓG E n = ΓU (OddFormMatrix n (AdeleRingProduct E)) := P.pl.2.2.2.2.2.2.2.2.2.2.1
theorem Ctx.N (P : Ctx ψ m) : 𝒩G E n = (unitaryDatumG E n).𝒩 := P.pl.2.2.2.2.2.2.2.2.2.2.2.1
theorem Ctx.right (P : Ctx ψ m) : m.μ.IsMulRightInvariant := (P.me.2.2.2.1 m.μ m.haar).1
theorem Ctx.fd (P : Ctx ψ m) : IsFundamentalDomain (ΓU (OddFormMatrix n (AdeleRingProduct E))) m.D m.μ := by
  have := m.fd
  rw [P.Γ] at this
  exact this
theorem Ctx.ci (P : Ctx ψ m) (hσ : IsCusp m σ) : ClosedInv (ΓU (OddFormMatrix n (AdeleRingProduct E))) (unitaryDatumG E n).𝒩 m.μ m.D σ := by
  have := hσ.1
  rwa [P.Γ, P.N] at this
theorem Ctx.wt (P : Ctx ψ m) {K : Set (AdelicOddUnitary E n)} (hK : IsCompact K) :
    ∃ w : AdelicOddUnitary E n → ℝ, Continuous w ∧ (∀ g, 0 ≤ w g) ∧ LatticeCountLocalBound (ΓU (OddFormMatrix n (AdeleRingProduct E))) m.μ m.D K w := by
  have := m.haar
  have := P.right
  exact exists_continuous_latticeCountLocalBound (unitaryDatumG E n) P.ht P.me P.fd hK
abbrev InUnitaryL2Closure (m : BorelRadicalQuotientMeasure E n) (σ : Rep E n) (v : AdelicOddUnitary E n → ℂ) := Cl (ΓU (OddFormMatrix n (AdeleRingProduct E))) m.μ m.D σ v
theorem Ctx.mem (P : Ctx ψ m) (hσ : IsCusp m σ) (hα : α ∈ UnitaryTestFunctions _) (h : InUnitaryL2Closure m σ v) : cv m.μ α v ∈ σ := by
  have := m.haar
  have := P.right
  obtain ⟨ac, as⟩ := test_cs hα
  obtain ⟨w, wc, w0, hw⟩ := P.wt (K := tsupport α) as
  exact h.mem P.fd (P.ci hσ) ac as wc w0 hw
theorem Ctx.decay (P : Ctx ψ m) (hσ : IsCusp m σ) (hα : α ∈ UnitaryTestFunctions _) (h : InUnitaryL2Closure m σ v) (Ω : Set (AdelicOddUnitary E n)) (c M : ℝ)
    (hΩ : (unitaryDatumG E n).IsΩ Ω) : ∃ C, ∀ g t, (unitaryDatumG E n).Sieg Ω c g t → ‖cv m.μ α v g‖ ≤ C * Real.exp (-M * ‖t‖) := by
  have := m.haar
  have := P.right
  have ci := P.ci hσ
  obtain ⟨ac, as⟩ := test_cs hα
  obtain ⟨w, wc, w0, hw⟩ := P.wt (K := tsupport α) as
  obtain ⟨K2, hK2, H⟩ := (P.de m.μ m.haar).1 α hα
  obtain ⟨C2, r, C20, hl2⟩ := (P.de m.μ m.haar).2.1 m.D P.fd K2 hK2
  obtain ⟨C, hC⟩ := H Ω c r M hΩ
  obtain ⟨φ, h1, hb, h2⟩ := exists_seq h.cl
  refine ⟨|C| * (C2 * ((eLpNorm v 2 (m.μ.restrict m.D)).toReal + 1)), fun g t ht => ?_⟩
  refine le_of_tendsto (h.lim ci ac as wc w0 hw h1 h2 g).norm (Eventually.of_forall fun k => ?_)
  have cc := ci.1 (h1 k)
  have a : Aut (φ k) := ⟨cc.1, cc.2.1⟩
  have n0 := (ENNReal.toReal_nonneg (a := eLpNorm (φ k) 2 (m.μ.restrict m.D)))
  refine (hC (φ k) _ (by positivity) a (hl2 _ a cc.2.2.1) cc.2.2.2 g t ht).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  exact mul_le_mul (le_abs_self _) (mul_le_mul_of_nonneg_left (h.nrm ci (h1 k) (hb k)) C20)
    (by positivity) (abs_nonneg _)
def Gd (φ : AdelicOddUnitary E n → ℂ) : Prop := (∀ᶠ h in 𝓝 (1 : FiniteAdelicSubgroup E n), rt h.1 φ = φ) ∧ ∀ (Ω : Set (AdelicOddUnitary E n)) (c M : ℝ),
  (unitaryDatumG E n).IsΩ Ω → ∃ C, ∀ g t, (unitaryDatumG E n).Sieg Ω c g t → ‖φ g‖ ≤ C * Real.exp (-M * ‖t‖)
theorem Ctx.gd (P : Ctx ψ m) (hσ : IsCusp m σ) {φ : AdelicOddUnitary E n → ℂ} (h : SmV m σ φ) : Gd φ := by
  have := m.haar
  have h2 := h.2
  clear h
  induction h2 using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨α, hα, v, hv, hi, hc, rfl⟩ := h
    exact ⟨fin_gen hα v, P.decay hσ hα ⟨hv, P.Γ ▸ hi, hc⟩⟩
  | zero => exact ⟨Eventually.of_forall fun h => rfl, fun _ _ _ _ => ⟨0, by simp⟩⟩
  | add x y _ _ a b =>
    refine ⟨(a.1.and b.1).mono fun h e => ?_, fun Ω c M hΩ => ?_⟩
    · show rt h.1 x + rt h.1 y = _
      rw [e.1, e.2]
    · obtain ⟨C, hC⟩ := a.2 Ω c M hΩ
      obtain ⟨C', hC'⟩ := b.2 Ω c M hΩ
      exact ⟨C + C', fun g t ht => (norm_add_le _ _).trans (by
        rw [add_mul]; exact add_le_add (hC g t ht) (hC' g t ht))⟩
  | smul z x _ a =>
    refine ⟨a.1.mono fun h e => ?_, fun Ω c M hΩ => ?_⟩
    · show z • rt h.1 x = _
      rw [e]
    · obtain ⟨C, hC⟩ := a.2 Ω c M hΩ
      refine ⟨‖z‖ * C, fun g t ht => ?_⟩
      rw [Pi.smul_apply, norm_smul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hC g t ht) (norm_nonneg _)
theorem smoothVector_add (hσ : IsCusp m σ) {φ φ' : AdelicOddUnitary E n → ℂ} (a : SmV m σ φ) (b : SmV m σ φ') : SmV m σ (φ + φ') :=
  ⟨add_mem a.1 b.1, add_mem a.2 b.2⟩
theorem smoothVector_smul (c : ℂ) {φ : AdelicOddUnitary E n → ℂ} (a : SmV m σ φ) : SmV m σ (c • φ) :=
  ⟨Submodule.smul_mem _ c a.1, Submodule.smul_mem _ c a.2⟩
theorem smoothVector_rightTranslate (hσ : IsCusp m σ) (y : AdelicOddUnitary E n) {φ : AdelicOddUnitary E n → ℂ} (a : SmV m σ φ) : SmV m σ (rt y φ) := by
  have := m.haar
  refine ⟨hσ.1.2.1 y φ a.1, ?_⟩
  have h2 := a.2
  clear a
  induction h2 using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨α, hα, v, hv, hi, hc, rfl⟩ := h
    rw [rt_cv_eq_cv_translate]
    exact Submodule.subset_span ⟨_, test_left y hα, v, hv, hi, hc, rfl⟩
  | zero => exact zero_mem _
  | add _ _ _ _ a b => exact add_mem a b
  | smul z _ _ a => exact Submodule.smul_mem _ z a
theorem Ctx.smoothedVector_of_approximation (P : Ctx ψ m) : SmoothedVectorOfApproximation m := fun σ hσ α hα v hv hi hc =>
  ⟨P.mem hσ hα ⟨hv, P.Γ ▸ hi, hc⟩, Submodule.subset_span ⟨α, hα, v, hv, hi, hc, rfl⟩⟩
theorem Ctx.smoothVector_convolution (P : Ctx ψ m) (hσ : IsCusp m σ) {φ : AdelicOddUnitary E n → ℂ} (hφ : φ ∈ σ) (hα : α ∈ UnitaryTestFunctions _) :
    SmV m σ (cv m.μ α φ) :=
  have c := hσ.1.1 hφ
  P.smoothedVector_of_approximation σ hσ α hα φ c.1.measurable c.2.1 fun ε hε => ⟨φ, hφ, by simpa using hε⟩
end UnitaryWhittaker.SmoothedVectors
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.SmoothedVectors
open SymplecticTransfer UnitaryLift LocalHarmonicAnalysis.CuspFormDecay
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n}
attribute [local instance] linearOrderIndexG
theorem real_test {α : AdelicOddUnitary E n → ℝ} (h : (fun g => (α g : ℂ)) ∈ UnitaryTestFunctions (OddFormMatrix n (AdeleRingProduct E))) :
    Continuous α ∧ HasCompactSupport α := by
  obtain ⟨bc, bs⟩ := test_cs h
  have e : (Complex.re ∘ fun g => (α g : ℂ)) = α := funext fun g => Complex.ofReal_re _
  exact ⟨e ▸ Complex.continuous_re.comp bc, e ▸ bs.comp_left (g := Complex.re) Complex.zero_re⟩
theorem Ctx.smV (P : Ctx ψ m) : SmoothedVectorProperties ψ m := fun σ hσ => by
  have := m.haar
  have := P.right
  have ci := P.ci hσ
  refine ⟨fun φ φ' c g a b => ?_, fun φ hφ α hα => P.smoothVector_convolution hσ hφ hα, ?_, ?_⟩
  · have G := P.gd hσ a
    refine ⟨smoothVector_add hσ a b, smoothVector_smul c a, smoothVector_rightTranslate hσ g a, fin_open G.1, ?_, G.2⟩
    obtain ⟨Ω, c0, hΩ, hcov⟩ := P.sg
    obtain ⟨C, hC⟩ := G.2 Ω c0 0 hΩ
    refine ⟨C, fun g => ?_⟩
    obtain ⟨γ, hγ, t, ht⟩ := hcov g
    have h1 := hC _ t ht
    simp only [neg_zero, zero_mul, Real.exp_zero, mul_one] at h1
    rwa [(hσ.1.1 a.1).2.1 γ (P.Γ ▸ hγ) g] at h1
  · intro φ hφ Ω hΩ ε hε
    have c := ci.1 hφ
    obtain ⟨U, hU, H⟩ := appr P.fd c.1 c.2.1 c.2.2.1 hΩ (half_pos hε)
    obtain ⟨α, hT, sU, a0, a1⟩ := (P.de m.μ m.haar).2.2.1 U hU
    obtain ⟨ac, as⟩ := real_test hT
    obtain ⟨l1, l2⟩ := H α ac as sU a0 a1
    exact ⟨_, P.smoothVector_convolution hσ hφ hT, l1.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).2 (half_lt_self hε)),
      fun g hg => (l2 g hg).trans_lt (half_lt_self hε)⟩
  · rintro ⟨φ, hφ, h0⟩
    have c := ci.1 hφ
    have := m.q.1
    obtain ⟨K, hK, hFK⟩ := m.q.2.2.2
    obtain ⟨V, hV, H⟩ := W_ne (μ := m.μ) (c := fun u : OddUnitaryBorelRadical n (AdeleRingProduct E) => ψ.χ (UnitaryLift.whittakerArgument u.1)) m.q.2.2.1 hK hFK
      m.q.2.1.nullMeasurableSet (FlathDecomposition.chi_cont.comp continuous_subtype_val) (fun u => (ψ.ps.nrm _).le) c.1 h0
    obtain ⟨α, hT, sU, a0, a1⟩ := (P.de m.μ m.haar).2.2.1 V hV
    obtain ⟨ac, as⟩ := real_test hT
    exact ⟨Wφ ψ m (cv m.μ (fun x => (α x : ℂ)) φ), ⟨_, P.smoothVector_convolution hσ hφ hT, 1, one_mem _, fun g _ => by rw [mul_one]⟩,
      H α ac as sU a0 a1⟩
theorem ctx (B : Base) (ψ : UnramifiedTraceCharacter E) (m : BorelRadicalQuotientMeasure E n) (hu : Unr E) (pl : PlaceDecomposition ψ n) : Ctx ψ m :=
  ⟨pl, B.2.2.1 E (OddUnitaryIndex n), B.2.2.2.1 E (OddUnitaryIndex n) _ (unitaryDatumG E n) hu, B.2.2.2.2.2 E (OddUnitaryIndex n) _ (unitaryDatumG E n) hu,
    B.2.1 E (OddUnitaryIndex n) _ (unitaryDatumG E n) hu⟩
end UnitaryWhittaker.SmoothedVectors
namespace UnitaryWhittaker
theorem allSmoothedVectorOfApproximation_holds : AllSmoothedVectorOfApproximation := fun B E _ _ _ n ψ m hu hn pl => (SmoothedVectors.ctx B ψ m hu pl).smoothedVector_of_approximation
theorem allSmoothedVectorProperties_holds : AllSmoothedVectorProperties := fun B E _ _ _ n ψ m hu hn pl => (SmoothedVectors.ctx B ψ m hu pl).smV
end UnitaryWhittaker
end
end
