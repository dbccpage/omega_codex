import Gln.Functoriality.Statements.AutomorphicForms.FiniteVectors.Stable
import Gln.Functoriality.Statements.AutomorphicForms.CentralCharacter.DeterminantTwist
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Seminorms
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.Defs
section
open NumberField Matrix Set Topology
open scoped Classical Matrix.Norms.Operator ContDiff
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace IsobaricSumTheory.SmoothKFiniteClosure
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepComparison (Fa Fin' AtI)
open RamanujanSelberg (GK GLFin)
open SymplecticTransfer (rt)
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI lc Sm Fix)
open RankinSelbergTheory.A1 (localChart_matrixRealisation isOpen_range_rI one_mem_range_matrixRealisation lc_shift localChart_rightTranslate)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL mem_KA')
open AutomorphicRepComparison.FiniteVectorStability (finiteUnder_add finiteUnder_map finiteUnder_mono finiteUnder_rightTranslate₂ finiteUnder_maximalCompact exists_open_fix_rightTranslate finiteUnder_archimedean_rightTranslate finiteUnder_smul finiteUnder_zero)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem smooth_add₂ {φ ψ : Fa K n} (a : Sm φ) (b : Sm ψ) : Sm (φ + ψ) := fun g => (a g).add (b g)
theorem lev_two {φ ψ χ : Fa K n} (a : ∃ U : Subgroup (GF K n), IsOpen (U : Set (GF K n)) ∧ Fix U φ)
    (b : ∃ U : Subgroup (GF K n), IsOpen (U : Set (GF K n)) ∧ Fix U ψ)
    (c : ∀ g g', φ g = φ g' → ψ g = ψ g' → χ g = χ g') :
    ∃ U : Subgroup (GF K n), IsOpen (U : Set (GF K n)) ∧ Fix U χ := by
  obtain ⟨U, o, f⟩ := a
  obtain ⟨U', o', f'⟩ := b
  exact ⟨U ⊓ U', o.inter o', fun u hu g => c _ _ (f u hu.1 g) (f' u hu.2 g)⟩
theorem fin_add {φ ψ : Fa K n} (a : Fin' φ) (b : Fin' ψ) : Fin' (φ + ψ) :=
  ⟨smooth_add₂ a.sm b.sm, lev_two a.lev b.lev fun g g' e e' => by simp only [Pi.add_apply, e, e'], finiteUnder_add a.kf b.kf⟩
theorem smoothKFinite_rightTranslate_finite {φ : Fa K n} (h : Fin' φ) (x : GF K n) : Fin' (rt ((1, x) : GK K n) φ) := by
  obtain ⟨U, o, f⟩ := h.lev
  exact ⟨RankinSelbergTheory.A1.smoothFunction_rightTranslate h.sm _, exists_open_fix_rightTranslate o f x, finiteUnder_archimedean_rightTranslate h.kf x⟩
theorem archimedeanCompact_mem_maxCompact {k : ArchimedeanGL₃ K n} (h : k ∈ ArchimedeanMaximalCompactGL K n) : ((k, 1) : GK K n) ∈ StandardMaximalCompactAdelic K n :=
  mem_KA'.2 ⟨h, one_mem _⟩
theorem finite_translates_maxCompact_of_smoothKFinite {φ : Fa K n} (h : Fin' φ) : IsRightTranslationFinite (StandardMaximalCompactAdelic K n : Set (GK K n)) φ := by
  obtain ⟨U, o, f⟩ := h.lev
  exact finiteUnder_maximalCompact o f h.kf
theorem smoothKFinite_rightTranslate_archimedean {φ : Fa K n} (h : Fin' φ) {k : ArchimedeanGL₃ K n} (hk : k ∈ ArchimedeanMaximalCompactGL K n) : Fin' (rt ((k, 1) : GK K n) φ) := by
  refine ⟨RankinSelbergTheory.A1.smoothFunction_rightTranslate h.sm _, ?_, finiteUnder_mono (finiteUnder_rightTranslate₂ (finite_translates_maxCompact_of_smoothKFinite h) (archimedeanCompact_mem_maxCompact hk)) ?_⟩
  · obtain ⟨U, o, f⟩ := h.lev
    refine ⟨U, o, fun u hu g => ?_⟩
    show φ (g * (1, u) * (k, 1)) = φ (g * (k, 1))
    have e : g * ((1, u) : GK K n) * ((k, 1) : GK K n) = g * ((k, 1) : GK K n) * ((1, u) : GK K n) := by
      simp only [mul_assoc]; congr 1; exact Prod.ext (by simp) (by simp)
    rw [e, f u hu]
  · rintro _ ⟨k', hk', rfl⟩
    exact archimedeanCompact_mem_maxCompact hk'
def rightDirectionalDeriv₂ (Y : ArchimedeanMatrixAlgebra₂ K n) (ψ : Fa K n) (g : GK K n) : ℂ := fderiv ℝ (lc ψ g) 1 Y
theorem differentiableAt_localChart {ψ : Fa K n} (h : Sm ψ) (g : GK K n) (x : ArchimedeanGL₃ K n) : DifferentiableAt ℝ (lc ψ g) (rI x) :=
  (RankinSelbergTheory.A1.Sm.at h g x).differentiableAt (by simp)
theorem differentiableAt_localChart_one {ψ : Fa K n} (h : Sm ψ) (g : GK K n) : DifferentiableAt ℝ (lc ψ g) 1 := by
  simpa using differentiableAt_localChart h g 1
theorem rightDirectionalDeriv_add₂ {φ ψ : Fa K n} (a : Sm φ) (b : Sm ψ) (Y : ArchimedeanMatrixAlgebra₂ K n) : rightDirectionalDeriv₂ Y (φ + ψ) = rightDirectionalDeriv₂ Y φ + rightDirectionalDeriv₂ Y ψ := funext fun g => by
  have : lc (φ + ψ) g = lc φ g + lc ψ g := rfl
  simp only [rightDirectionalDeriv₂, Pi.add_apply, this]
  rw [fderiv_add (differentiableAt_localChart_one a g) (differentiableAt_localChart_one b g)]
  rfl
theorem rightDirectionalDeriv_smul₂ {φ : Fa K n} (a : Sm φ) (c : ℂ) (Y : ArchimedeanMatrixAlgebra₂ K n) : rightDirectionalDeriv₂ Y (c • φ) = c • rightDirectionalDeriv₂ Y φ := funext fun g => by
  have : lc (c • φ) g = fun M => c * lc φ g M := rfl
  have h := ((differentiableAt_localChart_one a g).hasFDerivAt.const_mul c).fderiv
  show fderiv ℝ (lc (c • φ) g) 1 Y = c * fderiv ℝ (lc φ g) 1 Y
  rw [this, h]
  rfl
theorem rightDirectionalDeriv_eq_sum_basis {ι : Type} [Fintype ι] (b : Module.Basis ι ℝ (ArchimedeanMatrixAlgebra₂ K n)) (ψ : Fa K n) (Y : ArchimedeanMatrixAlgebra₂ K n) :
    rightDirectionalDeriv₂ Y ψ = ∑ i, ((b.repr Y i : ℝ) : ℂ) • rightDirectionalDeriv₂ (b i) ψ := funext fun g => by
  conv_lhs => rw [rightDirectionalDeriv₂, ← b.sum_repr Y, map_sum]
  simp [rightDirectionalDeriv₂, Finset.sum_apply]
theorem lc_mul (ψ : Fa K n) (g : GK K n) (x : ArchimedeanGL₃ K n) {M} (h : M ∈ range (rI (K := K) (n := n))) :
    lc ψ (g * (x, 1)) M = lc ψ g (rI x * M) := by
  obtain ⟨y, rfl⟩ := h
  rw [← map_mul, localChart_matrixRealisation, localChart_matrixRealisation, mul_assoc]
  exact congrArg ψ (congrArg (g * ·) (Prod.ext rfl (one_mul 1)))
theorem rightDirectionalDeriv_mul_eq_fderiv {ψ : Fa K n} (h : Sm ψ) (Y : ArchimedeanMatrixAlgebra₂ K n) (g : GK K n) (x : ArchimedeanGL₃ K n) :
    rightDirectionalDeriv₂ Y ψ (g * (x, 1)) = fderiv ℝ (lc ψ g) (rI x) (rI x * Y) := by
  have e : lc ψ (g * (x, 1)) =ᶠ[𝓝 1] fun M => lc ψ g (ContinuousLinearMap.mul ℝ (ArchimedeanMatrixAlgebra₂ K n) (rI x) M) :=
    Filter.mem_of_superset (isOpen_range_rI.mem_nhds one_mem_range_matrixRealisation) fun M hM => by simpa using lc_mul ψ g x hM
  have d : HasFDerivAt (fun M => lc ψ g (ContinuousLinearMap.mul ℝ (ArchimedeanMatrixAlgebra₂ K n) (rI x) M))
      ((fderiv ℝ (lc ψ g) (rI x)).comp (ContinuousLinearMap.mul ℝ (ArchimedeanMatrixAlgebra₂ K n) (rI x))) 1 :=
    HasFDerivAt.comp (1 : ArchimedeanMatrixAlgebra₂ K n) (g := lc ψ g) (f := ContinuousLinearMap.mul ℝ (ArchimedeanMatrixAlgebra₂ K n) (rI x))
      (by simpa using (differentiableAt_localChart h g x).hasFDerivAt) (ContinuousLinearMap.hasFDerivAt _)
  rw [rightDirectionalDeriv₂, e.fderiv_eq, d.fderiv]
  rfl
theorem smooth_rightDirectionalDeriv {ψ : Fa K n} (h : Sm ψ) (Y : ArchimedeanMatrixAlgebra₂ K n) : Sm (rightDirectionalDeriv₂ Y ψ) := fun g => by
  have c : ContDiffOn ℝ ∞ (fun M => fderiv ℝ (lc ψ g) M (M * Y)) (range rI) :=
    ((h g).fderiv_of_isOpen isOpen_range_rI (by simp)).clm_apply (contDiffOn_id.mul contDiffOn_const)
  refine c.congr ?_
  rintro _ ⟨x, rfl⟩
  show lc (rightDirectionalDeriv₂ Y ψ) g (rI x) = _
  rw [localChart_matrixRealisation, rightDirectionalDeriv_mul_eq_fderiv h]
theorem lc_fix {ψ : Fa K n} {U : Subgroup (GF K n)} (f : Fix U ψ) {u} (hu : u ∈ U) (g : GK K n) :
    lc ψ (g * (1, u)) = lc ψ g := funext fun M => by
  show ψ (g * (1, u) * (RankinSelbergTheory.uI M, 1)) = ψ (g * (RankinSelbergTheory.uI M, 1))
  have e : g * ((1, u) : GK K n) * ((RankinSelbergTheory.uI M, 1) : GK K n) = g * ((RankinSelbergTheory.uI M, 1) : GK K n) * ((1, u) : GK K n) := by
    simp only [mul_assoc]; congr 1; exact Prod.ext (by simp) (by simp)
  rw [e, f u hu]
theorem rightDirectionalDeriv_rightTranslate {φ : Fa K n} (h : Sm φ) (x : GK K n) (Y : ArchimedeanMatrixAlgebra₂ K n) (g : GK K n) :
    rightDirectionalDeriv₂ Y (rt x φ) g = rightDirectionalDeriv₂ (rI x.1⁻¹ * Y * rI x.1) φ (g * x) := by
  have e : lc (rt x φ) g =ᶠ[𝓝 1] fun M => lc φ (g * x) (ContinuousLinearMap.mulLeftRight ℝ (ArchimedeanMatrixAlgebra₂ K n) (rI x.1⁻¹) (rI x.1) M + 0) :=
    Filter.mem_of_superset (isOpen_range_rI.mem_nhds one_mem_range_matrixRealisation) fun M hM => localChart_rightTranslate φ x g hM
  have o : ContinuousLinearMap.mulLeftRight ℝ (ArchimedeanMatrixAlgebra₂ K n) (rI x.1⁻¹) (rI x.1) 1 + 0 = 1 := by
    simp [RankinSelbergTheory.A1.matrixRealisation_inv_mul]
  have d : HasFDerivAt (fun M => lc φ (g * x) (ContinuousLinearMap.mulLeftRight ℝ (ArchimedeanMatrixAlgebra₂ K n) (rI x.1⁻¹) (rI x.1) M + 0))
      ((fderiv ℝ (lc φ (g * x)) 1).comp (ContinuousLinearMap.mulLeftRight ℝ (ArchimedeanMatrixAlgebra₂ K n) (rI x.1⁻¹) (rI x.1))) 1 :=
    HasFDerivAt.comp (1 : ArchimedeanMatrixAlgebra₂ K n) (g := lc φ (g * x)) (f := fun M => ContinuousLinearMap.mulLeftRight ℝ (ArchimedeanMatrixAlgebra₂ K n) (rI x.1⁻¹) (rI x.1) M + 0)
      (by rw [o]; exact (differentiableAt_localChart_one h _).hasFDerivAt) (by simpa only [add_zero] using (ContinuousLinearMap.mulLeftRight ℝ (ArchimedeanMatrixAlgebra₂ K n) (rI x.1⁻¹) (rI x.1)).hasFDerivAt (x := 1))
  rw [rightDirectionalDeriv₂, e.fderiv_eq, d.fderiv]
  simp [rightDirectionalDeriv₂]
theorem exists_finiteDimensional_rightDirectionalDeriv_mem {φ : Fa K n} (h : Fin' φ) : ∃ F : Submodule ℂ (Fa K n), FiniteDimensional ℂ F ∧
    ∀ ψ ∈ Submodule.span ℂ ((fun k => rt k φ) '' ((fun k => ((k, 1) : GK K n)) '' ArchimedeanMaximalCompactGL K n)), ∀ Y, rightDirectionalDeriv₂ Y ψ ∈ F := by
  set W := Submodule.span ℂ ((fun k => rt k φ) '' ((fun k => ((k, 1) : GK K n)) '' ArchimedeanMaximalCompactGL K n)) with hW
  have sW : ∀ ψ ∈ W, Sm ψ := fun ψ m => by
    induction m using Submodule.span_induction with
    | mem ψ m =>
      obtain ⟨_, ⟨k, hk, rfl⟩, rfl⟩ := m
      exact RankinSelbergTheory.A1.smoothFunction_rightTranslate h.sm _
    | zero => exact fun g => contDiffOn_const
    | add a b _ _ ha hb => exact smooth_add₂ ha hb
    | smul c a _ ha => exact RankinSelbergTheory.A1.smoothFunction_const_mul ha c
  have : FiniteDimensional ℂ W := h.kf
  obtain ⟨s, hs⟩ := (Module.Finite.iff_fg.1 this : W.FG)
  let b := Module.finBasis ℝ (ArchimedeanMatrixAlgebra₂ K n)
  refine ⟨Submodule.span ℂ (range fun p : _ × s => rightDirectionalDeriv₂ (b p.1) p.2.1), FiniteDimensional.span_of_finite ℂ (finite_range _), ?_⟩
  intro ψ m Y
  have m' := m
  rw [← hs] at m'
  induction m' using Submodule.span_induction generalizing Y with
  | mem ψ q =>
    rw [rightDirectionalDeriv_eq_sum_basis b]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, ⟨ψ, q⟩), rfl⟩)
  | zero =>
    have : rightDirectionalDeriv₂ Y (0 : Fa K n) = 0 := by simpa using rightDirectionalDeriv_smul₂ (φ := (0 : Fa K n)) (fun g => contDiffOn_const) 0 Y
    rw [this]; exact zero_mem _
  | add a c p q ha hc =>
    have pa : a ∈ W := hs ▸ p
    have pc : c ∈ W := hs ▸ q
    rw [rightDirectionalDeriv_add₂ (sW a pa) (sW c pc)]
    exact add_mem (ha pa Y) (hc pc Y)
  | smul c a p ha =>
    have pa : a ∈ W := hs ▸ p
    rw [rightDirectionalDeriv_smul₂ (sW a pa)]
    exact Submodule.smul_mem _ _ (ha pa Y)
theorem smoothKFinite_rightDirectionalDeriv {φ : Fa K n} (h : Fin' φ) (Y : ArchimedeanMatrixAlgebra₂ K n) : Fin' (rightDirectionalDeriv₂ Y φ) := by
  refine ⟨smooth_rightDirectionalDeriv h.sm Y, ?_, ?_⟩
  · obtain ⟨U, o, f⟩ := h.lev
    exact ⟨U, o, fun u hu g => by simp only [rightDirectionalDeriv₂, lc_fix f hu]⟩
  · obtain ⟨F, fd, hF⟩ := exists_finiteDimensional_rightDirectionalDeriv_mem h
    refine Submodule.finiteDimensional_of_le (S₂ := F) (Submodule.span_le.2 ?_)
    rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    have e : rt ((k, 1) : GK K n) (rightDirectionalDeriv₂ Y φ) = rightDirectionalDeriv₂ (rI k * Y * rI k⁻¹) (rt ((k, 1) : GK K n) φ) := funext fun g => by
      rw [rightDirectionalDeriv_rightTranslate h.sm]
      show rightDirectionalDeriv₂ Y φ (g * (k, 1)) = _
      congr 1
      have a1 := RankinSelbergTheory.A1.matrixRealisation_inv_mul k
      have a2 : rI k * rI k⁻¹ = (1 : ArchimedeanMatrixAlgebra₂ K n) := by rw [← map_mul, mul_inv_cancel, map_one]
      show Y = rI k⁻¹ * (rI k * Y * rI k⁻¹) * rI k
      simp only [mul_assoc, a1, mul_one]
      rw [← mul_assoc, a1, one_mul]
    show rt ((k, 1) : GK K n) (rightDirectionalDeriv₂ Y φ) ∈ F
    rw [e]
    exact hF _ (Submodule.subset_span ⟨_, ⟨k, hk, rfl⟩, rfl⟩) _
theorem fin_zero : Fin' (0 : Fa K n) :=
  ⟨fun g => contDiffOn_const, ⟨⊤, isOpen_univ, fun _ _ _ => rfl⟩, finiteUnder_zero⟩
theorem fin_smul (c : ℂ) {φ : Fa K n} (h : Fin' φ) : Fin' (c • φ) :=
  ⟨RankinSelbergTheory.A1.smoothFunction_const_mul h.sm c, lev_two h.lev h.lev fun g g' e _ => by simp only [Pi.smul_apply, e], finiteUnder_smul c h.kf⟩
theorem lie_eq : AtI (K := K) (n := n) fun 𝕜 _ j => ∀ X, ∃ Y : ArchimedeanMatrixAlgebra₂ K n, ∀ φ : Fa K n, Sm φ → lieDerivativeAlong j X φ = rightDirectionalDeriv₂ Y φ := by
  have f := AutomorphicRepComparison.DeterminantTwist₂.flow (K := K) (n := n)
  refine ⟨fun w X => ?_, fun w => ⟨fun X => ?_, fun X => ?_⟩⟩
  · obtain ⟨Y, hY⟩ := f.1 w X
    exact ⟨Y, fun φ h => funext fun g => AutomorphicRepComparison.DeterminantTwist₂.lie_of hY h g⟩
  · obtain ⟨Y, hY⟩ := (f.2 w).1 X
    exact ⟨Y, fun φ h => funext fun g => AutomorphicRepComparison.DeterminantTwist₂.lie_of hY h g⟩
  · obtain ⟨Y, hY⟩ := (f.2 w).2 X
    exact ⟨Y, fun φ h => funext fun g => AutomorphicRepComparison.DeterminantTwist₂.lie_of hY h g⟩
theorem cont_of {φ : Fa K n} (hs : Sm φ) {U : Subgroup (GF K n)} (hU : IsOpen (U : Set (GF K n))) (hf : Fix U φ) :
    Continuous φ := continuous_iff_continuousAt.2 fun g0 => by
  have cΨ : Continuous fun h : ArchimedeanGL₃ K n => lc φ g0 (rI h) := continuous_iff_continuousAt.2 fun h =>
    (RankinSelbergTheory.A1.Sm.at hs g0 h).continuousAt.comp RankinSelbergTheory.A1.isEmbedding_rI.continuous.continuousAt
  have cp : Continuous fun g : GK K n => (g0⁻¹ * g) := continuous_const.mul continuous_id
  have o : IsOpen {g : GK K n | (g0⁻¹ * g).2 ∈ U} := hU.preimage (continuous_snd.comp cp)
  have c2 : ContinuousAt (fun g : GK K n => lc φ g0 (rI (g0⁻¹ * g).1)) g0 :=
    (cΨ.comp (continuous_fst.comp cp)).continuousAt
  refine c2.congr ?_
  filter_upwards [o.mem_nhds (show (g0⁻¹ * g0).2 ∈ U by simp [U.one_mem])] with g hg
  have e : g = g0 * ((g0⁻¹ * g).1, 1) * (1, (g0⁻¹ * g).2) := by ext <;> simp
  rw [localChart_matrixRealisation, ← hf _ hg, ← e]
end IsobaricSumTheory.SmoothKFiniteClosure
end
end
section
open NumberField Matrix Set Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepComparison (Fa Fin' AtI IsAdelicLieCompactSubmodule)
open SymplecticTransfer (rt)
open RankinSelbergTheory (G ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF Sm Fix)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL mem_KA')
namespace SmoothKFiniteClosure
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem mem_S {φ : Fa K n} : φ ∈ SmoothKFiniteSpan K n ↔ Fin' φ := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span h⟩
  induction h using Submodule.span_induction with
  | mem ψ m => exact m
  | zero => exact fin_zero
  | add a b _ _ ha hb => exact fin_add ha hb
  | smul c a _ ha => exact fin_smul c ha
theorem end_of (D : Fa K n → Fa K n) (h0 : ∀ φ, Fin' φ → Fin' (D φ))
    (h1 : ∀ φ ψ, Fin' φ → Fin' ψ → D (φ + ψ) = D φ + D ψ) (h2 : ∀ (c : ℂ) φ, Fin' φ → D (c • φ) = c • D φ) :
    ∃ d : Module.End ℂ (SmoothKFiniteSpan K n), ∀ φ, (d φ).1 = D φ.1 :=
  ⟨{ toFun := fun φ => ⟨D φ.1, mem_S.2 (h0 _ (mem_S.1 φ.2))⟩
     map_add' := fun a b => Subtype.ext (h1 _ _ (mem_S.1 a.2) (mem_S.1 b.2))
     map_smul' := fun c a => Subtype.ext (h2 c _ (mem_S.1 a.2)) }, fun _ => rfl⟩
theorem end_der (D : Fa K n → Fa K n) (h : ∃ Y : ArchimedeanMatrixAlgebra₂ K n, ∀ φ : Fa K n, Sm φ → D φ = rightDirectionalDeriv₂ Y φ) :
    ∃ d : Module.End ℂ (SmoothKFiniteSpan K n), ∀ φ, (d φ).1 = D φ.1 := by
  obtain ⟨Y, hY⟩ := h
  obtain ⟨d, hd⟩ := end_of (rightDirectionalDeriv₂ Y) (fun φ h => smoothKFinite_rightDirectionalDeriv h Y) (fun φ ψ a b => rightDirectionalDeriv_add₂ a.sm b.sm Y)
    fun c φ a => rightDirectionalDeriv_smul₂ a.sm c Y
  exact ⟨d, fun φ => (hd φ).trans (hY _ (mem_S.1 φ.2).sm).symm⟩
theorem end_act (D) (hD : D ∈ Acts K n) : ∃ d : Module.End ℂ (SmoothKFiniteSpan K n), ∀ φ, (d φ).1 = D φ.1 := by
  have l := lie_eq (K := K) (n := n)
  rcases hD with ⟨k, hk, rfl⟩ | ⟨h, rfl⟩ | ⟨w, X, rfl⟩ | ⟨w, X, rfl⟩ | ⟨w, X, rfl⟩
  · exact end_of _ (fun φ h => smoothKFinite_rightTranslate_archimedean h hk) (fun _ _ _ _ => rfl) fun _ _ _ => rfl
  · exact end_of _ (fun φ a => smoothKFinite_rightTranslate_finite a h) (fun _ _ _ _ => rfl) fun _ _ _ => rfl
  · exact end_der _ (l.1 w X)
  · exact end_der _ ((l.2 w).1 X)
  · exact end_der _ ((l.2 w).2 X)
theorem stable_iff_forall_acts (U : Submodule ℂ (Fa K n)) : IsAdelicLieCompactSubmodule U ↔ ∀ D ∈ Acts K n, ∀ φ ∈ U, D φ ∈ U := by
  refine ⟨fun h D hD φ m => ?_, fun h φ m => ⟨⟨fun w X => ?_, fun w => ⟨fun X => ?_, fun X => ?_⟩⟩, fun k hk => ?_, fun x => ?_⟩⟩
  · rcases hD with ⟨k, hk, rfl⟩ | ⟨x, rfl⟩ | ⟨w, X, rfl⟩ | ⟨w, X, rfl⟩ | ⟨w, X, rfl⟩
    · exact (h φ m).2.1 k hk
    · exact (h φ m).2.2 x
    · exact (h φ m).1.1 w X
    · exact ((h φ m).1.2 w).1 X
    · exact ((h φ m).1.2 w).2 X
  · exact h _ (.inr (.inr (.inl ⟨w, X, rfl⟩))) φ m
  · exact h _ (.inr (.inr (.inr (.inl ⟨w, X, rfl⟩)))) φ m
  · exact h _ (.inr (.inr (.inr (.inr ⟨w, X, rfl⟩)))) φ m
  · exact h _ (.inl ⟨k, hk, rfl⟩) φ m
  · exact h _ (.inr (.inl ⟨x, rfl⟩)) φ m
theorem alg_act (D) (hD : D ∈ Acts K n) : ∃ d ∈ SmoothKFiniteActionAlgebra K n, ∀ φ, (d φ).1 = D φ.1 :=
  let ⟨d, hd⟩ := end_act D hD
  ⟨d, Algebra.subset_adjoin ⟨D, hD, hd⟩, hd⟩
theorem invt_iff (U : Submodule ℂ (SmoothKFiniteSpan K n)) : Invt (SmoothKFiniteActionAlgebra K n) U ↔ IsAdelicLieCompactSubmodule (U.map (SmoothKFiniteSpan K n).subtype) := by
  rw [stable_iff_forall_acts]
  constructor
  · rintro h D hD _ ⟨φ, m, rfl⟩
    obtain ⟨d, a, hd⟩ := alg_act D hD
    exact ⟨d φ, h d a φ m, hd φ⟩
  · intro h b hb
    induction hb using Algebra.adjoin_induction with
    | mem d hd =>
      obtain ⟨D, hD, e⟩ := hd
      intro x m
      obtain ⟨y, my, ey⟩ := h D hD _ ⟨x, m, rfl⟩
      have : d x = y := Subtype.ext ((e x).trans ey.symm)
      rw [this]; exact my
    | algebraMap c => exact fun x m => U.smul_mem c m
    | add a b _ _ ha hb => exact fun x m => U.add_mem (ha x m) (hb x m)
    | mul a b _ _ ha hb => exact fun x m => ha _ (hb x m)
theorem exists_mem_actionAlgebra_rightTranslate (k) (hk : k ∈ StandardMaximalCompactAdelic K n) : ∃ d ∈ SmoothKFiniteActionAlgebra K n, ∀ φ, (d φ).1 = rt k φ.1 := by
  obtain ⟨a, ma, ha⟩ := alg_act _ (.inl ⟨k.1, (mem_KA'.1 hk).1, rfl⟩)
  obtain ⟨b, mb, hb⟩ := alg_act (K := K) (n := n) _ (.inr (.inl ⟨k.2, rfl⟩))
  refine ⟨a * b, mul_mem ma mb, fun φ => ?_⟩
  show (a (b φ)).1 = _
  rw [ha, hb]
  funext g
  show φ.1 (g * (k.1, 1) * (1, k.2)) = φ.1 (g * k)
  have e : ((k.1, 1) : G K n) * ((1, k.2) : G K n) = k := Prod.ext (mul_one k.1) (one_mul k.2)
  rw [mul_assoc, e]
end SmoothKFiniteClosure
open SmoothKFiniteClosure in
theorem smoothKFinite_statement_holds : SmS := fun K _ _ n =>
  ⟨fun φ => mem_S, fun φ hs hl => ⟨let ⟨U, o, f⟩ := hl; cont_of hs o f, finite_translates_maxCompact_of_smoothKFinite, fun h => ⟨hs, hl,
    AutomorphicRepComparison.FiniteVectorStability.finiteUnder_mono h (by rintro _ ⟨k, hk, rfl⟩; exact archimedeanCompact_mem_maxCompact hk)⟩⟩, end_act, stable_iff_forall_acts, invt_iff, exists_mem_actionAlgebra_rightTranslate⟩
end IsobaricSumTheory
end
end
