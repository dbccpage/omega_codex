import Gln.Functoriality.Statements.Statements.LanglandsQuotients.GlobalBlocks
import Gln.Functoriality.Statements.AutomorphicForms.FiniteVectors.Stable
import Gln.Functoriality.Statements.AutomorphicForms.CentralCharacter.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.FiniteAdeles
section
open NumberField Matrix Set Topology
open scoped Classical Matrix.Norms.Operator ContDiff
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.SmoothKFiniteFunctions
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepComparison (Fa Fin')
open RamanujanSelberg (GK GLFin)
open SymplecticTransfer (rt)
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI lc Sm Fix)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL mem_KA')
open AutomorphicRepComparison.FiniteVectorStability (finiteUnder_add finiteUnder_map finiteUnder_mono finiteUnder_rightTranslate₂ finiteUnder_maximalCompact exists_open_fix_rightTranslate finiteUnder_archimedean_rightTranslate)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem smooth_add_adelic {φ ψ : Fa K n} (a : Sm φ) (b : Sm ψ) : Sm (φ + ψ) := fun g => (a g).add (b g)
theorem smooth_mul_adelic {φ ψ : Fa K n} (a : Sm φ) (b : Sm ψ) : Sm (φ * ψ) := fun g => (a g).mul (b g)
theorem lev_two {φ ψ χ : Fa K n} (a : ∃ U : Subgroup (GF K n), IsOpen (U : Set (GF K n)) ∧ Fix U φ)
    (b : ∃ U : Subgroup (GF K n), IsOpen (U : Set (GF K n)) ∧ Fix U ψ)
    (c : ∀ g g', φ g = φ g' → ψ g = ψ g' → χ g = χ g') :
    ∃ U : Subgroup (GF K n), IsOpen (U : Set (GF K n)) ∧ Fix U χ := by
  obtain ⟨U, o, f⟩ := a
  obtain ⟨U', o', f'⟩ := b
  exact ⟨U ⊓ U', o.inter o', fun u hu g => c _ _ (f u hu.1 g) (f' u hu.2 g)⟩
theorem finiteTranslates_mul {H : Type} [Group H] {S : Set H} {a b : H → ℂ} (ha : IsRightTranslationFinite S a) (hb : IsRightTranslationFinite S b) : IsRightTranslationFinite S (a * b) := by
  have h1 : FiniteDimensional ℂ (Submodule.span ℂ ((fun k => rt k a) '' S)) := ha
  have h2 : FiniteDimensional ℂ (Submodule.span ℂ ((fun k => rt k b) '' S)) := hb
  have f : (Submodule.span ℂ ((fun k => rt k a) '' S) * Submodule.span ℂ ((fun k => rt k b) '' S)).FG :=
    Submodule.FG.mul (Module.Finite.iff_fg.1 h1) (Module.Finite.iff_fg.1 h2)
  have : FiniteDimensional ℂ ↥(Submodule.span ℂ ((fun k => rt k a) '' S) * Submodule.span ℂ ((fun k => rt k b) '' S)) :=
    Module.Finite.iff_fg.2 f
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ ((fun k => rt k a) '' S) * Submodule.span ℂ ((fun k => rt k b) '' S))
    (Submodule.span_le.2 ?_)
  rintro _ ⟨k, hk, rfl⟩
  exact Submodule.mul_mem_mul (Submodule.subset_span ⟨k, hk, rfl⟩) (Submodule.subset_span ⟨k, hk, rfl⟩)
theorem fin_add {φ ψ : Fa K n} (a : Fin' φ) (b : Fin' ψ) : Fin' (φ + ψ) :=
  ⟨smooth_add_adelic a.sm b.sm, lev_two a.lev b.lev fun g g' e e' => by simp only [Pi.add_apply, e, e'], finiteUnder_add a.kf b.kf⟩
theorem fin_mul {φ ψ : Fa K n} (a : Fin' φ) (b : Fin' ψ) : Fin' (φ * ψ) :=
  ⟨smooth_mul_adelic a.sm b.sm, lev_two a.lev b.lev fun g g' e e' => by simp only [Pi.mul_apply, e, e'], finiteTranslates_mul a.kf b.kf⟩
theorem finiteTranslates_of_fixed {H : Type} [Group H] {S : Set H} {a : H → ℂ} (h : ∀ k ∈ S, rt k a = a) : IsRightTranslationFinite S a := by
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ {a}) (Submodule.span_le.2 ?_)
  rintro _ ⟨k, hk, rfl⟩
  exact Submodule.subset_span (h k hk)
theorem fin_const (c : ℂ) : Fin' fun _ : GK K n => c :=
  ⟨fun g => contDiffOn_const, ⟨⊤, isOpen_univ, fun _ _ _ => rfl⟩, finiteTranslates_of_fixed fun _ _ => rfl⟩
theorem fin_left {φ : Fa K n} (h : Fin' φ) (a : GK K n) : Fin' fun g : GK K n => φ (a * g) := by
  refine ⟨by simpa using RankinSelbergTheory.A1.smoothFunction_leftTranslate_mul h.sm 1 a, ?_, finiteUnder_map (LinearMap.funLeft ℂ ℂ (a * ·)) h.kf ?_⟩
  · obtain ⟨U, o, f⟩ := h.lev
    exact ⟨U, o, fun u hu g => by
      show φ (a * (g * (1, u))) = φ (a * g)
      rw [← mul_assoc, f u hu]⟩
  · intro k _
    funext g
    show φ (a * (g * k)) = φ (a * g * k)
    rw [mul_assoc]
theorem smoothFinite_translate_finiteAdelic {φ : Fa K n} (h : Fin' φ) (x : GF K n) : Fin' (rt ((1, x) : GK K n) φ) := by
  obtain ⟨U, o, f⟩ := h.lev
  exact ⟨RankinSelbergTheory.A1.smoothFunction_rightTranslate h.sm _, exists_open_fix_rightTranslate o f x, finiteUnder_archimedean_rightTranslate h.kf x⟩
theorem archimedeanCompact_mem_adelicCompact {k : ArchimedeanGL₃ K n} (h : k ∈ ArchimedeanMaximalCompactGL K n) : ((k, 1) : GK K n) ∈ StandardMaximalCompactAdelic K n :=
  mem_KA'.2 ⟨h, one_mem _⟩
theorem finiteTranslates_adelicCompact_of_smoothFinite {φ : Fa K n} (h : Fin' φ) : IsRightTranslationFinite (StandardMaximalCompactAdelic K n : Set (GK K n)) φ := by
  obtain ⟨U, o, f⟩ := h.lev
  exact finiteUnder_maximalCompact o f h.kf
theorem smoothFinite_translate_archimedeanCompact {φ : Fa K n} (h : Fin' φ) {k : ArchimedeanGL₃ K n} (hk : k ∈ ArchimedeanMaximalCompactGL K n) : Fin' (rt ((k, 1) : GK K n) φ) := by
  refine ⟨RankinSelbergTheory.A1.smoothFunction_rightTranslate h.sm _, ?_, finiteUnder_mono (finiteUnder_rightTranslate₂ (finiteTranslates_adelicCompact_of_smoothFinite h) (archimedeanCompact_mem_adelicCompact hk)) ?_⟩
  · obtain ⟨U, o, f⟩ := h.lev
    refine ⟨U, o, fun u hu g => ?_⟩
    show φ (g * (1, u) * (k, 1)) = φ (g * (k, 1))
    have e : g * ((1, u) : GK K n) * ((k, 1) : GK K n) = g * ((k, 1) : GK K n) * ((1, u) : GK K n) := by
      simp only [mul_assoc]; congr 1; exact Prod.ext (by simp) (by simp)
    rw [e, f u hu]
  · rintro _ ⟨k', hk', rfl⟩
    exact archimedeanCompact_mem_adelicCompact hk'
theorem smoothFinite_translate_adelicCompact {φ : Fa K n} (h : Fin' φ) {k : GK K n} (hk : k ∈ StandardMaximalCompactAdelic K n) : Fin' (rt k φ) := by
  have := smoothFinite_translate_finiteAdelic (smoothFinite_translate_archimedeanCompact h (mem_KA'.1 hk).1) k.2
  convert this using 1
  funext g
  show φ (g * k) = φ (g * (1, k.2) * (k.1, 1))
  congr 1
  rw [mul_assoc]; congr 1; exact Prod.ext (by simp) (by simp)
end InducedModule.SmoothKFiniteFunctions
end
end
section
open NumberField Matrix Set Topology
open scoped Classical Matrix.Norms.Operator ContDiff
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace InducedModule.SmoothKFiniteFunctions
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepComparison (Fa Fin')
open RamanujanSelberg (GK GLFin)
open SymplecticTransfer (rt)
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI lc Sm Fix)
open RankinSelbergTheory.A1 (localChart_matrixRealisation isOpen_range_rI one_mem_range_matrixRealisation lc_shift localChart_rightTranslate)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL mem_KA')
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def directionalDerivAtOne (Y : ArchimedeanMatrixAlgebra₂ K n) (ψ : Fa K n) (g : GK K n) : ℂ := fderiv ℝ (lc ψ g) 1 Y
theorem differentiableAt_chart_of_smooth {ψ : Fa K n} (h : Sm ψ) (g : GK K n) (x : ArchimedeanGL₃ K n) : DifferentiableAt ℝ (lc ψ g) (rI x) :=
  (RankinSelbergTheory.A1.Sm.at h g x).differentiableAt (by simp)
theorem differentiableAt_chart_one_of_smooth {ψ : Fa K n} (h : Sm ψ) (g : GK K n) : DifferentiableAt ℝ (lc ψ g) 1 := by
  simpa using differentiableAt_chart_of_smooth h g 1
theorem dY_add_of_sm {φ ψ : Fa K n} (a : Sm φ) (b : Sm ψ) (Y : ArchimedeanMatrixAlgebra₂ K n) : directionalDerivAtOne Y (φ + ψ) = directionalDerivAtOne Y φ + directionalDerivAtOne Y ψ := funext fun g => by
  have : lc (φ + ψ) g = lc φ g + lc ψ g := rfl
  simp only [directionalDerivAtOne, Pi.add_apply, this]
  rw [fderiv_add (differentiableAt_chart_one_of_smooth a g) (differentiableAt_chart_one_of_smooth b g)]
  rfl
theorem dY_smul_of_sm {φ : Fa K n} (a : Sm φ) (c : ℂ) (Y : ArchimedeanMatrixAlgebra₂ K n) : directionalDerivAtOne Y (c • φ) = c • directionalDerivAtOne Y φ := funext fun g => by
  have : lc (c • φ) g = fun M => c * lc φ g M := rfl
  have h := ((differentiableAt_chart_one_of_smooth a g).hasFDerivAt.const_mul c).fderiv
  show fderiv ℝ (lc (c • φ) g) 1 Y = c * fderiv ℝ (lc φ g) 1 Y
  rw [this, h]
  rfl
theorem dY_eq_sum_repr_smul {ι : Type} [Fintype ι] (b : Module.Basis ι ℝ (ArchimedeanMatrixAlgebra₂ K n)) (ψ : Fa K n) (Y : ArchimedeanMatrixAlgebra₂ K n) :
    directionalDerivAtOne Y ψ = ∑ i, ((b.repr Y i : ℝ) : ℂ) • directionalDerivAtOne (b i) ψ := funext fun g => by
  conv_lhs => rw [directionalDerivAtOne, ← b.sum_repr Y, map_sum]
  simp [directionalDerivAtOne, Finset.sum_apply]
theorem lc_mul (ψ : Fa K n) (g : GK K n) (x : ArchimedeanGL₃ K n) {M} (h : M ∈ range (rI (K := K) (n := n))) :
    lc ψ (g * (x, 1)) M = lc ψ g (rI x * M) := by
  obtain ⟨y, rfl⟩ := h
  rw [← map_mul, localChart_matrixRealisation, localChart_matrixRealisation, mul_assoc]
  exact congrArg ψ (congrArg (g * ·) (Prod.ext rfl (one_mul 1)))
theorem dY_apply_eq_fderiv {ψ : Fa K n} (h : Sm ψ) (Y : ArchimedeanMatrixAlgebra₂ K n) (g : GK K n) (x : ArchimedeanGL₃ K n) :
    directionalDerivAtOne Y ψ (g * (x, 1)) = fderiv ℝ (lc ψ g) (rI x) (rI x * Y) := by
  have e : lc ψ (g * (x, 1)) =ᶠ[𝓝 1] fun M => lc ψ g (ContinuousLinearMap.mul ℝ (ArchimedeanMatrixAlgebra₂ K n) (rI x) M) :=
    Filter.mem_of_superset (isOpen_range_rI.mem_nhds one_mem_range_matrixRealisation) fun M hM => by simpa using lc_mul ψ g x hM
  have d : HasFDerivAt (fun M => lc ψ g (ContinuousLinearMap.mul ℝ (ArchimedeanMatrixAlgebra₂ K n) (rI x) M))
      ((fderiv ℝ (lc ψ g) (rI x)).comp (ContinuousLinearMap.mul ℝ (ArchimedeanMatrixAlgebra₂ K n) (rI x))) 1 :=
    HasFDerivAt.comp (1 : ArchimedeanMatrixAlgebra₂ K n) (g := lc ψ g) (f := ContinuousLinearMap.mul ℝ (ArchimedeanMatrixAlgebra₂ K n) (rI x))
      (by simpa using (differentiableAt_chart_of_smooth h g x).hasFDerivAt) (ContinuousLinearMap.hasFDerivAt _)
  rw [directionalDerivAtOne, e.fderiv_eq, d.fderiv]
  rfl
theorem sm_dY_of_sm {ψ : Fa K n} (h : Sm ψ) (Y : ArchimedeanMatrixAlgebra₂ K n) : Sm (directionalDerivAtOne Y ψ) := fun g => by
  have c : ContDiffOn ℝ ∞ (fun M => fderiv ℝ (lc ψ g) M (M * Y)) (range rI) :=
    ((h g).fderiv_of_isOpen isOpen_range_rI (by simp)).clm_apply (contDiffOn_id.mul contDiffOn_const)
  refine c.congr ?_
  rintro _ ⟨x, rfl⟩
  show lc (directionalDerivAtOne Y ψ) g (rI x) = _
  rw [localChart_matrixRealisation, dY_apply_eq_fderiv h]
theorem lc_fix {ψ : Fa K n} {U : Subgroup (GF K n)} (f : Fix U ψ) {u} (hu : u ∈ U) (g : GK K n) :
    lc ψ (g * (1, u)) = lc ψ g := funext fun M => by
  show ψ (g * (1, u) * (RankinSelbergTheory.uI M, 1)) = ψ (g * (RankinSelbergTheory.uI M, 1))
  have e : g * ((1, u) : GK K n) * ((RankinSelbergTheory.uI M, 1) : GK K n) = g * ((RankinSelbergTheory.uI M, 1) : GK K n) * ((1, u) : GK K n) := by
    simp only [mul_assoc]; congr 1; exact Prod.ext (by simp) (by simp)
  rw [e, f u hu]
theorem dY_rt_eq_dY_conj {φ : Fa K n} (h : Sm φ) (x : GK K n) (Y : ArchimedeanMatrixAlgebra₂ K n) (g : GK K n) :
    directionalDerivAtOne Y (rt x φ) g = directionalDerivAtOne (rI x.1⁻¹ * Y * rI x.1) φ (g * x) := by
  have e : lc (rt x φ) g =ᶠ[𝓝 1] fun M => lc φ (g * x) (ContinuousLinearMap.mulLeftRight ℝ (ArchimedeanMatrixAlgebra₂ K n) (rI x.1⁻¹) (rI x.1) M + 0) :=
    Filter.mem_of_superset (isOpen_range_rI.mem_nhds one_mem_range_matrixRealisation) fun M hM => localChart_rightTranslate φ x g hM
  have o : ContinuousLinearMap.mulLeftRight ℝ (ArchimedeanMatrixAlgebra₂ K n) (rI x.1⁻¹) (rI x.1) 1 + 0 = 1 := by
    simp [RankinSelbergTheory.A1.matrixRealisation_inv_mul]
  have d : HasFDerivAt (fun M => lc φ (g * x) (ContinuousLinearMap.mulLeftRight ℝ (ArchimedeanMatrixAlgebra₂ K n) (rI x.1⁻¹) (rI x.1) M + 0))
      ((fderiv ℝ (lc φ (g * x)) 1).comp (ContinuousLinearMap.mulLeftRight ℝ (ArchimedeanMatrixAlgebra₂ K n) (rI x.1⁻¹) (rI x.1))) 1 :=
    HasFDerivAt.comp (1 : ArchimedeanMatrixAlgebra₂ K n) (g := lc φ (g * x)) (f := fun M => ContinuousLinearMap.mulLeftRight ℝ (ArchimedeanMatrixAlgebra₂ K n) (rI x.1⁻¹) (rI x.1) M + 0)
      (by rw [o]; exact (differentiableAt_chart_one_of_smooth h _).hasFDerivAt) (by simpa only [add_zero] using (ContinuousLinearMap.mulLeftRight ℝ (ArchimedeanMatrixAlgebra₂ K n) (rI x.1⁻¹) (rI x.1)).hasFDerivAt (x := 1))
  rw [directionalDerivAtOne, e.fderiv_eq, d.fderiv]
  simp [directionalDerivAtOne]
theorem exists_finiteDimensional_deriv_span_translates {φ : Fa K n} (h : Fin' φ) : ∃ F : Submodule ℂ (Fa K n), FiniteDimensional ℂ F ∧
    ∀ ψ ∈ Submodule.span ℂ ((fun k => rt k φ) '' ((fun k => ((k, 1) : GK K n)) '' ArchimedeanMaximalCompactGL K n)), ∀ Y, directionalDerivAtOne Y ψ ∈ F := by
  set W := Submodule.span ℂ ((fun k => rt k φ) '' ((fun k => ((k, 1) : GK K n)) '' ArchimedeanMaximalCompactGL K n)) with hW
  have sW : ∀ ψ ∈ W, Sm ψ := fun ψ m => by
    induction m using Submodule.span_induction with
    | mem ψ m =>
      obtain ⟨_, ⟨k, hk, rfl⟩, rfl⟩ := m
      exact RankinSelbergTheory.A1.smoothFunction_rightTranslate h.sm _
    | zero => exact fun g => contDiffOn_const
    | add a b _ _ ha hb => exact smooth_add_adelic ha hb
    | smul c a _ ha => exact RankinSelbergTheory.A1.smoothFunction_const_mul ha c
  have : FiniteDimensional ℂ W := h.kf
  obtain ⟨s, hs⟩ := (Module.Finite.iff_fg.1 this : W.FG)
  let b := Module.finBasis ℝ (ArchimedeanMatrixAlgebra₂ K n)
  refine ⟨Submodule.span ℂ (range fun p : _ × s => directionalDerivAtOne (b p.1) p.2.1), FiniteDimensional.span_of_finite ℂ (finite_range _), ?_⟩
  intro ψ m Y
  have m' := m
  rw [← hs] at m'
  induction m' using Submodule.span_induction generalizing Y with
  | mem ψ q =>
    rw [dY_eq_sum_repr_smul b]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, ⟨ψ, q⟩), rfl⟩)
  | zero =>
    have : directionalDerivAtOne Y (0 : Fa K n) = 0 := by simpa using dY_smul_of_sm (φ := (0 : Fa K n)) (fun g => contDiffOn_const) 0 Y
    rw [this]; exact zero_mem _
  | add a c p q ha hc =>
    have pa : a ∈ W := hs ▸ p
    have pc : c ∈ W := hs ▸ q
    rw [dY_add_of_sm (sW a pa) (sW c pc)]
    exact add_mem (ha pa Y) (hc pc Y)
  | smul c a p ha =>
    have pa : a ∈ W := hs ▸ p
    rw [dY_smul_of_sm (sW a pa)]
    exact Submodule.smul_mem _ _ (ha pa Y)
theorem smoothFinite_directionalDeriv {φ : Fa K n} (h : Fin' φ) (Y : ArchimedeanMatrixAlgebra₂ K n) : Fin' (directionalDerivAtOne Y φ) := by
  refine ⟨sm_dY_of_sm h.sm Y, ?_, ?_⟩
  · obtain ⟨U, o, f⟩ := h.lev
    exact ⟨U, o, fun u hu g => by simp only [directionalDerivAtOne, lc_fix f hu]⟩
  · obtain ⟨F, fd, hF⟩ := exists_finiteDimensional_deriv_span_translates h
    refine Submodule.finiteDimensional_of_le (S₂ := F) (Submodule.span_le.2 ?_)
    rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    have e : rt ((k, 1) : GK K n) (directionalDerivAtOne Y φ) = directionalDerivAtOne (rI k * Y * rI k⁻¹) (rt ((k, 1) : GK K n) φ) := funext fun g => by
      rw [dY_rt_eq_dY_conj h.sm]
      show directionalDerivAtOne Y φ (g * (k, 1)) = _
      congr 1
      have a1 := RankinSelbergTheory.A1.matrixRealisation_inv_mul k
      have a2 : rI k * rI k⁻¹ = (1 : ArchimedeanMatrixAlgebra₂ K n) := by rw [← map_mul, mul_inv_cancel, map_one]
      show Y = rI k⁻¹ * (rI k * Y * rI k⁻¹) * rI k
      simp only [mul_assoc, a1, mul_one]
      rw [← mul_assoc, a1, one_mul]
    show rt ((k, 1) : GK K n) (directionalDerivAtOne Y φ) ∈ F
    rw [e]
    exact hF _ (Submodule.subset_span ⟨_, ⟨k, hk, rfl⟩, rfl⟩) _
end InducedModule.SmoothKFiniteFunctions
end
end
section
open NumberField Matrix Set Topology
open scoped Classical Matrix.Norms.Operator ContDiff
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace InducedModule.SmoothKFiniteFunctions
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepComparison (Fa Fin')
open RamanujanSelberg (GK GLFin)
open SymplecticTransfer (rt)
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI lc Sm Fix)
open RankinSelbergTheory.A1 (localChart_matrixRealisation)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {𝕜 : Type} [RCLike 𝕜]
structure SmoothArchimedeanMap (j : GLFin n 𝕜 →* GK K n) (i : (Fin n → Fin n → 𝕜) → ArchimedeanMatrixAlgebra₂ K n) : Prop where
  cd : ContDiff ℝ ∞ i
  e : ∀ h, rI (j h).1 = i h.val
  s : ∀ h, (j h).2 = 1
def yOf (i : (Fin n → Fin n → 𝕜) → ArchimedeanMatrixAlgebra₂ K n) (X : Matrix (Fin n) (Fin n) 𝕜) : ArchimedeanMatrixAlgebra₂ K n :=
  fderiv ℝ i (AutomorphicRepresentationsGL.Loc.ent 1) fun a b => X a b
theorem lie_has {j : GLFin n 𝕜 →* GK K n} {i} (d : SmoothArchimedeanMap j i) {φ : Fa K n} (hs : Sm φ) (X) (g : GK K n) :
    HasDerivAt (fun t : ℝ => φ (g * j (matrixExpGL X t))) (directionalDerivAtOne (yOf i X) φ g) 0 := by
  have i1 : i (AutomorphicRepresentationsGL.Loc.ent (1 : GLFin n 𝕜)) = 1 := by
    have := d.e 1
    rw [map_one] at this
    exact this.symm.trans (map_one rI)
  have e0 : AutomorphicRepresentationsGL.Loc.ent (matrixExpGL X 0) = AutomorphicRepresentationsGL.Loc.ent (1 : GLFin n 𝕜) := by rw [AutomorphicRepresentationsGL.Loc.expG_zero]
  have c1 : HasDerivAt (fun t : ℝ => AutomorphicRepresentationsGL.Loc.ent (matrixExpGL X t)) (fun a b => X a b) 0 := by
    simpa using AutomorphicRepresentationsGL.Loc.ent_deriv (1 : GLFin n 𝕜) X
  have c2 : HasDerivAt (fun t : ℝ => i (AutomorphicRepresentationsGL.Loc.ent (matrixExpGL X t))) (yOf i X) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) ((d.cd.differentiable (by simp)).differentiableAt.hasFDerivAt) c1 e0.symm
  have c3 : HasDerivAt (fun t : ℝ => lc φ g (i (AutomorphicRepresentationsGL.Loc.ent (matrixExpGL X t)))) (directionalDerivAtOne (yOf i X) φ g) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (differentiableAt_chart_one_of_smooth hs g).hasFDerivAt c2 (by rw [e0, i1])
  refine c3.congr_of_eventuallyEq (.of_forall fun t => ?_)
  show φ (g * j (matrixExpGL X t)) = lc φ g (i (matrixExpGL X t).val)
  rw [← d.e, localChart_matrixRealisation]
  exact congrArg φ (congrArg (g * ·) (Prod.ext rfl (d.s _)))
theorem lie_fin {j : GLFin n 𝕜 →* GK K n} {i} (d : SmoothArchimedeanMap j i) {φ : Fa K n} (h : Fin' φ) (X) :
    Fin' (lieDerivativeAlong j X φ) ∧ ∀ g, HasDerivAt (fun t : ℝ => φ (g * j (matrixExpGL X t))) (lieDerivativeAlong j X φ g) 0 := by
  have e : lieDerivativeAlong j X φ = directionalDerivAtOne (yOf i X) φ := funext fun g => (lie_has d h.sm X g).deriv
  exact ⟨e ▸ smoothFinite_directionalDeriv h _, fun g => e ▸ lie_has d h.sm X g⟩
theorem smoothArchimedeanMap_real (w : RP K) : SmoothArchimedeanMap (jR (ι := Fin n) w) fun x => ((fun v => if v = w then Matrix.of x else 1, 1) : ArchimedeanMatrixAlgebra₂ K n) :=
  ⟨(AutomorphicRepComparison.Cen.contDiff_ite_matrix_of_one w).prodMk contDiff_const, fun h => by
    refine Prod.ext (funext fun v => ?_) (funext fun v => ?_)
    · by_cases e : v = w
      · subst e; simp [rI, jR, LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL]; rfl
      · simp [rI, jR, LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL, e]
    · simp [rI, jR, LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL], fun _ => rfl⟩
theorem smoothArchimedeanMap_complex (w : CP K) : SmoothArchimedeanMap (jC (ι := Fin n) w) fun x => ((1, fun v => if v = w then Matrix.of x else 1) : ArchimedeanMatrixAlgebra₂ K n) :=
  ⟨contDiff_const.prodMk (AutomorphicRepComparison.Cen.contDiff_ite_matrix_of_one w), fun h => by
    refine Prod.ext (funext fun v => ?_) (funext fun v => ?_)
    · simp [rI, jC, LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL]
    · by_cases e : v = w
      · subst e; simp [rI, jC, LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL]; rfl
      · simp [rI, jC, LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL, e], fun _ => rfl⟩
theorem dr_comp_cj {j : GLFin n ℂ →* GK K n} {i} (d : SmoothArchimedeanMap j i) :
    SmoothArchimedeanMap (j.comp (RamanujanSelberg.cj n)) fun x => i fun a b => (starRingEnd ℂ) (x a b) :=
  ⟨d.cd.comp (contDiff_pi.2 fun a => contDiff_pi.2 fun b =>
      Complex.conjCLE.contDiff.comp (contDiff_apply_apply ℝ ℂ a b)),
    fun h => d.e _, fun h => d.s _⟩
theorem smoothFinite_lieDeriv_and_hasDerivAt {φ : Fa K n} (h : Fin' φ) : AutomorphicRepComparison.AtI fun _ _ j => ∀ X, Fin' (lieDerivativeAlong j X φ) ∧
    ∀ g, HasDerivAt (fun t : ℝ => φ (g * j (matrixExpGL X t))) (lieDerivativeAlong j X φ g) 0 :=
  ⟨fun w => lie_fin (smoothArchimedeanMap_real w) h, fun w => ⟨lie_fin (smoothArchimedeanMap_complex w) h, lie_fin (dr_comp_cj (smoothArchimedeanMap_complex w)) h⟩⟩
end InducedModule.SmoothKFiniteFunctions
end
end
section
open NumberField Matrix Set Topology
open scoped Classical Matrix.Norms.Operator ContDiff
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace InducedModule.SmoothKFiniteFunctions
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepComparison (Fa Fin')
open RamanujanSelberg (GK GLFin Pl)
open SymplecticTransfer (rt)
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI lc Sm Fix)
open RankinSelbergTheory.A1 (localChart_matrixRealisation)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
open AutomorphicComparison (GLv)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {𝕜 : Type} [RCLike 𝕜]
theorem fin_arch {R : GK K n →* GL (Fin n) 𝕜}
    (hL : ∀ a b, ∃ L : ArchimedeanMatrixAlgebra₂ K n →L[ℝ] 𝕜, ∀ x : ArchimedeanGL₃ K n, (R (x, 1)).val a b = L (rI x))
    (h1 : ∀ u : GF K n, R (1, u) = 1) (hk : ∀ k ∈ ArchimedeanMaximalCompactGL K n, R (k, 1) ∈ UnitaryMaximalCompact 𝕜 (Fin n))
    {d : GL (Fin n) 𝕜 → ℂ} (s : SmoothG d) (f : IsRightTranslationFinite (UnitaryMaximalCompact 𝕜 (Fin n)) d) : Fin' fun g : GK K n => d (R g) := by
  refine ⟨fun g => ?_, ⟨⊤, isOpen_univ, fun u _ g => ?_⟩, ?_⟩
  · obtain ⟨F, hF, e⟩ := s
    choose L hL using hL
    let Q : ArchimedeanMatrixAlgebra₂ K n → Fin n → Fin n → 𝕜 := fun M a b => ∑ c, (R g).val a c * L c b M
    have cQ : ContDiff ℝ ∞ Q := contDiff_pi.2 fun a => contDiff_pi.2 fun b =>
      ContDiff.sum fun c _ => contDiff_const.mul (L c b).contDiff
    have q : ∀ x : ArchimedeanGL₃ K n, Q (rI x) = fun a b => (R (g * (x, 1))).val a b := fun x => by
      funext a b
      simp only [Q, map_mul, Units.val_mul, mul_apply, hL]
    refine (hF.comp cQ.contDiffOn ?_).congr ?_
    · rintro _ ⟨x, rfl⟩
      show (Matrix.of (Q (rI x))).det ≠ 0
      rw [q]
      exact AutomorphicRepresentationsGL.Loc.ent_mem _
    · rintro _ ⟨x, rfl⟩
      show lc (fun g => d (R g)) g (rI x) = F (Q (rI x))
      rw [localChart_matrixRealisation, q]
      exact e _
  · show d (R (g * (1, u))) = d (R g)
    rw [map_mul, h1, mul_one]
  · have : FiniteDimensional ℂ (Submodule.span ℂ ((fun k => rt k d) '' (UnitaryMaximalCompact 𝕜 (Fin n) : Set (GL (Fin n) 𝕜)))) := f
    refine Submodule.finiteDimensional_of_le
      (S₂ := (Submodule.span ℂ ((fun k => rt k d) '' (UnitaryMaximalCompact 𝕜 (Fin n) : Set (GL (Fin n) 𝕜)))).map (LinearMap.funLeft ℂ ℂ R))
      (Submodule.span_le.2 ?_)
    rintro _ ⟨_, ⟨k, m, rfl⟩, rfl⟩
    refine ⟨_, Submodule.subset_span ⟨_, hk k m, rfl⟩, funext fun g => ?_⟩
    show d (R g * R (k, 1)) = d (R (g * (k, 1)))
    rw [map_mul]
theorem fin_re (w : RP K) {d : GL (Fin n) ℝ → ℂ} (s : SmoothG d) (f : IsRightTranslationFinite (UnitaryMaximalCompact ℝ (Fin n)) d) :
    Fin' fun g : GK K n => d (pRe w g) :=
  fin_arch (fun a b => ⟨LinearMap.toContinuousLinearMap
      { toFun := fun M : ArchimedeanMatrixAlgebra₂ K n => M.1 w a b, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }, fun x => rfl⟩)
    (fun _ => rfl) (fun k hk => (Subgroup.mem_prod.1 hk).1 w (mem_univ w)) s f
theorem fin_co (w : CP K) {d : GL (Fin n) ℂ → ℂ} (s : SmoothG d) (f : IsRightTranslationFinite (UnitaryMaximalCompact ℂ (Fin n)) d) :
    Fin' fun g : GK K n => d (complexPlaceProjection w g) :=
  fin_arch (fun a b => ⟨LinearMap.toContinuousLinearMap
      { toFun := fun M : ArchimedeanMatrixAlgebra₂ K n => M.2 w a b, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }, fun x => rfl⟩)
    (fun _ => rfl) (fun k hk => (Subgroup.mem_prod.1 hk).2 w (mem_univ w)) s f
theorem map_ev_cont (v : Pl K) : Continuous (GeneralLinearGroup.map (n := Fin n) (AutomorphicRepresentationsGL.ev v)) :=
  Continuous.units_map _ (continuous_id.matrix_map (AutomorphicRepresentationsGL.ev_cont v))
def stab {H X : Type} [Group H] (d : H → X) : Subgroup H where
  carrier := {h | rt h d = d}
  one_mem' := funext fun g => by simp [rt]
  mul_mem' := fun {a b} ha hb => funext fun g => by
    have e1 := congrFun ha g
    have e2 := congrFun hb (g * a)
    simp only [rt] at e1 e2 ⊢
    rw [← mul_assoc, e2, e1]
  inv_mem' := fun {a} ha => funext fun g => by
    have e := congrFun ha (g * a⁻¹)
    simp only [rt, inv_mul_cancel_right] at e ⊢
    exact e.symm
theorem smoothFinite_comp_finitePlaceProjection (v : Pl K) {d : GLv (Fin n) v → ℂ} (s : SymplecticTransfer.FSmooth d) : Fin' fun g : GK K n => d (finitePlaceProjection v g) := by
  have hm : ∀ (g : GK K n) (x : ArchimedeanGL₃ K n), finitePlaceProjection v (g * (x, 1)) = finitePlaceProjection v g := fun g x => by
    simp [finitePlaceProjection]
  refine ⟨fun g => ?_, ⟨(stab d).comap (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v)), s.preimage (map_ev_cont v), fun u hu g => ?_⟩,
    finiteTranslates_of_fixed ?_⟩
  · refine (contDiffOn_const (c := d (finitePlaceProjection v g))).congr ?_
    rintro _ ⟨x, rfl⟩
    show lc (fun g => d (finitePlaceProjection v g)) g (rI x) = _
    rw [localChart_matrixRealisation, hm]
  · have e : finitePlaceProjection v (g * (1, u)) = finitePlaceProjection v g * GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) u := map_mul _ _ _
    show d (finitePlaceProjection v (g * (1, u))) = d (finitePlaceProjection v g)
    rw [e]
    exact congrFun hu _
  · rintro _ ⟨k, -, rfl⟩
    exact funext fun g => by
      show d (finitePlaceProjection v (g * (k, 1))) = d (finitePlaceProjection v g)
      rw [hm]
end InducedModule.SmoothKFiniteFunctions
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule
open InducedModule.SmoothKFiniteFunctions
theorem finC : InducedModule.SmoothKFiniteClosure₂ := fun K _ _ n =>
  ⟨fun φ ψ a b => ⟨fin_add a b, fin_mul a b⟩, fin_const,
    fun φ h => ⟨AutomorphicRepComparison.Cen.fin_cont h, finiteTranslates_adelicCompact_of_smoothFinite h, fin_left h, fun k hk => smoothFinite_translate_adelicCompact h hk, smoothFinite_translate_finiteAdelic h, smoothFinite_lieDeriv_and_hasDerivAt h⟩,
    ⟨fun w d s f => fin_re w s f, fun w d s f => fin_co w s f⟩, fun v d s => smoothFinite_comp_finitePlaceProjection v s⟩
end InducedModule
end
end
