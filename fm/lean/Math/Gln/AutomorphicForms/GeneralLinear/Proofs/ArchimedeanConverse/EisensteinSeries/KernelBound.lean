import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.EisensteinSeries
import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.CutoffFiniteExpansion
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.WeakIdentity
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.VerticalStrips.Interpolation
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.CuspidalSubspaces.WhittakerTranslates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.KernelFamily
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.GodementJacquet (shiftedSatakeUnion lsm MembersHaveParameters hh HasModerateGrowthOfOrder LG Mx)

open GeneralLinearForms.Proofs₂.VerticalStripInterpolation (IsBoundedHolomorphicOnStrip bd3 eq0 stripBounded_exp SG_esymm_add_map_mul_cpow)

theorem zs_replicate (L : List CharacterEntry) (w z : ℂ) : zs L (List.replicate L.length w) z = L.map fun x => (x.1, x.2 + z * w) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    simp only [zs, List.length_cons, List.replicate_succ, List.zipWith_cons_cons, List.map_cons] at ih ⊢
    rw [ih]

theorem append_shift_neg_eq (L L' : List CharacterEntry) (z : ℂ) : L ++ shiftExponents L' (-z) = zs (L ++ L') (List.replicate L.length 0 ++ List.replicate L'.length (-1)) z := by
  have h := List.zipWith_append (f := fun (x : CharacterEntry) (w : ℂ) => ((x.1, x.2 + z * w) : CharacterEntry)) (l₁ := L) (l₁' := L') (l₂ := List.replicate L.length 0) (l₂' := List.replicate L'.length (-1)) (by simp)
  unfold zs
  rw [h]
  have h1 := zs_replicate L 0 z
  have h2 := zs_replicate L' (-1) z
  unfold zs at h1 h2
  rw [h1, h2]
  congr 1
  · simp
  · simp [shiftExponents]

theorem shift_neg_zero (L : List CharacterEntry) : shiftExponents L (-0) = L := by simp [shiftExponents]

theorem realModulus_mul (x y : ℝ) : md (x * y) = md x * md y := by simp [md, mul_pow, abs_mul]

theorem ker (hkl : ArchimedeanWhittakerIntegrals.St_kl) (hkh : ShiftedKernelsEntire) (hks : ShiftedKernelBoundInStrips) (i : ℤ) (k₀ : ℝˣ → ℂ) (hk : IsRapidDecayAtZeroAndInfinity k₀) (L L' : List CharacterEntry) (a : ℝˣ) (R : ℝ) :
    ((∀ t, Differentiable ℂ fun z => leftListKernel volume i k₀ (L ++ shiftExponents L' (-z)) (a * t)) ∧ (∀ z, Continuous fun t => leftListKernel volume i k₀ (L ++ shiftExponents L' (-z)) (a * t)) ∧
      ∀ σ : ℝ, ∃ C, ∀ z : ℂ, |z.re| ≤ R → ∀ t : ℝˣ, ‖leftListKernel volume i k₀ (L ++ shiftExponents L' (-z)) (a * t)‖ ≤ C * md t.val ^ σ) ∧
    (∀ t, Differentiable ℂ fun z => rightListKernel volume i k₀ (L ++ shiftExponents L' (-z)) (a * t)) ∧ (∀ z, Continuous fun t => rightListKernel volume i k₀ (L ++ shiftExponents L' (-z)) (a * t)) ∧
      ∀ σ : ℝ, ∃ C, ∀ z : ℂ, |z.re| ≤ R → ∀ t : ℝˣ, ‖rightListKernel volume i k₀ (L ++ shiftExponents L' (-z)) (a * t)‖ ≤ C * md t.val ^ σ := by
  obtain ⟨c, _, H⟩ := hkl ℝ volume inferInstance
  have hd := (hkh ℝ volume inferInstance i k₀ (L ++ L') (List.replicate L.length 0 ++ List.replicate L'.length (-1)) hk (by simp)).1
  simp only [← append_shift_neg_eq] at hd
  have bd : ∀ σ : ℝ, ∃ C, ∀ z : ℂ, |z.re| ≤ R → ∀ t : ℝˣ, ‖leftListKernel volume i k₀ (L ++ shiftExponents L' (-z)) (a * t)‖ ≤ C * md t.val ^ σ ∧
      ‖rightListKernel volume i k₀ (L ++ shiftExponents L' (-z)) (a * t)‖ ≤ C * md t.val ^ σ := fun σ => by
    obtain ⟨C, hC⟩ := hks ℝ volume inferInstance i k₀ L L' hk R σ
    refine ⟨C * md a.val ^ σ, fun z hz t => ?_⟩
    have e : C * md a.val ^ σ * md t.val ^ σ = C * md (a * t : ℝˣ).val ^ σ := by
      rw [Units.val_mul, realModulus_mul, Real.mul_rpow (by simp [md]) (by simp [md])]; ring
    rw [e]; exact hC z hz _
  refine ⟨⟨fun t => (hd _).1, fun z => (H i k₀ hk _).1.1.comp (continuous_const.mul continuous_id), fun σ => ?_⟩,
    fun t => (hd _).2, fun z => (H i k₀ hk _).2.1.1.comp (continuous_const.mul continuous_id), fun σ => ?_⟩
  · obtain ⟨C, hC⟩ := bd σ; exact ⟨C, fun z hz t => (hC z hz t).1⟩
  · obtain ⟨C, hC⟩ := bd σ; exact ⟨C, fun z hz t => (hC z hz t).2⟩

end GeneralLinearForms.Proofs₂.KernelFamily
