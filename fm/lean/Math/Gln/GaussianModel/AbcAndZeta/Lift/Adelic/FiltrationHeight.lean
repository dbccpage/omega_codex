import Gln.GaussianModel.AbcAndZeta.Model.Adelic.SlopeInequalityForBoxes
import Gln.GaussianModel.AbcAndZeta.Foundations.Filtration.QuotientVolume
later_mathlib

open Discrete CatZeroCone EuclideanCone MetricLattice CompleteMetricLattice RealFiltration
  MeasureTheory
open scoped NNReal

theorem RealFiltration.IsFinite.submodularGap_lovasz_le {L : Type*} [CompleteMetricLattice L]
    {x y : RealFiltration L} (hx : x.IsFinite) (hy : y.IsFinite) {R : ℝ≥0}
    (x_le : x.IsBounded R) (y_le : y.IsBounded R) {χ : L → ℝ} {c : ℝ}
    (le : ∀ a, submodularGap χ (x.step a) (y.step a) ≤ c) :
    submodularGap (lovasz χ) x y ≤ 2 * R * c := by
  obtain ⟨sup, inf⟩ := hx.sup_and_inf hy
  let gap (a) := submodularGap χ (x.step a) (y.step a)
  let I (w : RealFiltration L) := layerCakeIntegrand χ w.step
  have gap_eq : gap = I x + I y - I (x ⊔ y) - I (x ⊓ y) := by
    ext a
    simp [gap, I, submodularGap, layerCakeIntegrand, step_sup, step_inf]
    ring
  have integrable {w : RealFiltration L} (finite : w.IsFinite) : Integrable (I w) :=
    finite.integrable_layerCakeIntegrand χ
  have sum := (integrable hx).add (integrable hy)
  have difference := sum.sub (integrable sup)
  have total : Integrable gap := gap_eq ▸ difference.sub (integrable inf)
  calc _ = ∫ a, gap a := by
        rw [gap_eq, integral_sub' difference (integrable inf), integral_sub' sum (integrable sup),
          integral_add' (integrable hx) (integrable hy)]
        rfl
    _ = ∫ a in Set.Ioc (-R : ℝ) R, gap a :=
        .symm <| setIntegral_eq_integral_of_forall_compl_eq_zero fun a ha => by
          simp [gap, submodularGap, x_le.step_eq_ite_of_notMem_Ioc ha,
            y_le.step_eq_ite_of_notMem_Ioc ha]
    _ ≤ ∫ _ in Set.Ioc (-R : ℝ) R, c := setIntegral_mono total.integrableOn (by simp) le
    _ = 2 * R * c := by simp [two_mul]

namespace AdelicModel

variable {F : Type} [Field F] [NumberField F] (A : AdelicModel F)

noncomputable abbrev deg := A.degree.deg

noncomputable abbrev height := A.degree.height

abbrev definableLattice :
    Sublattice (A.M.Sub Unit) := A.isClosedUnderMatrices_definableSubspaces.sublattice Unit

theorem bot_mem_definableSubspaces :
    ⊥ ∈ A.definableSubspaces Unit := A.isClosedUnderMatrices_definableSubspaces.bot Unit

structure IsDefinableFiltration (y : A.M.Filtration) (R h : ℝ) : Prop where
  isFinite : y.IsFinite
  isBounded : y.IsBounded R
  stepsIn : y.StepsIn (A.definableSubspaces Unit)
  height_le : A.height y ≤ h

theorem height_eq_neg_lovasz_deg (y : A.M.Filtration) : A.height y = -y.lovasz A.deg := rfl

theorem height_nonneg (y : A.M.Filtration) : 0 ≤ A.height y :=
  neg_nonneg.2 <| integral_nonpos fun a => by
    simpa [layerCakeIntegrand, apply_ite A.deg, A.degree.deg_top, A.degree.deg_bot] using!
      A.deg_nonpos _

variable {A} {y y' : A.M.Filtration} {R R' h h' : ℝ}

namespace IsDefinableFiltration

theorem heightBound_nonneg (hy : A.IsDefinableFiltration y R h) : 0 ≤ h :=
  (A.height_nonneg y).trans hy.height_le

theorem mono (hy : A.IsDefinableFiltration y R h) (hR : R ≤ R') (hh : h ≤ h') :
    A.IsDefinableFiltration y R' h' :=
  { hy with isBounded := hy.isBounded.mono hR, height_le := hy.height_le.trans hh }

theorem zero : A.IsDefinableFiltration 0 0 0 where
  isFinite := isFinite_zero
  isBounded := isInterleaved_self 0 le_rfl
  stepsIn := stepsIn_zero A.degree.top_mem A.bot_mem_definableSubspaces
  height_le := by rw [height_eq_neg_lovasz_deg, lovasz_zero, neg_zero]

theorem smul (hy : A.IsDefinableFiltration y R h) (t : ℝ≥0) :
    A.IsDefinableFiltration (t • y) (t * R) (t * h) where
  isFinite := hy.isFinite.smul t
  isBounded := hy.isBounded.smul t
  stepsIn := hy.stepsIn.smul A.degree.top_mem A.bot_mem_definableSubspaces t
  height_le := by
    grw [← hy.height_le, height_eq_neg_lovasz_deg, height_eq_neg_lovasz_deg, lovasz_smul, mul_neg]

theorem renaming_smul (hy : A.IsDefinableFiltration y R h) (g : LocalPerm) :
    A.IsDefinableFiltration (g • y) R h where
  isFinite := smul_eq_map g y ▸ hy.isFinite.map _
  isBounded := smul_eq_map g y ▸ hy.isBounded.map _
  stepsIn a := A.smul_mem_definableSubspaces g (hy.stepsIn a)
  height_le := by
    have same (a) : A.deg ((g • y).step a) = A.deg (y.step a) := A.deg_action g _
    simpa only [height_eq_neg_lovasz_deg, lovasz, layerCakeIntegrand, same] using hy.height_le

theorem exists_hasIntegerJumps (hy : A.IsDefinableFiltration y R h) :
    ∃ z, z.HasIntegerJumps (⌈R⌉₊ + 1) ∧ A.IsDefinableFiltration z (⌈R⌉₊ + 1 : ℕ) h ∧
      dist y z ≤ 1 := by
  obtain ⟨z, integral, steps, lovasz_le, dist_le⟩ :=
    hy.isFinite.exists_hasIntegerJumps_lovasz_le (R := ⌈R⌉₊ + 1)
      (hy.isBounded.mono ((Nat.le_ceil R).trans (by simp))) A.deg
  exact ⟨z, integral,
    ⟨integral.isFinite, integral.isBounded, fun a => Set.range_subset_iff.2 hy.stepsIn (steps a),
    (neg_le_neg lovasz_le).trans hy.height_le⟩, by simpa using dist_le⟩

theorem sup_and_inf (hy : A.IsDefinableFiltration y R h) (hy' : A.IsDefinableFiltration y' R h') :
    A.IsDefinableFiltration (y ⊔ y') R (A.height (y ⊔ y')) ∧
      A.IsDefinableFiltration (y ⊓ y') R (A.height (y ⊓ y')) :=
  have ⟨sup, inf⟩ := hy.isFinite.sup_and_inf hy'.isFinite
  have bounded {w} (mem : w ∈ Set.uIcc y y') : w.IsBounded R :=
    Set.uIcc_subset_Icc hy.isBounded hy'.isBounded mem
  ⟨⟨sup, bounded ⟨inf_le_sup, le_rfl⟩,
      fun a => A.definableLattice.sup_mem (hy.stepsIn a) (hy'.stepsIn a), le_rfl⟩,
    inf, bounded ⟨le_rfl, inf_le_sup⟩,
      fun a => A.definableLattice.inf_mem (hy.stepsIn a) (hy'.stepsIn a), le_rfl⟩

theorem height_sup_add_height_inf_le {R : ℝ≥0} (hy : A.IsDefinableFiltration y R h)
    (hy' : A.IsDefinableFiltration y' R h') (s x) :
    A.height (y ⊔ y') + A.height (y ⊓ y') + submodularGap (A.lattices.pair s · x) y y' ≤
      h + h' + 16 * R := by
  let χ (T) := A.deg T + A.lattices.degreeChange s x T
  have extension {w} (finite : IsFinite w) : w.lovasz χ = -A.height w + A.lattices.pair s w x := by
    unfold χ GlobalLattices.degreeChange GlobalLattices.pair
    rw [← Pi.add_def, finite.lovasz_add, finite.lovasz_sum]
    simp only [FiltrationPairing.eq_lovasz _ finite, height_eq_neg_lovasz_deg, neg_neg,
      lovasz_const_mul, FiltrationPairing.degreeChange]
  have gap_le : submodularGap (lovasz χ) y y' ≤ 2 * R * 8 :=
    hy.isFinite.submodularGap_lovasz_le hy'.isFinite hy.isBounded hy'.isBounded fun a => by
      unfold submodularGap
      linarith [A.degree.approx_supermodular_deg_add_sum_degreeChange (s := s) x _ (hy.stepsIn a) _
        (hy'.stepsIn a)]
  obtain ⟨sup, inf⟩ := hy.isFinite.sup_and_inf hy'.isFinite
  simp only [submodularGap, extension, hy.isFinite, hy'.isFinite, sup, inf] at gap_le ⊢
  linarith [hy.height_le, hy'.height_le]

end IsDefinableFiltration

end AdelicModel
