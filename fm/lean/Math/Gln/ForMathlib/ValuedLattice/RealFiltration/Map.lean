import Gln.ForMathlib.CatZeroCone.Embedding
import Gln.ForMathlib.ValuedLattice.RealFiltration.IntegerJumps

open Filter Topology Set MeasureTheory MetricLattice CompleteMetricLattice CatZeroCone EuclideanCone
open scoped NNReal RealInnerProductSpace

variable {L L' L'' : Type*} [CompleteMetricLattice L] [CompleteMetricLattice L']
  [CompleteMetricLattice L'']

theorem MetricLatticeHom.mass_eq (f : MetricLatticeHom L L') : mass L' = mass L := by
  rw [mass, mass, ← f.map_top, f.val_map]

namespace RealFiltration

variable (f : MetricLatticeHom L L') (x y : RealFiltration L)

noncomputable def map : RealFiltration L' :=
  ofValEqSum ![x] (fun a => f (x.step a)) (f.monotone'.comp_antitone x.antitone_step)
    (fun a => by simpa using f.val_map _) (by simp [f.mass_eq])

theorem step_map (a : ℝ) : (x.map f).step a = f (x.step a) := rfl

theorem lovasz_map (χ : L' → ℝ) : lovasz χ (x.map f) = lovasz (fun a => χ (f a)) x := by
  simp only [lovasz, layerCakeIntegrand, step_map, apply_ite f.toFun, f.map_top, f.map_bot]

theorem mean_map : (x.map f).mean = x.mean := by simp only [mean, lovasz_map, f.val_map]

theorem layerCakeIntegrand_val_map (a : ℝ) :
    layerCakeIntegrand val (x.map f).step a = layerCakeIntegrand val x.step a := by
  simp only [layerCakeIntegrand, step_map, f.val_map, apply_ite val, val_top, val_bot, f.mass_eq]

theorem norm_map : ‖x.map f‖ = ‖x‖ := (sq_eq_sq₀ dist_nonneg dist_nonneg).1 <| by
  simp only [dist_zero_sq_eq_integral, layerCakeIntegrand_val_map]

theorem map_indicator (S : L) : (indicator S).map f = indicator (f S) := by
  ext a
  simp only [step_map, step_indicator, apply_ite f.toFun, f.map_top, f.map_bot]

theorem map_zero : (0 : RealFiltration L).map f = 0 :=
  (map_indicator f ⊥).trans (congrArg indicator f.map_bot)

theorem map_translate (c : ℝ) : (x.translate c).map f = (x.map f).translate c := rfl

theorem map_const (c : ℝ) : (const c : RealFiltration L).map f = const c := by
  rw [const, const, map_translate, map_zero]

variable {x y}

theorem IsBounded.map {R : ℝ} (h : x.IsBounded R) : (x.map f).IsBounded R :=
  ⟨const_le_iff.2 fun a ha => by rw [step_map, h.top a ha, f.map_top],
    le_const_iff.2 fun a ha => by rw [step_map, h.bot a ha, f.map_bot]⟩

theorem IsFinite.map (h : x.IsFinite) : (x.map f).IsFinite :=
  (h.image f).subset (range_comp f x.step).subset

theorem HasIntegerJumps.map {R : ℕ} (h : x.HasIntegerJumps R) : (x.map f).HasIntegerJumps R :=
  ⟨fun a => congrArg f (h.step_ceil a), h.isBounded.map f⟩

variable (x y)

theorem dist_map_le : dist (x.map f) (y.map f) ≤ dist x y := by
  have gaps (q) : levelGap (x.map f) (y.map f) q ≤ levelGap x y q := by
    simp only [levelGap]
    split_ifs <;> exact relVal_map_le f.monotone f.val_map ..
  grw [← sq_le_sq₀ dist_nonneg dist_nonneg, dist_sq_eq_integral, dist_sq_eq_integral,
    integral_mono (integrable_levelGap ..) (integrable_levelGap ..) gaps]

theorem lipschitzWith_map : LipschitzWith 1 (map f) :=
  LipschitzWith.mk_one (dist_map_le f)

theorem isNormPreservingContraction_map :
    IsNormPreservingContraction (map f) := ⟨norm_map f, dist_map_le f⟩

theorem map_smul (t : ℝ≥0) (x : RealFiltration L) : (t • x).map f = t • x.map f :=
  (isNormPreservingContraction_map f).map_smul ..

variable {x y} in
theorem inner_map_of_val_inf (h : ∀ a T, val (f (x.step a) ⊓ f T) = val (x.step a ⊓ T)) :
    ⟪x.map f, y.map f⟫ = ⟪x, y⟫ := by
  simp only [inner_eq_lovasz_lovasz, lovasz_map]
  refine congrArg (integral volume) (funext fun a => ?_)
  by_cases le : a ≤ 0 <;>
    simp [layerCakeIntegrand, le, h, f.map_top, f.map_bot, f.val_map, val_bot,
      -OrderHom.toFun_eq_coe]

variable (map_inf : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
include map_inf

theorem inner_map : ⟪x.map f, y.map f⟫ = ⟪x, y⟫ :=
  inner_map_of_val_inf f fun a b => by rw [← map_inf, f.val_map]

theorem isometry_map : Isometry (map f) := IsConeEmbedding.isometry ⟨(inner_map f · · map_inf)⟩

theorem map_coneAdd : (x ∔ y).map f = x.map f ∔ y.map f :=
  (isNormPreservingContraction_map f).map_coneAdd_of_inner_le (inner_map f x y map_inf).le

end RealFiltration
