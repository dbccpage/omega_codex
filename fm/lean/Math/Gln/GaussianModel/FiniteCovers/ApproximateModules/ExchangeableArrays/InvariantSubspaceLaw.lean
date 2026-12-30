import Gln.GaussianModel.Foundations.LargeExtensions.Roots.DirectImage

noncomputable section
namespace FiniteCoverTheory.ApproximateModules.Arrays
open GaussianFoundations GaussianFoundations.Galois Set MeasureTheory
open scoped ENNReal

variable {F : Lin} [Tensor F] {T A : Type} [MeasurableSpace T] [MeasurableSpace A] {u : Label F T} {X Y : F.Sub Unit} {V : Set T} (i : u.Inv X)

def part : Measure T := (Roots.exists_measure i).choose

theorem part_apply (v : MeasurableSet V) : part i V = .ofReal (rk (X ⊓ u V)) := by simpa [part] using (Roots.exists_measure i).choose_spec V v
theorem part_real (v : MeasurableSet V) : (part i).real V = rk (X ⊓ u V) := by simp [Measure.real, part_apply i v]

theorem part_le : part i ≤ u.law := Measure.le_iff.2 fun V v => by
  rw [part_apply i v, ← ofReal_measureReal, ← u.rk_eq v]; gcongr; exact inf_le_right

instance : IsFiniteMeasure (part i) := isFiniteMeasure_of_le _ (part_le i)

theorem lintegral_part_le {f g : T → ℝ} (m : Measurable g) : ∫⁻ t, .ofReal (f t) ∂part i ≤ ∫⁻ t, .ofReal (g t) ∂part i + ∫⁻ t, ‖f t - g t‖ₑ ∂u.law := by
  grw [← lintegral_mono' (part_le i) le_rfl, ← lintegral_add_left m.ennreal_ofReal]
  refine lintegral_mono fun t => ?_
  grw [← Real.ofReal_le_enorm, ← ENNReal.ofReal_add_le]; simp

theorem map_part (i : u.Inv (X ⊓ Y)) {f g : T → A} {m n} {S : Set Site} (o : (u.map f m).In (On S)) (o' : (u.map g n).In (On Sᶜ)) (x : On S X) (y : On Sᶜ Y)
    {μ ν : Measure A} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (a : ∀ V, MeasurableSet V → μ V = .ofReal (rk (X ⊓ u.map f m V)))
    (b : ∀ V, MeasurableSet V → ν V = .ofReal (rk (Y ⊓ u.map g n V))) : (part i).map (fun t => (f t, g t)) = μ.prod ν := by
  refine (Measure.prod_eq fun V W v w => ?_).symm
  rw [Measure.map_apply (m.prodMk n) (v.prod w), mk_preimage_prod, part_apply i ((m v).inter (n w)), u.inter (m v) (n w), a V v, b W w,
    ← ENNReal.ofReal_mul (by simp), ← (On.indep_compl ((On _).inf x (o V)) ((On _).inf y (o' W))).rk_inf, u.map_apply v, u.map_apply w, inf_inf_inf_comm]

end FiniteCoverTheory.ApproximateModules.Arrays
