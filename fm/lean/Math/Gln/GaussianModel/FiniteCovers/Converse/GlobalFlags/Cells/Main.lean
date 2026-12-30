import Gln.GaussianModel.FiniteCovers.Converse.GlobalFlags.Defs
import Gln.GaussianModel.FiniteCovers.Converse.GlobalFlags.Cells.Compositum
import Gln.GaussianModel.FiniteCovers.Converse.GlobalFlags.Cells.Congruences
import Gln.GaussianModel.Foundations.SlidingFunctions.Averages.Main
import Gln.GaussianModel.Foundations.SlidingFunctions.Box.Means

noncomputable section
namespace FiniteCoverTheory.Converse.Scene
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions Filter MeasureTheory Set Real
open GaussianFoundations.Integers (placesOver)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z Z' : Flow} (S : Scene L Z)

theorem exists_carries [Linear Z'] (q : Onto Z Z') : ∀ᶠ j : ℕ in atTop, ∀ H, Tame j H → ∃ (Y : Flow) (r : Onto Z Y) (C : FullCurve S.D Y),
    (∀ p : Nat.Primes, j < p → p ∈ C.good) ∧ ∀ o m, S.Fine q j H o m → Carries S.T.toFrobenius S.c.C.toClass r j C fun ζ => m (ζ * Z.real o) := by
  filter_upwards [S.exists_compositum q, eventually_cast_ge 1] with j h one H tame
  obtain ⟨Y, r, c, round⟩ := h H tame
  obtain ⟨C, sharp, K, energy, -, frob, good⟩ := S.curve r c.lie
  have le : (j : ℝ) ≤ 2 * j := by linarith
  refine ⟨Y, r, C, fun p l => good p (c.good l), fun o m f => ⟨f.marking, ⟨sharp, frob, fun p U u => ?_, fun g => r.surjective.forall.2 fun u => ?_,
    fun l => good _ (c.good (mod_cast le.trans_lt l)), funext energy ▸ round _ le, fun m => funext energy ▸ c.cells (by simpa using m) le⟩,
    fun _ τ => (f.const _ τ).1, ?_⟩⟩
  · simpa [frob] using S.T.isPart p (r.measurePreserving.measurable u)
  · refine ⟨_, S.c.tr u, fun _ c => ⟨S.c.square.const_alg c, S.c.square.tr_const u c⟩, fun w ψ o _ => ?_⟩
    simp only [FullCurve.moved_toCurve, Motives.Curve.copy_K, K]
    refine ⟨S.c.alg_perm.2 ((S.c.factor w).alg_K _), (S.c.tr_perm ..).trans (congrArg _ (((S.c.factor w).tr_K (r.isOpenProfile o).profile u).trans ?_))⟩
    congr 1; ext; simp [Flow.shift]
  obtain ⟨e, i, l, k⟩ := f.steady
  refine ⟨fun ζ => e (ζ * Z.real o), i.comp_mul_right _, by rwa [integral_mul_right_eq_self], fun ζ u d => ?_⟩
  obtain ⟨a, b⟩ := c.near (d.trans_lt (exp_lt_one_iff.2 (by linarith)))
  dsimp only; rw [mul_assoc, ← Z.real_comm o u, ← mul_assoc]
  refine k _ u (a.trans ?_) b
  grw [d]; rw [two_mul, neg_add, exp_add, exp_neg]; field_simp; linarith [add_one_le_exp j]

theorem avg_offset (m : Z → L.SubspaceFlag) (o t z) : S.T.avg (fun ζ => m (ζ * Z.real o)) (t + o) (z * Z.real o) = S.T.avg m t z := by
  rw [← Z.real_comm]; simp [Frobenius.avg, mul_assoc, add_comm]

theorem agree [Linear Z'] (q : Onto Z Z') : ∀ ε > 0, ∃ C : ℕ, ∀ᶠ j : ℕ in atTop, ∀ H o m, S.Fine q j H o m → ∀ t ξ, log j ^ 2 ≤ ξ + o →
    ∀ p : Nat.Primes, j < p → ∫ z in unitBand Z ξ, ∫ v, flagDist v (S.D.thick ((j : ℝ) ^ C)⁻¹ (Z.pos z - t) (p, v))
      (S.T.avg m t z) (S.T.avg m t (z * S.T.θ (p, v))) ∂placesOver S.D p ≤ ε := fun ε pos => by
  refine (Tiled.thin S.T.toFrobenius S.c.C.toClass 1).imp fun K thin => ?_
  filter_upwards [thin, S.exists_carries q, eventually_cast_ge ε⁻¹] with j thin h big H o m f t ξ far p l
  obtain ⟨Y, r, C, good, c⟩ := h H f.tame
  refine le_of_eq_of_le ?_ ((thin (c o m f) (t + o) (ξ + Z.pos (Z.real o)) (by simpa) p (good p l) 1).trans (inv_le_of_inv_le₀ pos (by simpa)))
  rw [Cells.Crossing.defect, ← Box.mean_translate]
  have e (z θ : Z) : z * Z.real o * θ = z * θ * Z.real o := by rw [mul_assoc, Z.real_comm, mul_assoc]
  simp only [Cells.Crossing.integral_onPrime, pow_one, e, avg_offset, Z.pos_mul, Z.pos_real, add_sub_add_right_eq_sub]

end FiniteCoverTheory.Converse.Scene
