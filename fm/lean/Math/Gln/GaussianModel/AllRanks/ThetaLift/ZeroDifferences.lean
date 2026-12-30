import Gln.GaussianModel.AllRanks.ThetaLift.WhittakerCoefficient

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Grand.Edge
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology
open MeasureTheory hiding integral
open RamanujanBound.Cusp.Bounded (Grows spread)
open Module (finrank)
open scoped ENNReal
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {f : GA n E → ℂ} {s : ℂ}

theorem eventually_compact (g : GA n E) : ∀ᶠ p in cofinite, comp p g ∈ maximalCompact n p := by
  simp only [Bounded.mem_maximalCompact, eventually_all]
  exact fun i j => (g i j).2.2.and (g⁻¹ i j).2.2

theorem unramified_right {v x} (u : IsUnramified v f) (o : comp v x ∈ maximalCompact n v) : IsUnramified v fun g => f (g * x) := fun k p g => by
  have := u _ (mul_mem (mul_mem (inv_mem o) p) o) (g * x)
  rwa [mul_assoc g, mul_matrixAt x, mul_assoc _ k, mul_inv_cancel_left, mul_inv_cancel_right, ← mul_assoc] at this

theorem isZero_translate (h : ∀ F, IsBruhat F → IsZero f F s) (x : GA n E) (F) (b : IsBruhat F) : IsZero (fun g => f (g * x)) F s := by
  obtain ⟨Z, d, z, σ, e⟩ := h _ (b.slide 1 x⁻¹)
  refine ⟨fun z => power z x⁻¹ * Z z, by unfold power; fun_prop, by simp [z], σ, fun z l => ?_⟩
  dsimp only
  rw [e z l, ← integral_mul_right_eq_self _ x, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun g => ?_)
  simp only [← Units.val_mul, one_mul, mul_inv_cancel_right, ← mul_assoc, power, ← Complex.exp_add, detPos_inv, detPos_mul]
  congr 3; push_cast; ring

theorem not_zeros (l : 2 ≤ n) (c : IsCuspForm f) (d : ∀ s, Grows s f) (u : ∀ᶠ p in cofinite, IsUnramified p f) (a : ∀ F, IsBruhat F → IsZero f F s)
    (b : ∀ F, IsBruhat F → IsZero f F (s - 1)) : False := by
  have : NeZero n := .of_gt l
  obtain ⟨x, ne⟩ := Function.ne_iff.1 (Whittaker.whittaker_ne c one_ne_zero)
  have small : IsSmall fun g => f (g * x) := ⟨(IsCusp.of_cuspidal c.continuous c.left c.cuspidal).translate x, fun s => grows_translate (d s) x⟩
  obtain ⟨Φ, B, z⟩ := small.exists_lift_ne (c.continuous.comp (continuous_mul_const x)) ((u.and (eventually_compact x)).mono fun _ h => unramified_right h.1 h.2)
    (by simpa [whittaker] using ne) s
  exact z (small.lift_of_zeros l (isZero_translate a x) (isZero_translate b x) B)

end Grand.Edge
