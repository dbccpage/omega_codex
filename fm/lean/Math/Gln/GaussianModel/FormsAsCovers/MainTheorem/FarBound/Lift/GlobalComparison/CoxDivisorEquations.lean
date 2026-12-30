import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.GlobalComparison.GlobalPart
import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.IsomorphismClasses

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Far.Lift.Wider
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport GenericFibreTheory.Rational Robustness.Ranks Filter 
open FormsAsCovers.Shear (sec)
open Language.Thick (coh)
open scoped Grand.GradedComplexes

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  [NeZero r] {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {A : Rich 𝔸} {P : Type} (K : FormsAsCovers.Tests.Cox 𝔸 P) {g p : G}
  {𝒰 : Set (Chart A)}

theorem flattens_form (mem : K.form p ∈ Submonoid.closure (Chart.u '' 𝒰)) (pos : 0 ≤ K.ord g) (le : K.ord g ≤ K.ord p) : Flattens 𝒰 (K.form g) :=
  ⟨_, mem, Dvd.intro _ (K.form_sub pos le), fun n _ => ⟨K.form ((n : ℝ)⁻¹ • g), Dvd.intro _ (K.form_sub (g := (n : ℝ)⁻¹ • g) (by rw [map_smul]; positivity)
    (by rw [map_smul]; exact (smul_le_of_le_one_left pos n.cast_inv_le_one).trans le)), rfl⟩⟩

theorem Flattens.mul {y z : Axes.Form 𝒜} : Flattens 𝒰 y → Flattens 𝒰 z → Flattens 𝒰 (y * z)
  | ⟨_, m, a, h⟩, ⟨_, i, b, k⟩ => ⟨_, mul_mem m i, mul_dvd_mul a b, fun n pos => let ⟨p, a, e⟩ := h n pos; let ⟨q, b, f⟩ := k n pos; ⟨p * q, mul_dvd_mul a b, by simp [e, f]⟩⟩

theorem flattens_unit {y : Axes.Form 𝒜} (unit : IsUnit y) (h : ∀ n > (0 : ℕ), ∃ p : Axes.Form 𝒜, IsUnit p ∧ p.g = (n : ℝ)⁻¹ • y.g) : Flattens 𝒰 y :=
  ⟨1, one_mem _, unit.dvd, fun n pos => (h n pos).imp fun _ => .imp_left (·.dvd)⟩

theorem hasRoots_form {c : Chart A} (pos : 0 ≤ K.ord g) (e : c.u = K.form g) (h : ∀ n > (0 : ℕ), ∃ d : Chart A, d.u = K.form ((n : ℝ)⁻¹ • g)) : HasRoots c :=
  (eventually_gt_atTop 0).frequently.mono fun n p => (h n p).imp fun _ k => by
    rw [k, e, ← K.form_smul (by rw [map_smul]; positivity), smul_inv_smul₀ (by positivity)]

end FormsAsCovers.Summit.Far.Lift.Wider
