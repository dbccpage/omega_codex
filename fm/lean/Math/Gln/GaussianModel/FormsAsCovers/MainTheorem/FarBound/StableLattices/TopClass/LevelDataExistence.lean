import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.StableLattices.TopClass.StripPath
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.BoundReduction
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.GlobalPolarisation.WallExistence

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Far.Steady
open Grand Filter NumberField FormsAsCovers.Graph FormsAsCovers.Infinity.Pole
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Tests.Hecke (Good)
open Wild (orders)
attribute [-simp] Grand.Chain.val_apply
open Main (Given Choices)
open _root_.FormsAsCovers.Summit.Far.Boxes
open scoped NNReal

variable {G : Given} {C : Choices G} {P : Type} [Divisors P] {N d : ℕ} [NeZero N] [NeZero d] (ℓ : Good G.n N) (s : ℝ) {φ : Exponent (base G.n)} (mem : φ ∈ Long.flats C.classes)

set_option maxHeartbeats 800000 in
theorem isTamed_quaternion_locus : Boxes.IsTamed C.T.bases.K' (C.pr · |>.det) {p | IsQuaternion (C.pr p).det ∧ 0 < C.classes.V (Exact.place C.k (-s) p)} := by
  obtain ⟨M, polar⟩ := Scales.isPolar C.T.bases.hi C.T.bases.two C.T.bases.rot' C.classes.outer (C.classes.bell.smooth.of_le (by simp))
    (fun _ ne => (C.classes.bell.near ne).trans (by linarith [C.classes.small.2])) C.classes.bell.le
  exact (Boxes.isTamed_pole polar).move (b := (C.pr · |>.det)) (ρ := Exact.place C.k (-s)) (Exact.shrink _ (-s)).1 (fun _ => rfl)
    fun p m => ⟨(isQuaternion_scale C.T.bases.hi C.T.bases.two (-s) (C.pr p)).2 m.1, m.2⟩

theorem slow_le {p : C.T.P} (pos : 0 < C.classes.V (Exact.place C.k (-s) p)) : (C.pr p).det.mirror.z ≤ 2 * Real.exp (-s) * (C.pr p).det.z := by
  suffices (Exact.scale (-s) (C.pr p)).det.mirror.z ≤ 2 * (Exact.scale (-s) (C.pr p)).det.z by
    rw [Summit.Near.scale_mirror, show (Exact.scale (-s) (C.pr p)).det.z = (C.pr p).det.z from Grand.Chain.smul_z .., Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at this
    exact this.trans_eq (by ring)
  obtain fin | inf := Joint.Five.legs C.classes _ pos
  · exact fin.2.trans_le (mul_nonneg zero_le_two (Grand.Chain.z_nonneg _))
  exact Infinity.True.Base.mirror_le inf ((C.classes.bell.near (right_ne_zero_of_mul ((add_pos_of_pos_of_nonneg (mul_pos four_pos (mul_pos two_pos pos))
    (mul_nonneg (add_nonneg C.tube_family.nonneg zero_le_four) (Grand.Chain.z_nonneg _))).trans_le (C.classes.outer.strict.pole.choose_spec.2 _ inf).1).ne')).trans (by linarith [C.classes.small.2]))

variable (C) in
def stripExponentsAt : Set (Exponent (base G.n)) := letI γ := (Exact.shrink (base G.n) (-s)).1⁻¹; ⋃ φ ∈ Long.flats C.classes, ⋃ a : ℕ, needs ℓ (γ • (4⁻¹ : ℝ) • φ) (γ • (a / 2 : ℝ) • thetaUnit _ 0) ∅

theorem countable_stripExponentsAt : (stripExponentsAt C ℓ s).Countable := (Long.countable_flats _).biUnion fun _ _ => Set.countable_iUnion fun _ => (finite_needs _).countable

theorem both_legs (p : C.T.P) (pos : 0 < C.classes.V (Exact.place C.k (-s) p)) : IsFinite (C.pr p).det ∨ IsQuaternion (C.pr p).det := (Joint.Five.legs C.classes _ pos).imp
  (fun h => have z : (C.pr p).det.z = 0 := (Chain.smul_z ..).symm.trans h.1; ⟨z, ((slow_le s pos).trans_eq (mul_eq_zero_of_right _ z)).antisymm (Chain.z_nonneg _)⟩)
  (isQuaternion_scale C.T.bases.hi C.T.bases.two _ (C.pr p)).1

set_option maxHeartbeats 1000000 in
include mem in
theorem exists_leads {X : Summit.Model P d} (w : Fibres.FactorWithLines C.pr C.total X) (guides) {b : Far.Scales.Band P} (chains : IsChains fun p => (C.pr (w.σ p)).det)
    (eq : b.z = C.fast ∘ w.σ ∧ b.V = C.classes.V ∘ Exact.place C.k (-s) ∘ w.σ) : ∃ S : Set (Exponent (base G.n)), (S.Finite ∧ S ⊆ stripExponentsAt C ℓ s ∪ guided ℓ guides) ∧
    ∀ {A : C.chained.counted.Atlas} {small} (Y : A.model.Over)
      {ord : reached A →+ P → ℝ}, (∀ φ : smalls A small, ord (ofSmall φ).1 = orders (fun p => (C.pr (w.σ p)).det) φ) → S ⊆ smalls A small → (∀ p, ∃ q, ∀ φ, ord φ q = (torusOf A).ord φ p) →
      ∃ (r : Line.PrimeToPointPath Y (small.V.comap (reached A).subtype) ord (torusOf A).ord (cond · nowhere (reference ℓ chains eq.1))) (ν : r.Node ℓ (C.pr <| w.σ ·) guides) (T : Strip _)
        (B : Foot T (torusOf A)), Leads ν B ∧ r.wide false = whole ℓ (fun p => (C.pr (w.σ p)).det) ∧ Long.flat w s φ = (2 : ℝ) • ord T.y ∧
        (∀ j i, ∃ ψ, ord (T.cut j i) = orders (fun p => (C.pr (w.σ p)).det) ψ) ∧
        ∀ {Z : P → ℝ}, (∃ a, ∀ p, Z p ≤ a * (b.z p + max (-Exact.Theta.theta (Exact.scale (-s) (C.pr (w.σ p)))) 0)) → ∃ c : ℝ≥0, Z ≤ (c : ℝ) • (b.z + (T.core ord 0)⁻) := by
  have linear (c : Chain (base G.n)) (a : ℝ) (φ) : c.val (a • φ) = a * c.val φ := map_smul c.G a φ.val
  obtain ⟨a, a0, K, course⟩ := exists_course ℓ C.T.bases.hi C.T.bases.two C.classes.outer C.classes.bell (C.pr · |>.det_fixed) (Exact.place C.k (-s)) (Exact.shrink _ (-s)) (fun _ => rfl)
    (y := (4⁻¹ : ℝ) • φ) (let ⟨k, l⟩ := Long.le_of_mem_flats C.classes mem; ⟨k / 2, fun p h => by rw [linear]; linarith! only [l p h]⟩) ⟨_, fun _ => slow_le s⟩
  refine ⟨_, ⟨finite_needs guides, fun _ m => (m.elim (.inl <| .inl ·) (.imp_left (.inr <| .inl ·)) : _ ∈ needs ℓ _ _ ∅ ∨ _).imp_left fun m =>
    Set.mem_biUnion mem (Set.mem_iUnion.2 ⟨a, m⟩)⟩, fun {A small} Y ord same sub onto => (course.exists_strip_path guides (σ := w.σ) (both_legs s) (isTamed_quaternion_locus s) chains eq Y same sub onto).imp fun r =>
    .imp fun ν => .imp fun T => .imp fun B ⟨leads, wide, dets, y, i, θ⟩ => ⟨leads, wide, funext fun p => ?_,
      fun j i => (dets j i).elim fun ψ e => ⟨ψ, (congrArg (ord ·.1) e).symm.trans (same ψ)⟩, fun ⟨k, le⟩ => ⟨⟨|k| * (1 ⊔ (a / 2 : ℝ)⁻¹), by positivity⟩, fun p => (le p).trans ?_⟩⟩⟩
  · rw [y]; change 2⁻¹ * _ = 2 * Chain.val _ _
    rw [← Chain.smul_val, linear, ← mul_assoc]; exact congrArg₂ _ (by norm_num) rfl
  have z := leads.cuts.nonneg p
  have e : ord (T.u i) p = a / 2 * Exact.Theta.theta (Exact.scale (-s) (C.pr (w.σ p))) := (congrFun θ p).trans ((Chain.smul_val ..).symm.trans (linear ..))
  obtain ⟨u, v⟩ := Strip.le_core.1 (le_refl (T.core ord 0 p))
  obtain ⟨x, x0⟩ : -T.core ord 0 p ≤ (T.core ord 0)⁻ p ∧ 0 ≤ (T.core ord 0)⁻ p := max_le_iff.1 le_rfl
  change _ ≤ |k| * (1 ⊔ (a / 2 : ℝ)⁻¹) * (b.z p + (T.core ord 0)⁻ p)
  rw [mul_assoc, mul_add (_ ⊔ _)]
  refine mul_le_mul (le_abs_self k) (add_le_add (le_mul_of_one_le_left z le_sup_left) (max_le ?_ (by positivity))) (by positivity) (abs_nonneg k)
  grw [← le_max_right, le_inv_mul_iff₀ a0]; push_cast at u; linarith only [u, v i, x, e]

end FormsAsCovers.Summit.Far.Steady
