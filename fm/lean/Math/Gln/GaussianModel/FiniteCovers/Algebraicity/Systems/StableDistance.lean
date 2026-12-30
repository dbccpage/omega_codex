import Gln.GaussianModel.FiniteCovers.Algebraicity.Systems.FactorEmbedding
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Completion
open Shtuka₂ FiniteCoverTheory.Flags Filter Topology Lens

structure Spare where
  α : Type
  [finite : Finite α]
  [nonempty : Nonempty α]

attribute [instance] Spare.finite Spare.nonempty

instance : CoeSort Spare Type := ⟨Spare.α⟩

structure LiftableMetricFamily where
  M : Type → Type
  [metric : ∀ Ω, MetricSpace (M Ω)]
  nonempty (Ω) : Nonempty (M Ω)
  lift {Ω Γ : Type} : Lens Ω Γ → M Ω → M Γ
  dist_lift {Ω Γ} [Finite Ω] [Nonempty Ω] [Finite Γ] [Nonempty Γ] (l : Lens Ω Γ) (x y) : dist (lift l x) (lift l y) = dist x y
  lift_lift {Ω Γ Λ} [Finite Ω] [Nonempty Ω] [Finite Γ] [Nonempty Γ] [Finite Λ] [Nonempty Λ] (l : Lens Ω Γ) (x) (k : Lens Γ Λ) :
    lift k (lift l x) = lift (l.trans k) x

attribute [local instance] LiftableMetricFamily.metric

abbrev flags (S : System) : LiftableMetricFamily := ⟨S.Flag, fun _ => ⟨0⟩, flag, dist_flag, flag_flag⟩

variable {Ω Γ A B A' B' : Type} {P Q : ℕ → Type}

namespace LiftableMetricFamily
variable (M : LiftableMetricFamily)

def far (x : M.M (Ω × A)) (y : M.M (Ω × B)) : ℝ := dist (M.lift fst.right x) (M.lift snd.right y)

def off (x : M.M (Ω × A)) (y : M.M Ω) : ℝ := dist x (M.lift fst y)

def Tends (x : ∀ n, M.M (Ω × P n)) (y : M.M Ω) : Prop := Tendsto (fun n => M.off (x n) y) atTop (𝓝 0)

def IsCauchy (x : ∀ n, M.M (Ω × P n)) : Prop := ∀ ε > 0, ∃ (B : Spare) (z : M.M (Ω × B)), ∀ᶠ n in atTop, M.far (x n) z < ε

def Complete : Prop := ∀ {Ω : Type} [Finite Ω] [Nonempty Ω] {P : ℕ → Type} [∀ n, Finite (P n)] [∀ n, Nonempty (P n)]
  {x : ∀ n, M.M (Ω × P n)}, M.IsCauchy x → ∃ y, M.Tends x y

theorem far_nonneg (x : M.M (Ω × A)) (y : M.M (Ω × B)) : 0 ≤ M.far x y := dist_nonneg

theorem off_nonneg (x : M.M (Ω × A)) (y : M.M Ω) : 0 ≤ M.off x y := dist_nonneg

variable [Finite Ω] [Nonempty Ω] [Finite Γ] [Nonempty Γ] [Finite A] [Nonempty A] [Finite B] [Nonempty B] [Finite A']
  [Nonempty A'] [Finite B'] [Nonempty B'] [∀ n, Finite (P n)] [∀ n, Nonempty (P n)] [∀ n, Finite (Q n)] [∀ n, Nonempty (Q n)]

section
variable (x : M.M (Ω × A)) (z : M.M (Ω × B)) (y y' : M.M Ω)

theorem far_eq (k : Lens (Ω × A × B) Γ) :
    M.far x z = dist (M.lift (fst.right.trans k) x) (M.lift (snd.right.trans k) z) := by
  rw [far, ← M.dist_lift k, M.lift_lift, M.lift_lift]

theorem far_comm : M.far x z = M.far z x := (M.far_eq x z (of (.prodComm A B)).right).trans (dist_comm ..)

theorem far_triangle (w : M.M (Ω × A')) : M.far x w ≤ M.far x z + M.far z w := by
  rw [M.far_eq x w (snd.right : Lens _ (A × B × A')).right, M.far_eq x z (fst.right : Lens _ (A × B × A')).right,
    M.far_eq z w (snd : Lens _ (A × B × A')).right]
  exact dist_triangle ..

theorem far_lift (l : Lens Ω Γ) (a : Lens A A') (b : Lens B B') :
    M.far (M.lift (l.prod a) x) (M.lift (l.prod b) z) = M.far x z := by
  rw [M.far_eq x z (l.prod (a.prod b)), far, M.lift_lift, M.lift_lift]
  congr 2 <;> ext <;> simp

theorem far_right (b : Lens B B') : M.far x (M.lift b.right z) = M.far x z := by
  rw [M.far_eq x z b.right.right, far, M.lift_lift]
  congr 2; ext <;> simp

theorem off_lift (l : Lens Ω Γ) (a : Lens A A') : M.off (M.lift (l.prod a) x) (M.lift l y) = M.off x y := by
  rw [off, off, ← M.dist_lift (l.prod a) x, M.lift_lift, M.lift_lift]
  congr 2; ext <;> simp

theorem off_right (a : Lens A A') : M.off (M.lift a.right x) y = M.off x y := by
  rw [off, off, ← M.dist_lift a.right x, M.lift_lift]
  congr 2; ext <;> simp

theorem far_fst : M.far x (M.lift fst y : M.M (Ω × B)) = M.off x y := by
  rw [← M.off_right x y (fst : Lens A (A × B)), far, M.lift_lift]; rfl

theorem off_fst : M.off (M.lift fst y : M.M (Ω × A)) y' = dist y y' := M.dist_lift ..

theorem off_eq_far : M.off (M.lift (fst.prod .refl) z) x = M.far z x := (M.far_eq z x
  (of ⟨fun g => ((g.1, g.2.2), g.2.1), fun g => (g.1.1, g.2, g.1.2), fun _ => rfl, fun _ => rfl⟩)).symm

theorem far_le : M.far x z ≤ M.off x y + M.off z y := by
  simpa only [M.far_comm (M.lift fst y), far_fst] using M.far_triangle x (M.lift fst y : M.M (Ω × Unit)) z

theorem off_le : M.off x y ≤ M.far x z + M.off z y := by
  simpa only [far_fst] using M.far_triangle x z (M.lift fst y : M.M (Ω × Unit))

theorem dist_le : dist y y' ≤ M.off x y + M.off x y' := (M.dist_lift fst y y').ge.trans (dist_triangle_left ..)

theorem off_le_dist : M.off x y' ≤ M.off x y + dist y y' := M.dist_lift (fst : Lens Ω (Ω × A)) y y' ▸ dist_triangle ..

theorem far_le_dist (z' : M.M (Ω × B)) : M.far x z' ≤ M.far x z + dist z z' :=
  M.dist_lift (snd : Lens B (A × B)).right z z' ▸ dist_triangle ..

end

variable {M} {x x' : ∀ n, M.M (Ω × P n)} {y y' : M.M Ω}

theorem Tends.of_le {e : ℕ → ℝ} (h : Tendsto e atTop (𝓝 0)) (le : ∀ᶠ n in atTop, M.off (x n) y ≤ e n) : M.Tends x y :=
  squeeze_zero' (.of_forall fun _ => dist_nonneg) le h

theorem Tends.add {x' : ∀ n, M.M (Γ × Q n)} {y'} (h : M.Tends x y) (k : M.Tends x' y') :
    Tendsto (fun n => M.off (x n) y + M.off (x' n) y') atTop (𝓝 0) := by simpa using Tendsto.add h k

theorem Tends.const (y : M.M Ω) : M.Tends (P := P) (fun _ => M.lift fst y) y := by simp [Tends, off]

theorem Tends.lift (h : M.Tends x y) (l : Lens Ω Γ) (a : ∀ n, Lens (P n) (Q n)) :
    M.Tends (fun n => M.lift (l.prod (a n)) (x n)) (M.lift l y) := by simpa only [Tends, off_lift] using h

theorem Tends.right (h : M.Tends x y) (a : ∀ n, Lens (P n) (Q n)) : M.Tends (fun n => M.lift (a n).right (x n)) y := by
  simpa only [Tends, off_right] using h

theorem Tends.dist (h : M.Tends x y) (k : M.Tends x' y') : Tendsto (fun n => dist (x n) (x' n)) atTop (𝓝 (dist y y')) :=
  tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ => dist_nonneg)
    (fun n => M.dist_lift (fst : Lens Ω (Ω × P n)) y y' ▸ dist_dist_dist_le ..) (h.add k)

theorem Tends.unique (h : M.Tends x y) (k : M.Tends x y') : y = y' := by simpa using h.dist k

theorem Tends.cauchy (h : M.Tends x y) : M.IsCauchy x := fun _ p =>
  ⟨⟨Unit⟩, M.lift fst y, by simpa only [far_fst] using Tendsto.eventually_lt_const p h⟩

theorem isCauchy_of_le {e : ℕ → ℝ} (h : Tendsto e atTop (𝓝 0)) (le : ∀ᶠ k in atTop, ∀ᶠ n in atTop, M.far (x n) (x k) ≤ e n + e k) :
    M.IsCauchy x := fun ε p => by
  have small := h.eventually_lt_const (half_pos p)
  obtain ⟨k, a, b⟩ := (le.and small).exists
  exact ⟨⟨P k⟩, x k, (a.and small).mono fun n c => by linarith [c.1, c.2]⟩

theorem Complete.exists_off_le (h : M.Complete) {Z : Type*} {B : Z → Type} [∀ z, Finite (B z)] [∀ z, Nonempty (B z)]
    (x : ∀ z, M.M (Ω × B z)) (e : Z → ℝ) (le : ∀ z z', M.far (x z) (x z') ≤ e z + e z') (u : ℕ → Z)
    (small : Tendsto (fun n => e (u n)) atTop (𝓝 0)) : ∃ y, ∀ z, M.off (x z) y ≤ e z := by
  obtain ⟨y, k⟩ := h (isCauchy_of_le (x := fun n => x (u n)) small (.of_forall fun _ => .of_forall fun _ => le _ _))
  refine ⟨y, fun z => ge_of_tendsto' (by simpa using (small.const_add (e z)).add k) fun n => ?_⟩
  linarith [M.off_le (x z) (x (u n)) y, le z (u n)]

end LiftableMetricFamily

open LiftableMetricFamily
variable {S : System}

def box (x : S.Flag (Ω × A)) (y : S.Flag (Γ × B)) : S.Flag ((Ω × Γ) × A × B) := S.move (.prodProdProdComm ..) (S.oplus x y)

variable [Finite Ω] [Nonempty Ω] [Finite Γ] [Nonempty Γ] [Finite A] [Nonempty A] [Finite B] [Nonempty B]
  [∀ n, Finite (P n)] [∀ n, Nonempty (P n)] [∀ n, Finite (Q n)] [∀ n, Nonempty (Q n)]

theorem box_eq (x : S.Flag (Ω × A)) (y : S.Flag (Γ × B)) : box x y = (((fst.prod fst).flag x) + ((snd.prod snd).flag y)) := by
  rw [box, ← flag_of, oplus_eq, factor_flag_add, flag_flag, flag_flag]; rfl

variable {x x' : ∀ n, S.Flag (Ω × P n)} {y y' : S.Flag Ω}

namespace LiftableMetricFamily.Tends

theorem size (h : (flags S).Tends x y) : Tendsto (fun n => ‖x n‖) atTop (𝓝 (‖y‖)) := by
  simpa [dist_origin] using h.dist (.const (0 : S.Flag Ω))

theorem pair (h : (flags S).Tends x y) (k : (flags S).Tends x' y') : Tendsto (fun n => GaussianFoundations.Flag.pair (x n) (x' n)) atTop (𝓝 (GaussianFoundations.Flag.pair y y')) := by
  simp only [pair_eq]
  exact (((h.size.pow 2).add (k.size.pow 2)).sub ((h.dist k).pow 2)).div_const 2

theorem tends_add (h : (flags S).Tends x y) (k : (flags S).Tends x' y') : (flags S).Tends (fun n => (x n + x' n)) (y + y') :=
  .of_le (h.add k) (.of_forall fun n => by simp only [off, factor_flag_add]; exact dist_coneAdd_le₂ ..)

theorem box {x' : ∀ n, S.Flag (Γ × Q n)} {y'} (h : (flags S).Tends x y) (k : (flags S).Tends x' y') :
    (flags S).Tends (fun n => box (x n) (x' n)) (S.oplus y y') := by
  simp only [box_eq, oplus_eq]
  exact (h.lift fst fun _ => fst).tends_add (k.lift snd fun _ => snd)

end LiftableMetricFamily.Tends
end FiniteCoverTheory.DivisibilityMarkings.Completion
