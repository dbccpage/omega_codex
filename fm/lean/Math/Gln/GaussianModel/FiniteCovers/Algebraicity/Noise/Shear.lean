import Gln.GaussianModel.FiniteCovers.Algebraicity.CoverLaws.Defs
import Gln.GaussianModel.FiniteCovers.Algebraicity.Shtukas.Counting.DitheredReadings
open scoped FiniteCoverTheory.Flags

noncomputable section
set_option linter.unusedSectionVars false
namespace FiniteCoverTheory.Shtuka₂.System
open FiniteCoverTheory.Flags Shtuka₂.Count DivisibilityMarkings

def pi (S : System) {Ω : Type} (y : ℕ → S.Flag Ω) : ∀ n, S.Flag (Fin n → Ω)
  | 0 => 0
  | n + 1 => S.move (Fin.snocEquiv fun _ => Ω) (S.oplus (y n) (pi S y n))

def sheared (S : System) {Ω A : Type} [AddCommGroup A] (f : Ω → A) (y : S.Flag Ω) (z : S.Flag A) : ℝ :=
  dist (S.move (gate f) (S.oplus y z)) (S.oplus y z)

def _root_.FiniteCoverTheory.DivisibilityMarkings.addGate {A B : Type} [AddCommGroup A] [AddCommGroup B] (g : A →+ B) : A × B ≃+ A × B :=
  { gate g with map_add' x y := by simp [gate, add_add_add_comm] }

@[simp] theorem _root_.FiniteCoverTheory.DivisibilityMarkings.addGate_apply_eq_shear {A B : Type} [AddCommGroup A] [AddCommGroup B] (g : A →+ B) (x : A × B) :
    addGate g x = (x.1, x.2 + g x.1) := rfl

variable (S : System) {Ω Γ A B : Type} [Finite Ω] [Nonempty Ω] [Finite Γ] [Nonempty Γ] [AddCommGroup A] [Finite A]
  [AddCommGroup B] [Finite B] (f g : Ω → A) (y y' : S.Flag Ω) (z z' : S.Flag A)

theorem sheared_nonneg : 0 ≤ S.sheared f y z := dist_nonneg

@[simp] theorem sheared_zero : S.sheared (fun _ => 0) y z = 0 := by
  rw [sheared, show gate (fun _ : Ω => (0 : A)) = .refl _ from Equiv.ext (by simp), move_refl, dist_self]

theorem sheared_add_le : S.sheared (fun x => f x + g x) y z ≤ S.sheared f y z + S.sheared g y z :=
  moved_le (gate f) (gate g) (by simp [add_assoc]) _

theorem sheared_neg : S.sheared (fun x => -f x) y z = S.sheared f y z := by
  rw [sheared, show gate (fun x => -f x) = (gate f).symm from Equiv.ext (by simp [sub_eq_add_neg])]
  exact moved_symm _ _

theorem sheared_sum_le {ι : Type*} (s : Finset ι) (f : ι → Ω → A) :
    S.sheared (fun x => ∑ j ∈ s, f j x) y z ≤ ∑ j ∈ s, S.sheared (f j) y z := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons j s _ ih => simp only [Finset.sum_cons]; grw [sheared_add_le, ih]

theorem sheared_le : S.sheared f y z ≤ S.sheared f y' z' + 2 * (dist y y' + dist z z') := by
  have := dist_triangle4 (S.move (gate f) (S.oplus y z)) (S.move (gate f) (S.oplus y' z')) (S.oplus y' z') (S.oplus y z)
  rw [dist_move, dist_comm (S.oplus y' z')] at this
  unfold sheared
  linarith [S.dist_oplus_le y y' z z']

theorem sheared_dil (t : ℝ) : S.sheared f ((t : ℝ) • y) ((t : ℝ) • z) = max t 0 * S.sheared f y z := by
  rw [sheared, ← dil_oplus, move_dil, dist_dil_all, sheared]

theorem sheared_move (e : Γ ≃ Ω) (w : S.Flag Γ) : S.sheared f (S.move e w) z = S.sheared (fun x => f (e x)) w z :=
  moved_slide_comp e f w z

theorem sheared_move_right (e : A ≃+ B) : S.sheared (fun x => e (f x)) y (S.move e z) = S.sheared f y z := by
  have := moved_move (S := S) ((Equiv.refl Ω).prodCongr (e : A ≃ B)) (gate f) (g' := gate fun x => e (f x)) (by simp) (S.oplus y z)
  rwa [move_oplus, move_refl] at this

theorem sheared_whole {a b : ℝ} (le : b ≤ a) : S.sheared f (S.whole Ω a) (S.whole A b) = 0 := by
  have c := (isChart_bot (Ω := Ω)).sum (isChart_bot (Ω := A))
  rw [sheared, dist_eq_zero, Spaces.whole, Spaces.whole, S.oplus_chart _ _ isChart_bot isChart_bot, S.move_chart _ _ c]
  refine S.chart_congr (c.comap _) c fun t x x' => ?_
  have : t ≤ b → t ≤ a := (·.trans le)
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Unique.forall_iff (α := Unit)]
  change (_ → x.1 = x'.1) ∧ (_ → x.2 - f x.1 = x'.2 - f x'.1) ↔ (_ → x.1 = x'.1) ∧ (_ → x.2 = x'.2)
  exact and_congr_right fun h => forall_congr' fun k => by rw [h (this k), sub_left_inj]

theorem sheared_quot {H : AddSubgroup A} {H' : AddSubgroup B} {g : A →+ B} (le : ∀ x ∈ H, g x ∈ H') :
    S.sheared g (S.quot H) (S.quot H') = 0 := by
  rw [sheared, dist_eq_zero, oplus_quot]
  refine (S.move_quot _ (addGate g)).trans (congrArg _ (AddSubgroup.ext fun x => ?_))
  rw [AddSubgroup.mem_map_equiv]
  change x.1 ∈ H ∧ x.2 - g x.1 ∈ H' ↔ x.1 ∈ H ∧ x.2 ∈ H'
  exact and_congr_right fun h => by rw [sub_eq_add_neg, H'.add_mem_cancel_right (neg_mem (le _ h))]

variable (Y Y' : ℕ → S.Flag Ω) (Z : ℕ → S.Flag A) (n : ℕ)

theorem pi_congr {Y Y' : ℕ → S.Flag Ω} {n} (h : ∀ j < n, Y j = Y' j) : S.pi Y n = S.pi Y' n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pi, pi, h n n.lt_succ_self, ih fun j k => h j (by omega)]

@[simp] theorem pi_zero : S.pi (fun _ => (0 : S.Flag Ω)) n = 0 := by induction n <;> simp [pi, *]

@[simp] theorem pi_whole (b : ℝ) : S.pi (fun _ => S.whole Ω b) n = S.whole _ b := by
  induction n with
  | zero =>
    have : ‖S.whole (Fin 0 → Ω) b‖ = 0 := by simpa using S.size_whole_sq (Ω := Fin 0 → Ω) b
    exact (GaussianFoundations.Flag.norm_eq_zero.1 this).symm
  | succ n ih => simp [pi, ih]

theorem len_pi : GaussianFoundations.Flag.mean (S.pi Y n) = ∑ j ∈ .range n, GaussianFoundations.Flag.mean (Y j) := by
  induction n <;> simp [pi, Finset.sum_range_succ_comm, *]

theorem dil_pi (t : ℝ) : ((t : ℝ) • S.pi Y n) = S.pi (fun j => ((t : ℝ) • Y j)) n := by
  induction n with
  | zero => simp [pi]
  | succ n ih => rw [pi, pi, ← move_dil, dil_oplus, ih]

theorem dist_pi_le : dist (S.pi Y n) (S.pi Y' n) ≤ ∑ j ∈ .range n, dist (Y j) (Y' j) := by
  induction n with
  | zero => simp [pi]
  | succ n ih => grw [pi, pi, dist_move, dist_oplus_le, ih, Finset.sum_range_succ_comm]

theorem move_pi (e : ℕ → Ω ≃ Γ) :
    S.move (.piCongrRight fun j : Fin n => e j) (S.pi Y n) = S.pi (fun j => S.move (e j) (Y j)) n := by
  induction n with
  | zero => simp [pi]
  | succ n ih =>
    rw [pi, pi, ← ih, ← move_oplus, move_move, move_move]
    congr 1
    ext x j
    induction j using Fin.lastCases <;> simp

variable (h : S.Exact)
include h

theorem sheared_add_add_le : S.sheared f (y + y') (z + z') ≤ S.sheared f y z + S.sheared f y' z' := by
  rw [sheared, ← S.oplus_add_oplus₂ _ _ _ _ h, move_add₂]
  exact dist_coneAdd_le₂ ..

theorem sheared_fst (w : S.Flag Γ) : S.sheared (fun x => f x.1) (S.oplus y w) z = S.sheared f y z := moved_slide_fst h f w y z
theorem sheared_snd (w : S.Flag Γ) : S.sheared (fun x => f x.2) (S.oplus w y) z = S.sheared f y z := moved_slide_snd h f w y z

theorem sheared_inl (w : S.Flag B) : S.sheared (fun x => (f x, 0)) y (S.oplus z w) = S.sheared f y z := by
  have := moved_move (S := S) (.prodAssoc Ω A B) ((gate f).prodCongr (.refl B)) (g' := gate fun x => (f x, 0)) (by simp)
    (S.oplus (S.oplus y z) w)
  rwa [S.oplus_assoc _ _ h, moved, moved, move_oplus, move_refl, S.dist_oplus_left _ _ _ h] at this

theorem sheared_inr (w : S.Flag B) : S.sheared (fun x => (0, f x)) y (S.oplus w z) = S.sheared f y z := by
  rw [← S.sheared_inl f y z h w, ← S.oplus_comm z w]
  exact S.sheared_move_right (fun x => (f x, (0 : B))) y _ .prodComm

theorem sheared_comp_le (g : A →+ B) (w : S.Flag B) :
    S.sheared (fun x => g (f x)) y w ≤ 2 * (S.sheared f y z + S.sheared g z w) := by
  have a := S.sheared_le (fun x => addGate g (f x, 0)) y y (S.oplus z w) (S.move (addGate g) (S.oplus z w))
  have b := S.sheared_add_le (fun x => addGate g (f x, 0)) (fun x => -(f x, 0)) y (S.oplus z w)
  rw [sheared_move_right, S.sheared_inl _ _ _ h, dist_self, dist_comm] at a
  rw [sheared_neg, S.sheared_inl _ _ _ h] at b
  simp only [addGate_apply_eq_shear, Prod.neg_mk, Prod.mk_add_mk, add_neg_cancel, neg_zero, add_zero, zero_add, S.sheared_inr _ _ _ h] at a b
  change _ ≤ _ + 2 * S.sheared g z w at a
  linarith

theorem pi_add_pi : (S.pi Y n + S.pi Y' n) = S.pi (fun j => (Y j + Y' j)) n := by
  induction n with
  | zero => simp [pi]
  | succ n ih => rw [pi, pi, pi, ← move_add₂, S.oplus_add_oplus₂ _ _ _ _ h, ih]

theorem pair_pi : GaussianFoundations.Flag.pair (S.pi Y n) (S.pi Y' n) - GaussianFoundations.Flag.mean (S.pi Y n) * GaussianFoundations.Flag.mean (S.pi Y' n) =
    ∑ j ∈ .range n, (GaussianFoundations.Flag.pair (Y j) (Y' j) - GaussianFoundations.Flag.mean (Y j) * GaussianFoundations.Flag.mean (Y' j)) := by
  induction n with
  | zero => simp [pi]
  | succ n ih =>
    simp only [pi, pair_move, len_move, len_oplus, S.pair_oplus _ _ _ _ h, Finset.sum_range_succ, ← ih]
    ring

theorem pi_oplus (W : ℕ → S.Flag Γ) : S.move (.arrowProdEquivProdArrow (Fin n) (fun _ => Ω) fun _ => Γ)
    (S.pi (fun j => S.oplus (Y j) (W j)) n) = S.oplus (S.pi Y n) (S.pi W n) := by
  induction n with
  | zero => simp [pi]
  | succ n ih =>
    rw [pi, pi, pi, ← move_oplus, ← S.oplus_oplus_comm (Y n) (W n) h, ← ih]
    conv_rhs => rw [← S.move_refl (S.oplus (Y n) (W n)), ← move_oplus]
    simp only [move_move]
    congr 1
    ext x j <;> induction j using Fin.lastCases <;> simp

theorem sheared_eval (j : Fin n) : S.sheared (fun x => f (x j)) (S.pi Y n) z = S.sheared f (Y j) z := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    rw [pi, sheared_move]
    induction j using Fin.lastCases with
    | last => simpa using S.sheared_fst f (Y n) z h (S.pi Y n)
    | cast j => simpa using (S.sheared_snd _ (S.pi Y n) z h (Y n)).trans (ih j)

theorem sheared_pi_le (f : Ω → Fin n → A) : S.sheared f y (S.pi Z n) ≤ ∑ j : Fin n, S.sheared (f · j) y (Z j) := by
  induction n with
  | zero => rw [show f = fun _ => 0 from Subsingleton.elim .., sheared_zero]; simp
  | succ n ih =>
    let e : A × (Fin n → A) ≃+ (Fin (n + 1) → A) :=
      .symm { (Fin.snocEquiv fun _ : Fin (n + 1) => A).symm with map_add' _ _ := rfl }
    have a := S.sheared_move_right (fun x => e.symm (f x)) y (S.oplus (Z n) (S.pi Z n)) e
    have b := S.sheared_add_le (fun x => (0, fun j : Fin n => f x j.castSucc)) (fun x => (f x (.last n), 0)) y (S.oplus (Z n) (S.pi Z n))
    simp only [AddEquiv.apply_symm_apply] at a
    grw [S.sheared_inl _ _ _ h, S.sheared_inr _ _ _ h, ih] at b
    simp only [Prod.mk_add_mk, zero_add, add_zero] at b
    rw [Fin.sum_univ_castSucc]
    exact a.trans_le b

theorem flag_pi {T : System} (r : S.Hom T) : r.flag (S.pi Y n) = T.pi (fun j => r.flag (Y j)) n := by
  induction n with
  | zero => simp [pi]
  | succ n ih => rw [pi, pi, r.flag_move, r.flag_oplus _ _ h, ih]

end FiniteCoverTheory.Shtuka₂.System
