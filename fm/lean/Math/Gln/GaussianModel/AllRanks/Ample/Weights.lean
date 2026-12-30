import Gln.GaussianModel.AllRanks.Ample.Frames
import Gln.GaussianModel.AllRanks.Ample.RaisingModulus
noncomputable section
namespace Grand.Ample.Inner
open Limit Tube Entry Matrix
variable {n j : ℕ}

def Finer.Lowers {N N' : Window} (h : Finer N N') (B' : AtomicBall n N') (B : AtomicBall n N) : Prop :=
  ∃ j, ∃ f : FramedBall n N' j, f.ball = B' ∧ (h.frame f).ball = B

def Early {N : Window} (r : ℝ) (B : AtomicBall n N) : Prop := B.q'.trace ≤ 1 ∧ ∀ j (f : FramedBall n N j), f.ball = B → ∀ a, len f a ≤ r → a.1 = 0

section
variable {N : Window} {r r' : ℝ} {B : AtomicBall n N}
theorem Early.mono (h : Early r B) (l : r' ≤ r) : Early r' B := ⟨h.1, fun j f e a k => h.2 j f e a (k.trans l)⟩

theorem early_zero (r) : Early r (0 : AtomicBall n N) := ⟨by simp, fun j f e a _ => by
  obtain rfl : j = 0 := congrArg AtomicBall.rank e
  exact Subsingleton.elim ..⟩

theorem not_early (hn : n ≠ 0) (H : B.HeightLE r) : ¬Early (2 * r ^ 2) B := fun e => by
  obtain ⟨f, rfl, H⟩ := H
  simpa using e.2 n f rfl (Pi.single ⟨0, by omega⟩ 1, 0) ((len_le ..).trans (by rw [quad_gram_eq]; simpa using H.length_le (Pi.single ⟨0, by omega⟩ 1)))

theorem measurable_finsum {J : Type} [Countable J] {g : J → ℝ → ℝ} (h : ∀ k, Measurable (g k)) : Measurable fun a => ∑ᶠ k, g k a := by
  classical
  have m : MeasurableSet {a | ∃ s : Finset J, ∀ k, g k a ≠ 0 → k ∈ s} := by measurability
  convert (Measurable.tsum (L := .unconditional J) h).indicator m with a
  rw [Set.indicator_apply]
  split_ifs with k
  · exact let ⟨s, k⟩ := k; (tsum_eq_finsum (s.finite_toSet.subset k)).symm
  · exact finsum_of_infinite_support fun f => k ⟨f.toFinset, fun _ => f.mem_toFinset.2⟩
end

variable {ι κ X : Type} {R ε ℓ M b r : ι → ℝ} {T : ι → Set X} {N N' : ι → Window} {χ : ∀ i, AtomicBall n (N i) → ℝ}

namespace Record
variable {A : Alg R ε T} {B : ∀ i, X → AtomicBall n (N i)} {B' : ∀ i, X → AtomicBall n (N' i)} {fine : ∀ i, Finer (N i) (N' i)}

theorem sum (h : Record A (fun i => 64 * M i ^ 8) B') (low : ∀ i, ∀ x ∈ T i, (fine i).Lowers (B' i x) (B i x)) (hd : ∀ i, (N i).den ≤ M i) (hn : ∀ i, n ≤ M i)
    (hb : Bounded R b) (le : ∀ i, b i ≤ M i) {F : ι → Coord n → ℝ} (hF : ∀ i, OnFrames (b i) (F i)) (d : ∀ i, Datum n (N i)) :
    A.Mem fun i x => (d i).sum (F i) (B i x) := by
  classical
  have M1 (i) := (one_le_den (N i)).trans (hd i)
  let w (i) (c : Matrix (Fin n) (Fin n) (ZMod (N' i).size)) (t) : ℝ := if ⟨t, c⟩ ∈ Datum.reps n (N' i) ∧ ((fine i).datum ⟨t, c⟩).atoms = (d i).atoms then 1 else 0
  refine (Alg.Mem.sum (m := fun i c x => w i c (B' i x).tors * Datum.sum ⟨(B' i x).tors, c⟩ (F i) (B' i x))
    (((h.size.pow n).pow n).congr fun i => by rw [← Fintype.card_congr Matrix.of]; simp) fun c =>
    (h.tors (fun i => by linarith [one_le_pow₀ (n := 8) (M1 i)]) _ (.const 1) fun i _ => by dsimp only [w]; split_ifs <;> simp).mul
    (h.frame (fun i => (fine i).den ▸ hd i) hn hb le hF c)).congr fun i x m => ?_
  have ap := (h.apart i x m).mono (ℓ' := 2 * M i ^ 2) (by have := M1 i; gcongr <;> norm_num)
  obtain ⟨j, f, e, e'⟩ := low i x m
  rw [← e] at ap ⊢; rw [← e']
  rcases ne_or_eq j n with k | rfl
  · simp only [Datum.sum_of_rank (B := f.ball) _ _ k, Datum.sum_of_rank (B := ((fine i).frame f).ball) _ _ k]; simp
  simp only [Datum.sum_ball, AtomicBall.tors_ball, mul_finsum]
  rw [sum_finsum_comm _ _ fun c _ => (ap.unique (fun _ v e => ((hF i).height v e).mono (le i)) c).finite.subset (Function.support_mul_subset_right _ _)]
  refine finsum_congr fun γ => ?_
  obtain ⟨⟨t, c⟩, ⟨u, v⟩, one⟩ := (f.datum.turn γ).existsUnique_rep
  obtain rfl : f.tors = t := (Datum.atoms_eq_iff.1 v).1
  have : (((fine i).frame f).datum.turn γ).atoms = ((fine i).datum ⟨f.tors, c⟩).atoms := by rw [← (fine i).datum_congr v, Finer.datum_turn]; rfl
  rw [Fintype.sum_eq_single c fun c' => not_imp_comm.1 fun k => congrArg Datum.cell
    (one ⟨f.tors, c'⟩ ⟨(ite_ne_right_iff.1 (left_ne_zero_of_mul k)).1.1, (ite_ne_right_iff.1 (right_ne_zero_of_mul k)).1⟩)]
  simp only [w, u, v, this, true_and, ↓reduceIte, boole_mul]; rfl

theorem cut (h : Record A (fun _ => 1) B') (low : ∀ i, ∀ x ∈ T i, (fine i).Lowers (B' i x) (B i x)) (hr : Bounded R r) (r1 : ∀ i, 1 ≤ r i) :
    A.Mem fun i x => cut (r i) (B i x) := by
  have θ := h.theta (F := fun i _ u b _ => annulus (r i ^ 2 * (b + ‖u‖ ^ 2))) (fun _ _ _ _ _ _ _ _ a =>
    have m := (a.quad.add a.norm_sq).smul (hr.pow 2)
    (m.smul (.const 2)).hat.mul ((Alg.Mem.const (.const 1)).sub (m.smul (.const 32)).hat))
    fun i _ _ _ _ k => lt_of_not_ge fun l => k (annulus_eq_zero (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (r1 i)) l))
  have o := h.tors (fun _ => le_rfl) (fun i t => ((fine i).order t)⁻¹) (.const 1) fun i t => by
    rw [abs_inv]; exact inv_le_one_of_one_le₀ (((fine i).one_le_order t).trans (le_abs_self _))
  refine (((Alg.Mem.finsum fun k => h.blur k k).div fun i => one_le_pow₀ (n := 2) (r1 i)).hat.mul ((o.mul θ).smul (.const 2)).hat).congr fun i x m => ?_
  obtain ⟨j, f, e, e'⟩ := low i x m
  rw [cut_eq (by linarith [r1 i]), ← e, ← e', (eq_inv_mul_iff_mul_eq₀ (by linarith [(fine i).one_le_order f.tors])).2 ((fine i).theta f _).symm]; rfl
end Record

theorem onFrames_mono {b b' : ℝ} {f : Coord n → ℝ} (h : OnFrames b f) (l : b ≤ b') : OnFrames b' f :=
  ⟨h.smooth, fun v k m => (h.le v k m).trans l, fun v e => (h.height v e).mono l⟩

theorem weight_mem (h : Weight R N χ) (size : Bounded R fun i => ((N i).size : ℝ)) : ∃ ℓ, Bounded R ℓ ∧
    ∀ {N' : ι → Window} (fine : ∀ i, Finer (N i) (N' i)) {X ε} {T : ι → Set X} {A : Alg R ε T} {B : ∀ i, X → AtomicBall n (N i)} {B'},
      Record A ℓ B' → (∀ i, ∀ x ∈ T i, (fine i).Lowers (B' i x) (B i x)) → A.Mem fun i x => χ i (B i x) := by
  induction h with
  | const hb => exact ⟨_, .const 0, fun _ _ _ _ _ _ _ _ _ => .const hb⟩
  | cut hr r1 => exact ⟨_, .const 1, fun _ _ _ _ _ _ _ h low => h.cut low hr r1⟩
  | @frames J s d f b hb hs hf =>
    refine ⟨fun i => 64 * max (max ((N i).size : ℝ) n) |b i| ^ 8, by fun_prop, fun fine X ε T A B B' h low => ?_⟩
    refine (Alg.Mem.sum (m := fun i (k : Option (s i)) x => (k.elim ⟨⊥, 0⟩ (d i ·)).sum (k.elim (fun _ => 0) (f i ·)) (B i x)) (by simpa using hs.add (.const 1)) fun k =>
      ?_).congr fun i x _ => ?_
    · refine h.sum (F := fun i => (k i).elim (fun _ => 0) (f i ·)) low (fun i => (den_le_size _).trans (by simp)) (by simp) hb.abs (by simp) (fun i => ?_)
        fun i => (k i).elim ⟨⊥, 0⟩ (d i ·)
      rcases k i with _ | k
      exacts [⟨fun _ => contDiffAt_const, by simp, by simp⟩, onFrames_mono (hf i k k.2) (le_abs_self _)]
    · beta_reduce; rw [Fintype.sum_option, ← Finset.sum_coe_sort (s i)]
      exact add_eq_right.2 (of_not_not fun k => let ⟨_, _, _, h⟩ := Datum.exists_of_sum_ne k; h rfl)
  | add _ _ u v =>
    obtain ⟨a, ha, u⟩ := u; obtain ⟨b, hb, v⟩ := v
    exact ⟨_, ha.max hb, fun fine _ _ _ _ _ _ h low => (u fine (h.mono (by simp)) low).add (v fine (h.mono (by simp)) low)⟩
  | mul _ _ u v =>
    obtain ⟨a, ha, u⟩ := u; obtain ⟨b, hb, v⟩ := v
    exact ⟨_, ha.max hb, fun fine _ _ _ _ _ _ h low => (u fine (h.mono (by simp)) low).mul (v fine (h.mono (by simp)) low)⟩

theorem weight_early (h : Weight R N χ) (hn : n ≠ 0) : ∃ r a, Bounded R r ∧ Bounded R a ∧ ∀ i B, Early (r i) B → χ i B = a i := by
  induction h with
  | const hb => exact ⟨_, _, .const 0, hb, fun _ _ _ => rfl⟩
  | @cut r hr r1 =>
    refine ⟨_, _, .const 1, .const 1, fun i B e => cut_eq_one (by linarith [r1 i]) (moderate_mono ?_ one_pos (r1 i))⟩
    obtain ⟨j, f, rfl⟩ := B.exists_frame
    exact (moderate_ball f one_pos).2 ⟨by simpa using e.1, fun a k => by simpa using le_of_not_ge fun l => k ((len_eq_zero f).2 (e.2 j f rfl a l))⟩
  | @frames J s d f b hb hs hf =>
    refine ⟨fun i => 2 * b i ^ 2, _, by fun_prop, .const 0, fun i B e => Finset.sum_eq_zero fun k m => of_not_not fun ne => ?_⟩
    obtain ⟨x, p, rfl, u⟩ := Datum.exists_of_sum_ne ne
    exact not_early hn ((Datum.heightLE_ball _ p).2 ⟨1, by simpa using (hf i k m).height p.toValid u⟩) e
  | add _ _ u v =>
    obtain ⟨r, a, hr, ha, u⟩ := u; obtain ⟨s, b, hs, hb, v⟩ := v
    exact ⟨_, _, hr.max hs, ha.add hb, fun i B e => congrArg₂ _ (u i B (e.mono (by simp))) (v i B (e.mono (by simp)))⟩
  | mul _ _ u v =>
    obtain ⟨r, a, hr, ha, u⟩ := u; obtain ⟨s, b, hs, hb, v⟩ := v
    exact ⟨_, _, hr.max hs, ha.mul hb, fun i B e => congrArg₂ _ (u i B (e.mono (by simp))) (v i B (e.mono (by simp)))⟩

theorem weight_measurable (h : Weight R N χ) (i) (B : AtomicBall n (N i)) : Measurable fun a => χ i (B.move a) := by
  induction h with
  | const hb => exact measurable_const
  | cut hr r1 => exact measurable_cut (one_pos.trans_le (r1 i)) B
  | add _ _ u v => exact u.add v
  | mul _ _ u v => exact u.mul v
  | @frames J s d F b hb hs hF =>
    refine Finset.measurable_sum _ fun k m => ?_
    obtain ⟨j, f, rfl⟩ := B.exists_frame
    rcases ne_or_eq j n with e | rfl
    · simp [Datum.sum_of_rank (B := (f.move _).ball) _ _ e]
    have : Countable (Matrix (Fin j) (Fin j) ℤ) := Matrix.of.symm.injective.countable
    have : Countable (GL (Fin j) ℤ) := Units.val_injective.countable
    simp only [AtomicBall.move_ball, Datum.sum_ball]
    refine measurable_finsum fun γ => .ite (.const ((f.datum.turn γ).atoms = _)) (continuous_iff_continuousAt.2 fun a =>
      ((hF i k m).smooth ((f.move a).proper.act γ).toValid).continuousAt.comp (f := fun a => (f.move a).coords.act γ) ?_).measurable measurable_const
    have e (a) : (f.move a).coords.act γ = .mk (f.coords.act γ).g 0 0 + Real.exp (-2 * a) • .mk 0 (f.coords.act γ).q 0 + Real.exp (2 * a) • .mk 0 0 f.q' := by
      ext1 <;> simp [FramedBall.move, BallForms.flow]
    simp only [e]; fun_prop

theorem weight_comp (h : Weight R N χ) (e : κ → ι) {S : κ → ℝ} (l : Bounded S fun k => R (e k)) : Weight S (fun k => N (e k)) fun k => χ (e k) := by
  induction h with
  | const hb => exact .const ((hb.comp e).trans l)
  | cut hr r1 => exact .cut ((hr.comp e).trans l) fun _ => r1 _
  | frames s d f hb hs hf => exact .frames (fun k => s (e k)) (fun k => d (e k)) (fun k => f (e k)) ((hb.comp e).trans l) ((hs.comp e).trans l) fun _ => hf _
  | add _ _ u v => exact u.add v
  | mul _ _ u v => exact u.mul v

theorem basic_comp (h : Basic R N χ) (e : κ → ι) {S : κ → ℝ} (l : Bounded S fun k => R (e k)) : Basic S (fun k => N (e k)) fun k => χ (e k) :=
  let ⟨_, hr, p, m⟩ := h.moderate; ⟨(h.size.comp e).trans l, weight_comp h.weight e l, _, (hr.comp e).trans l, fun _ => p _, fun _ => m _⟩

theorem SmoothCells.measurable {F : ∀ i, (N i).Cell n → Profile n} (h : SmoothCells R F) (i) (B : AtomicBall n (N i)) :
    Measurable fun a => thetaOf (F i) (B.move a) := by
  classical
  refine measurable_theta (fun x b p => (continuous_iff_continuousAt.2 fun s => ?_).measurable) B
  obtain ⟨j, f, rfl⟩ := B.exists_frame
  let A := Alg.lipschitz (ε := fun _ => 0) R (fun _ => {a : ℝ | |a| ≤ |s| + 1}) (by simp) (by simp) fun a b t => |b - a| ≤ t
  have m : A.Mem fun _ a => a := ⟨.of_bounded (.const (|s| + 1)) fun _ _ _ l _ m => le_trans m l, .of_forall fun _ _ _ _ _ _ _ _ _ d => by nlinarith⟩
  have ex (c : ℝ) : A.Mem fun _ a => Real.exp (c * a) := by
    simpa using (m.smul (.const c)).mul_exp (fun _ => zero_le_one) (.const (Real.exp (|c| * (|s| + 1)))) fun _ a (m : |a| ≤ _) => by
      grw [one_mul, le_abs_self (c * a), abs_mul, m]
  obtain ⟨M, -, -, H⟩ := (h (Function.update 0 i x.2) (A := A) (u := fun _ _ => x.1) (q := fun _ a => Real.exp (2 * a) • f.q')
    ⟨fun _ => .const (.const _), (ex (-2)).mul (.const (.const b)), fun k l => (ex 2).mul (.const (.const (f.q' k l))), fun _ _ _ => by positivity,
      fun _ _ _ => f.q'_nonneg.smul (Real.exp_nonneg _)⟩).2.out
  refine continuousAt_of_locally_lipschitz one_pos (M i) fun a d => ?_
  simpa [FramedBall.move, BallForms.flow, Real.dist_eq] using H i s (by simp) a (sub_le_iff_le_add'.1 ((abs_sub_abs_le_abs_sub a s).trans d.le)) _ (abs_nonneg _) le_rfl
end Grand.Ample.Inner
