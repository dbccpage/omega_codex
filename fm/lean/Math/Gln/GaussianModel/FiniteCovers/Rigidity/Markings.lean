import Gln.GaussianModel.FiniteCovers.Rigidity.Marks
import Gln.GaussianModel.FiniteCovers.Rigidity.Defs
import Gln.GaussianModel.FiniteCovers.Averages.Defs

noncomputable section
namespace FiniteCoverTheory.Rigid
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions MeasureTheory Function Filter Topology
open Entropy (Leads)

variable {L : Lin} [World L] {ℓ N n n' : ℕ} {R : Digits L ℓ} {Z : Flow} {ι : Type} {δ δ' : ι → Z → Controls ℓ → UnitAddCircle} {ε : ℝ}

structure IsShift (δ : ι → Z → Controls ℓ → UnitAddCircle) : Prop where
  measurable (i u) : Measurable (δ i · u)
  finitary : ∃ K : Finset ℕ, ∀ i ζ, DependsOn (δ i ζ) K

namespace IsShift

theorem zero : IsShift (0 : ι → Z → Controls ℓ → UnitAddCircle) := ⟨fun _ _ => measurable_const, ∅, fun _ _ _ _ _ => rfl⟩

theorem add (h : IsShift δ) (k : IsShift δ') : IsShift (δ + δ') :=
  let ⟨S, s⟩ := h.2; let ⟨T, t⟩ := k.2
  ⟨fun i u => (h.1 i u).add (k.1 i u), S ∪ T, fun i ζ _ _ e =>
    congrArg₂ (· + ·) (s i ζ fun _ m => e _ (by simp_all)) (t i ζ fun _ m => e _ (by simp_all))⟩

theorem fin (h : IsShift δ) (i ζ) : Finitary (δ i ζ) := h.2.imp fun _ h => h i ζ

end IsShift

namespace Frame
variable (M : Frame Z) (c : Leads R) (μ : ι → ℕ)

def read (n μ : ℕ) (ζ : Z) (x : State ℓ) : UnitAddCircle := ↑(((μ : ℝ) • M.row ζ) ⬝ᵥ vec M.D n x)

theorem read_eq (n μ ζ) (x : State ℓ) : M.read n μ ζ x = ↑(μ * M.val (vec M.D n x) ζ) := by rw [read, smul_dotProduct]; rfl

theorem dependsOn_read (n μ ζ) : DependsOn (M.read (ℓ := ℓ) n μ ζ) (digits M.D (-n) n) := fun _ _ e => by
  simp only [read, dependsOn_part _ _ _ e]

theorem plain_read (n μ ζ) : Plain (M.read (ℓ := ℓ) n μ ζ) := ⟨_, by simp, M.dependsOn_read n μ ζ⟩

theorem plain (h : IsShift δ) (n μ i ζ) : Plain fun x => M.read n μ ζ x + δ i ζ (x ∘ .inr) := (M.plain_read ..).add (plain_controls (h.fin i ζ))

variable [Fact ℓ.Prime]

def marks (N n : ℕ) (δ : ι → Z → Controls ℓ → UnitAddCircle) (i : ι) (ζ : Z) : L.SubspaceFlag := mark c N n (μ i) fun x => M.read n (μ i) ζ x + δ i ζ (x ∘ .inr)

theorem norm_marks_le (i ζ) : ‖M.marks c μ N n δ i ζ‖ ≤ 1 := norm_mark_le ..

theorem liesOn_marks {i ζ K S} (d : DependsOn (δ i ζ) K) (a : ↑(digits M.D (-n) n) ⊆ S) (b : ∀ e, digit 1 (μ i) e ∈ S) (k : ∀ j ∈ K, .inr j ∈ S) :
    LiesOn R S (M.marks c μ N n δ i ζ) :=
  liesOn_mark c (fun _ _ e => congrArg₂ (· + ·) ((M.dependsOn_read ..).mono a e) (d fun j m => e _ (k j m))) b

variable [NeZero N]

theorem d2_marks_le (h : IsShift δ) (k : IsShift δ') {i ζ} (l : ∀ u, ℓ ^ N * dist (δ i ζ u) (δ' i ζ u) ≤ ε) :
    d2 (M.marks c μ N n δ i ζ) (M.marks c μ N n δ' i ζ) ≤ perturbationRadius c ε :=
  d2_mark_le c (M.plain h ..) (M.plain k ..) fun x => by rw [dist_add_left]; exact l _

theorem exists_continuous (h : IsShift δ) (i) : ∃ (K : Finset ℕ) (u : (K → Fin ℓ) → Controls ℓ) (F : C(Z × ((K → Fin ℓ) → UnitAddCircle), Sq _)),
    ∀ ζ, .mk (M.marks c μ N n δ i ζ) = F (ζ, fun a => δ i ζ (u a)) := by
  obtain ⟨K, k⟩ := h.2
  have p (v : Z × ((K → Fin ℓ) → UnitAddCircle)) : Plain fun x => M.read n (μ i) v.1 x + v.2 (K.restrict (x ∘ .inr)) :=
    (M.plain_read ..).add ((plain_controls ⟨K, K.dependsOn_restrict⟩).map _)
  refine ⟨K, fun a j => if m : j ∈ K then a ⟨j, m⟩ else 0, ⟨_, continuous_iff_continuousAt.2 fun v => tendsto_mark (N := N) (n := n) (μ := μ i) c p (p v)
    (e := fun w => M.D * ‖(μ i : ℝ) • M.row w.1 - (μ i : ℝ) • M.row v.1‖ * (ℓ : ℝ) ^ (n : ℤ) + dist w.2 v.2)
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)) fun w x => (_root_.dist_add_add_le ..).trans (add_le_add ?_ (dist_le_pi_dist ..))⟩, fun ζ => ?_⟩
  · refine (dist_coe_le ..).trans ?_
    rw [← sub_dotProduct]; refine (abs_dot_le ..).trans ?_; gcongr; exact norm_part_le ..
  · simp only [ContinuousMap.coe_mk, marks]; congr 2; ext x; congr 1; exact k i ζ fun j m => by simp_all

theorem constantMarks (h : IsShift δ) : ConstantMarks gauss4 (M.marks c μ N n δ) := by
  refine ⟨fun i => ?_, fun _ _ => neutral_mark _ _ _ _ _, fun _ _ => mean_mark .., fun _ _ => momentLE_mark ..⟩
  obtain ⟨K, u, F, e⟩ := M.exists_continuous (N := N) (n := n) c μ h i
  simp only [SqMeasurable, e]
  exact F.continuous.comp_stronglyMeasurable (measurable_id.prodMk (measurable_pi_iff.2 fun a => h.1 i (u a))).stronglyMeasurable

theorem bddFlags_marks (h : IsShift δ) (i) : BddFlags (M.marks c μ N n δ i) := (M.constantMarks c μ h).bddFlags i

theorem continuousAt_marks (h : IsShift δ) {i ζ} (k : ∀ u, ContinuousAt (δ i · u) ζ) : ContinuousAt (fun ζ => Sq.mk (M.marks c μ N n δ i ζ)) ζ := by
  obtain ⟨K, u, F, e⟩ := M.exists_continuous (N := N) (n := n) c μ h i
  simp only [e]; exact F.continuous.continuousAt.comp (continuousAt_id.prodMk (continuousAt_pi.2 fun a => k (u a)))

theorem d2_marks_controls (h : IsShift δ) {K : Finset ℕ} {i ζ} {t : ℝ} (a : DependsOn (δ i ζ) (↑K)ᶜ) (b : DependsOn (δ' i ζ) K) (l : (√N)⁻¹ ≤ t) :
    d2 (M.marks c μ N n (δ + δ') i ζ + t • R.q (ones (K.image .inr))) (M.marks c μ N n δ i ζ + t • R.q (ones (K.image .inr))) ≤ slack c n := by
  simp only [marks, Pi.add_apply, ← add_assoc]
  exact d2_carry c (M.plain h ..) (by simp) (fun x y e => congrArg₂ (· + ·)
    (M.dependsOn_read _ _ _ fun j m => e j (by obtain ⟨_, _, _, _, _, rfl⟩ := mem_digits.1 m; simp)) (a fun j m => e _ (by simpa using m)))
    (by simpa using dependsOn_controls b) l

theorem d2_marks_level (h : IsShift δ) (k : n ≤ n') (i ζ) {t : ℝ} (l : (√N)⁻¹ ≤ t) :
    d2 (M.marks c μ N n' δ i ζ + t • R.q (ones (digits M.D n n'))) (M.marks c μ N n δ i ζ + t • R.q (ones (digits M.D n n'))) ≤
      2 * slack c n + perturbationRadius c (ℓ ^ N * (M.D * (μ i * ‖M.row ζ‖)) / ℓ ^ n) := by
  let f (x : State ℓ) : UnitAddCircle := ↑(((μ i : ℝ) • M.row ζ) ⬝ᵥ part M.D n n' x)
  have d : DependsOn f (digits M.D n n') := fun _ _ e => by simp only [f, dependsOn_part _ _ _ e]
  have a := d2_carry (n := n) (μ := μ i) c (M.plain h n (μ i) i ζ) (by simp) (fun x y e => congrArg₂ (· + ·)
    (M.dependsOn_read _ _ _ fun j m => e j (by obtain ⟨_, _, _, _, _, rfl⟩ := mem_digits.1 m; simp; omega))
    (congrArg (δ i ζ) (funext fun j => e (.inr j) (by simp)))) d l
  have b := d2_mark_level (N := N) (μ := μ i) c (M.plain h n' (μ i) i ζ) k
  have e := d2_mark_le (N := N) (n := n) (μ := μ i) (ε := ℓ ^ N * (M.D * (μ i * ‖M.row ζ‖)) / ℓ ^ n) c (M.plain h n' (μ i) i ζ)
    ((M.plain h n (μ i) i ζ).add ⟨_, by simp, d⟩) fun x => by
      rw [add_right_comm, dist_add_right, mul_div_assoc, div_eq_mul_inv]; gcongr
      refine (dist_coe_le _ (_ + _)).trans ?_
      rw [← dotProduct_add, ← dotProduct_sub, vec, vec, part_add (by omega) (by omega),
        ← part_add (a := -n') (b := -n) (by omega) (by omega), add_sub_cancel_right]
      refine (abs_dot_le ..).trans ?_
      rw [_root_.norm_smul, Real.norm_natCast]; gcongr; simpa using norm_part_le M.D (-n') (-n) x
  exact (d2_triangle _ _ _).trans ((add_le_add ((d2_add_le ..).trans ((d2_triangle _ _ _).trans (add_le_add b e))) a).trans_eq (by ring))

theorem d2_marks_push (h : IsShift δ) (h' : IsShift δ') {e : Controls ℓ → Fin M.D → ℝ} {V : ℝ} (f : Finitary e) (one : 1 ≤ V) (s : ∀ u, ‖e u‖ ≤ V)
    (k : 6 * M.D * V / ℓ ^ n ≤ ε) {i ζ}
    (l : ∀ u, ℓ ^ N * (M.D * (μ i * ‖M.row ζ‖) / ℓ ^ n + dist (δ i ζ u + ↑(μ i * M.val (e u) ζ)) (δ' i ζ u)) ≤ ε) :
    d2 (R.gate (nudge M.D n fun x => e (x ∘ .inr)) • M.marks c μ N n δ i ζ) (M.marks c μ N n δ' i ζ) ≤ perturbationRadius c ε := by
  refine d2_nudge c _ (off_box f) one (fun _ => s _) (plain_controls (h.fin i ζ)) (off_box (h.fin i ζ)) (M.plain h' ..) k fun x =>
    le_of_eq_of_le ?_ (l (x ∘ .inr))
  rw [_root_.norm_smul, Real.norm_natCast, dotProduct_add, AddCircle.coe_add, add_assoc, read, dist_add_left, add_comm (δ i ζ _), smul_dotProduct]
  rfl

end Frame
end FiniteCoverTheory.Rigid
