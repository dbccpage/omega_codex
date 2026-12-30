import Gln.GaussianModel.AllRanks.Variety.Sections
import Gln.GaussianModel.AllRanks.Variety.CommonDenominators
import Gln.GaussianModel.AllRanks.Variety.Cover.GradedFamilies

noncomputable section
namespace FormsAsCovers.Powers
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Set Function Filter Topology MulOpposite
open Submodule (span subset_span span_le)
open scoped Pointwise

variable {K F α : Type} [OpField K] [OpField F] [Consts K F] {S P N : Set F} {s t : F} {Λ c : ℝ}

section
variable (K)

inductive Generated (S : Set F) : F → Prop
  | mem {s : F} : s ∈ S → Generated S s
  | const (a : K) : Generated S (emb K F a)
  | copy (g : 𝔖) {s : F} : Generated S s → Generated S (g • s)
  | add {s t : F} : Generated S s → Generated S t → Generated S (s + t)
  | mul {s t : F} : Generated S s → Generated S t → Generated S (s * t)
  | inv {s t : F} : Generated S s → t * s = 1 → Generated S t
  | lim {x : ℕ → F} {s : F} : (∀ n, Generated S (x n)) → Tendsto x atTop (𝓝 s) → Generated S s

def Generates (S : Set F) : Prop := ∀ s, Generated K S s

end

variable (K) in
def drift (Λ : ℝ) (P : Set F) (s : F) : ℝ := excess K Λ (tens {s} P) (od '' P)

theorem drift_eq : drift K Λ P s = excess K Λ ((ev s * ·) '' (od '' P)) (od '' P) := by rw [drift, tens, image_singleton, singleton_mul]

theorem drift_copy (g : 𝔖) : drift K Λ P (g • s) = drift K Λ P s := by simpa only [drift, image_singleton] using excess_tens_copy (K := K) (Λ := Λ) g {s} P P

theorem drift_move (J) : drift K Λ P (move J s) = drift K Λ P s := by
  obtain ⟨g, e⟩ := exists_move_on J (countable_singleton s)
  rw [e s rfl, drift_copy]

theorem drift_le_of_mem (m : s ∈ span Kᵐᵒᵖ N) : drift K Λ P s ≤ excess K Λ (tens N P) (od '' P) :=
  excess_le_of_span (tens_subset_span (singleton_subset_iff.2 m) subset_span) subset_span

theorem drift_add : drift K Λ P (s + t) ≤ drift K Λ P s + drift K Λ P t :=
  (drift_le_of_mem (N := {s} ∪ {t}) (add_mem (subset_span (by simp)) (subset_span (by simp)))).trans (by rw [tens, image_union, union_mul]; exact excess_union ..)

theorem drift_mul : drift K Λ P (s * t) ≤ drift K Λ P s + drift K Λ P t := by
  simp only [drift_eq]
  grw [excess_triangle _ ((ev s * ·) '' (od '' P)), ← excess_lmul (ev s) ((ev t * ·) '' _), add_comm]
  simp [image_image, mul_assoc]

theorem drift_le_add_norm (t) : drift K Λ P s ≤ ‖s - t‖ + drift K Λ P t := by
  conv_lhs => rw [← sub_add_cancel s t]
  refine drift_add.trans (add_le_add ?_ le_rfl)
  rw [drift_eq, show ‖s - t‖ = ‖ev (s - t)‖ by simp [-map_sub]]
  refine (excess_le le_rfl ?_).trans_eq (zero_add _)
  have : span Kᵐᵒᵖ ((ev (s - t) * ·) '' (od '' P)) ≤ span Kᵐᵒᵖ (od '' P) ⊔ ideal K (ev (s - t)) :=
    span_le.2 (image_subset_iff.2 fun _ _ => Submodule.mem_sup_right (mem_ideal.2 (dvd_mul_right ..)))
  exact (Rk.mono_left this).trans (by simp)

theorem drift_inv (f : P.Finite) (e : t * s = 1) (l : 0 < Λ) (o : 1 ≤ c) : drift K Λ P t ≤ excess K (Λ * c) P ∅ + (c + 1) * drift K Λ P s := by
  have c0 := one_pos.trans_le o
  have back : (ev t * ·) '' ((ev s * ·) '' (od '' P)) = od '' P := by simp [image_image, ← mul_assoc, ← map_mul, e]
  have a := excess_lmul (K := K) (Λ := Λ) (ev t) (od '' P) ((ev s * ·) '' (od '' P))
  have b := excess_lmul (K := K) (Λ := Λ * c) (ev t) ((ev s * ·) '' (od '' P)) ∅
  have d := excess_union_le (K := K) (Λ := Λ * c) (od '' P) ((ev s * ·) '' (od '' P)) ∅
  have o' : excess K (Λ * c) (od '' P) ∅ = excess K (Λ * c) P ∅ := by simpa only [image_empty] using! excess_move (K := K) (Λ := Λ * c) GaussianFoundations.TestsBoundedBy.odd f finite_empty
  simp only [back, image_empty, union_empty] at a b d
  rw [union_comm] at d
  rw [drift_eq, drift_eq, ← o']
  have u := excess_add_le (K := K) l c0 (od '' P) ((ev s * ·) '' (od '' P))
  have v : excess K (Λ * c) ((ev s * ·) '' (od '' P)) (od '' P) ≤ excess K Λ ((ev s * ·) '' (od '' P)) (od '' P) :=
    excess_mono (le_mul_of_one_le_right l.le o) subset_rfl subset_rfl
  generalize (ev s * ·) '' (od '' P) = A, (ev t * ·) '' (od '' P) = B at a b d u v ⊢
  generalize od '' P = Q at a b d u v ⊢
  linear_combination a + c * b + u + (c + 1) * (d + v)

theorem excess_le_sum_drift (N : Finset F) : excess K Λ (tens N P) (od '' P) ≤ ∑ s ∈ N, drift K Λ P s := by
  refine le_trans (excess_mono le_rfl ?_ subset_rfl) (excess_biUnion N (tens {·} P) _)
  rintro _ ⟨_, ⟨s, m, rfl⟩, _, p, rfl⟩
  exact mem_iUnion₂.2 ⟨s, m, mul_mem_mul ⟨s, rfl, rfl⟩ p⟩

variable {l : Filter α} {P : α → Set F} {Λ : α → ℝ} (good : ∀ᶠ a in l, (P a).Finite ∧ 0 < Λ a) (tight : ∀ ε > 0, ∃ c ≥ 1, ∀ᶠ a in l, excess K (Λ a * c) (P a) ∅ ≤ ε)
include good tight

theorem Generated.eventually_drift_le {G : Type} [OpField G] [Consts K G] {S : Set G} {s} (m : Generated K S s) (f : G →ₒ F) (const : ∀ a, f (emb K G a) = emb K F a)
    (h : ∀ s ∈ S, ∀ ε > 0, ∀ᶠ a in l, drift K (Λ a) (P a) (f s) ≤ ε) : ∀ ε > 0, ∀ᶠ a in l, drift K (Λ a) (P a) (f s) ≤ ε := by
  induction m with intro ε e
  | mem m => exact h _ m ε e
  | const a => exact .of_forall fun _ => (drift_le_of_mem (N := 1) (by simpa [const] using (span Kᵐᵒᵖ (1 : Set F)).smul_mem (op a) (subset_span Set.one_mem_one))).trans (by
      rw [one_tens]; exact (excess_le (y := 0) (le_of_lt e) (by simp)).trans_eq (by simp))
  | copy g _ ih => simpa only [map_smul, drift_copy] using ih ε e
  | add _ _ a b => filter_upwards [a _ (half_pos e), b _ (half_pos e)] with _ a b; grw [map_add, drift_add, a, b, add_halves]
  | mul _ _ a b => filter_upwards [a _ (half_pos e), b _ (half_pos e)] with _ a b; grw [map_mul, drift_mul, a, b, add_halves]
  | @inv s t _ one ih =>
    obtain ⟨c, o : 1 ≤ c, few⟩ := tight _ (half_pos e)
    filter_upwards [good, few, ih (ε / 2 / (c + 1)) (by positivity)] with _ g a b
    grw [drift_inv (s := f s) g.1 (by rw [← map_mul, one, map_one]) g.2 o, a, b, mul_div_cancel₀ _ (by positivity), add_halves]
  | @lim x s _ t ih =>
    obtain ⟨n, near⟩ := (Metric.tendsto_nhds.1 t _ (half_pos e)).exists
    exact (ih n _ (half_pos e)).mono fun _ a => by grw [drift_le_add_norm (f (x n)), a, ← map_sub, f.rank_map, ← dist_eq_norm', near.le, add_halves]

theorem Generates.eventually_le {G : Type} [OpField G] [Consts K G] {S N : Set G} (gen : Generates K S) (f : G →ₒ F) (const : ∀ a, f (emb K G a) = emb K F a)
    (h : ∀ s ∈ S, ∀ ε > 0, ∀ᶠ a in l, drift K (Λ a) (P a) (f s) ≤ ε) (fin : N.Finite) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ a in l, excess K (Λ a) (tens (f '' N) (P a)) (od '' P a) ≤ ε := by
  obtain ⟨M, eq⟩ := (fin.image f).exists_finset_coe
  obtain ⟨δ, d, lt⟩ := exists_pos_mul_lt e M.card
  refine ((eventually_all_finset M).2 fun s m => ?_).mono fun a h => eq ▸ (excess_le_sum_drift M).trans ((Finset.sum_le_card_nsmul _ _ δ h).trans (by simpa using lt.le))
  obtain ⟨s, -, rfl⟩ := eq.le m
  exact (gen s).eventually_drift_le good tight f const h δ d

end FormsAsCovers.Powers
