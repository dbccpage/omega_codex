import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Statement

namespace AbsoluteGrothendieck.DepthThreeToAllJets.LeadingFormRealization₂
open AbsoluteGrothendieck.SenOperatorTraceBound
noncomputable section
variable {G K : Type} [Group G] [Field K]

def iteratedDifferenceAt₂ (l : List G) (h : G → K) (y : G) : K := dif l fun z => h (z * y)
def iteratedDifferenceDegreeLT (j : ℕ) (h : G → K) : Prop := ∀ l : List G, l.length = j → ∀ y : G, iteratedDifferenceAt₂ l h y = 0

theorem iteratedDifference_sub₂ (l : List G) : ∀ h h' : G → K, dif l (fun z => h z - h' z) = dif l h - dif l h' := by
  induction l with
  | nil => intro h h'; rfl
  | cons v l ih =>
    intro h h'
    simp only [dif]
    rw [← ih]
    congr 1
    funext y
    ring

theorem iteratedDifference_zero₂ (l : List G) : dif l (fun _ => (0 : K)) = 0 := by
  have := iteratedDifference_sub₂ l (fun _ => (0 : K)) fun _ => 0
  simpa using this

theorem iteratedDifference_add₂ (l : List G) (h h' : G → K) : dif l (fun z => h z + h' z) = dif l h + dif l h' := by
  have := iteratedDifference_sub₂ l (fun z => h z + h' z) h'
  simp only [add_sub_cancel_right] at this
  rw [show dif l h = dif l fun z => h z from rfl, this, sub_add_cancel]

theorem iteratedDifference_sum {ι : Type} (s : Finset ι) (l : List G) (h : ι → G → K) :
    dif l (fun z => ∑ i ∈ s, h i z) = ∑ i ∈ s, dif l (h i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using iteratedDifference_zero₂ l
  | insert a s ha ih => simp only [Finset.sum_insert ha, iteratedDifference_add₂, ih]

theorem iteratedDifference_append_singleton (l : List G) (v : G) : ∀ h : G → K, dif (l ++ [v]) h = dif l fun z => h (z * v) - h z := by
  induction l with
  | nil => intro h; simp [dif]
  | cons u l ih =>
    intro h
    simp only [List.cons_append, dif, ih, mul_assoc]
    congr 1
    funext y
    ring

theorem leftDifference_apply_one (l : List G) (h : G → K) : iteratedDifferenceAt₂ l h 1 = dif l h := by simp [iteratedDifferenceAt₂]

theorem leftDifference_append_singleton (l : List G) (v : G) (h : G → K) (y : G) :
    iteratedDifferenceAt₂ (l ++ [v]) h y = iteratedDifferenceAt₂ l h (v * y) - iteratedDifferenceAt₂ l h y := by
  simp only [iteratedDifferenceAt₂, iteratedDifference_append_singleton, iteratedDifference_sub₂, mul_assoc]

theorem leftDifference_right_difference (l : List G) (v : G) (h : G → K) (y : G) :
    iteratedDifferenceAt₂ l (fun w => h (w * v) - h w) y = iteratedDifferenceAt₂ l h (y * v) - iteratedDifferenceAt₂ l h y := by
  simp only [iteratedDifferenceAt₂, iteratedDifference_sub₂, mul_assoc]

theorem leftDifference_const_of_boundedDegree {j : ℕ} {h : G → K} (H : iteratedDifferenceDegreeLT (j + 1) h) {l : List G} (hl : l.length = j) (y : G) :
    iteratedDifferenceAt₂ l h y = dif l h := by
  have := H (l ++ [y]) (by simp [hl]) 1
  rwa [leftDifference_append_singleton, mul_one, sub_eq_zero, leftDifference_apply_one] at this

theorem boundedDegree_of_leftDifference_const {j : ℕ} {h : G → K} (H : ∀ l : List G, l.length = j → ∀ y, iteratedDifferenceAt₂ l h y = dif l h) :
    iteratedDifferenceDegreeLT (j + 1) h := by
  intro l hl y
  rcases l.eq_nil_or_concat with rfl | ⟨l, v, rfl⟩
  · simp at hl
  · have hl' : l.length = j := by simpa using hl
    rw [List.concat_eq_append, leftDifference_append_singleton, H l hl', H l hl', sub_self]

theorem iteratedDifferenceAt_mul_sub {j : ℕ} {h : G → K} (H : iteratedDifferenceDegreeLT (j + 2) h) {l : List G} (hl : l.length = j) (v y : G) :
    iteratedDifferenceAt₂ l h (v * y) - iteratedDifferenceAt₂ l h y = iteratedDifferenceAt₂ l h v - iteratedDifferenceAt₂ l h 1 := by
  have h1 := leftDifference_const_of_boundedDegree H (l := l ++ [v]) (by simp [hl])
  rw [← leftDifference_append_singleton, h1, ← h1 1, leftDifference_append_singleton, mul_one]

theorem boundedDegree_right_difference {j : ℕ} {h : G → K} (H : iteratedDifferenceDegreeLT (j + 1) h) (v : G) : iteratedDifferenceDegreeLT j fun w => h (w * v) - h w := by
  intro l hl y
  rw [leftDifference_right_difference, leftDifference_const_of_boundedDegree H hl, leftDifference_const_of_boundedDegree H hl, sub_self]

theorem boundedDegree_sub {j : ℕ} {h h' : G → K} (H : iteratedDifferenceDegreeLT j h) (H' : iteratedDifferenceDegreeLT j h') : iteratedDifferenceDegreeLT j fun w => h w - h' w := by
  intro l hl y
  have := iteratedDifference_sub₂ l (fun z => h (z * y)) fun z => h' (z * y)
  rw [iteratedDifferenceAt₂, this]
  exact sub_eq_zero.2 ((H l hl y).trans (H' l hl y).symm)

theorem boundedDegree_succ {j : ℕ} {h : G → K} (H : iteratedDifferenceDegreeLT j h) : iteratedDifferenceDegreeLT (j + 1) h :=
  boundedDegree_of_leftDifference_const fun l hl y => by rw [← leftDifference_apply_one, H l hl, H l hl]

variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]

omit [T2Space K] in
theorem continuous_leftDifference (l : List G) : ∀ h : G → K, Continuous h → Continuous (iteratedDifferenceAt₂ l h) := by
  induction l with
  | nil => intro h hh; exact hh.comp (continuous_const.mul continuous_id)
  | cons v l ih =>
    intro h hh
    have := ih (fun z => h (v * z) - h z) ((hh.comp (continuous_const.mul continuous_id)).sub hh)
    refine this.congr fun y => ?_
    simp only [iteratedDifferenceAt₂, dif, mul_assoc]

variable {ι : Type} {N : Subgroup G} {b : ι → G}
def generatesDenselyWithSubgroup (N : Subgroup G) (b : ι → G) : Prop := ∀ C : Set G, IsClosed C → 1 ∈ C → (∀ w ∈ C, ∀ r : ι, w * b r ∈ C) →
  (∀ w ∈ C, ∀ n ∈ N, w * n ∈ C) → ∀ v : G, v ∈ C
def continuousRightInvariant (N : Subgroup G) (h : G → K) : Prop := Continuous h ∧ ∀ w : G, ∀ n ∈ N, h (w * n) = h w

theorem iteratedDifferenceDegreeLT_succ_of_generators (hD : generatesDenselyWithSubgroup N b) {j : ℕ} {h : G → K} (hh : continuousRightInvariant N h)
    (H : ∀ r, iteratedDifferenceDegreeLT j fun w => h (w * b r) - h w) : iteratedDifferenceDegreeLT (j + 1) h := by
  refine boundedDegree_of_leftDifference_const fun l hl y => hD {y | iteratedDifferenceAt₂ l h y = dif l h} (isClosed_eq (continuous_leftDifference l h hh.1) continuous_const)
    (leftDifference_apply_one l h) (fun w hw r => ?_) (fun w hw n hn => ?_) y
  · have := H r l hl w
    rw [leftDifference_right_difference, sub_eq_zero] at this
    exact this.trans hw
  · refine Eq.trans ?_ hw
    simp only [iteratedDifferenceAt₂, ← mul_assoc, hh.2 _ n hn]

omit [T2Space K] [IsTopologicalRing K] in
theorem continuousRightInvariant_comp_mul_right [hN : N.Normal] {h : G → K} (hh : continuousRightInvariant N h) (v : G) : continuousRightInvariant N fun w => h (w * v) :=
  ⟨hh.1.comp (continuous_id.mul continuous_const), fun w n hn => by
    have := hh.2 (w * v) _ (hN.conj_mem' n hn v)
    simpa [mul_assoc] using this⟩

omit [T2Space K] [IsTopologicalGroup G] in
theorem continuousRightInvariant_sub {h h' : G → K} (hh : continuousRightInvariant N h) (hh' : continuousRightInvariant N h') : continuousRightInvariant N fun w => h w - h' w :=
  ⟨hh.1.sub hh'.1, fun w n hn => by simp only [hh.2 w n hn, hh'.2 w n hn]⟩

theorem boundedDegree_of_leading_form_eq_zero [N.Normal] (hD : generatesDenselyWithSubgroup N b) (j : ℕ) : ∀ h : G → K, continuousRightInvariant N h → iteratedDifferenceDegreeLT (j + 1) h →
    (∀ u : List ι, u.length = j → dif (u.map b) h = 0) → iteratedDifferenceDegreeLT j h := by
  induction j with
  | zero => intro h _ H h0 l hl y; rw [leftDifference_const_of_boundedDegree H hl, List.length_eq_zero_iff.1 hl]; exact h0 [] rfl
  | succ j ih =>
    intro h hh H h0
    refine iteratedDifferenceDegreeLT_succ_of_generators hD hh fun r => ih _ (continuousRightInvariant_sub (continuousRightInvariant_comp_mul_right hh _) hh) (boundedDegree_right_difference H _) fun u hu => ?_
    rw [← iteratedDifference_append_singleton, ← h0 (u ++ [r]) (by simp [hu]), List.map_append, List.map_singleton]
end
end AbsoluteGrothendieck.DepthThreeToAllJets.LeadingFormRealization₂
