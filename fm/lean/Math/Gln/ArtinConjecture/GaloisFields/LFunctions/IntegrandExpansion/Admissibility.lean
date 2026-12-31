import Gln.ArtinConjecture.GaloisFields.LFunctions.IntegrandExpansion.IteratedDifference
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.GroupExpansionBounds
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam)

abbrev ParametricGroupFunctions (B : Base) (Y : Type) := (Y → ℂ) × List (B.Form × (Y → ℂ))

def evalParametricGroup {Y : Type} (y : Y) (g : ParametricGroupFunctions B Y) : Grp B := (g.1 y, ev y g.2)

def Sm' {Y : Type} (V : Set Y) (g : ParametricGroupFunctions B Y) : Prop := ∀ a ∈ g.2, ∀ y ∈ V, (a.2 y).re < 5 / 4 * W.ι i

def IsAdmissibleGroupList {Y : Type} (P : (Y → ℂ) → Prop) (V : Set Y) (L : List (ParametricGroupFunctions B Y)) : Prop :=
  (∀ g ∈ L, P g.1 ∧ (∀ y ∈ V, 0 ≤ (g.1 y).re) ∧
    ∀ a ∈ g.2, W.Pool c i a.1 ∧ P a.2 ∧ ∀ y ∈ V, W.ι i / 2 < (a.2 y).re ∧ (a.2 y).re < 2 * W.ι i) ∧
  L.Pairwise fun g g' => (Sm' W i V g ∨ Sm' W i V g') ∧ ∀ y ∈ V, 4 * W.ι i ≤ (g.1 y).re + (g'.1 y).re

def RegularOnAdmissibleGroupLists (H : List (Grp B) → ℂ) (n : ℕ) (b : ℝ) : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] [FirstCountableTopology Y] (V : Set Y) (L : List (ParametricGroupFunctions B Y)), L.length = n →
    IsAdmissibleGroupList W c i (fun f => ContinuousOn f V) V L →
    ContinuousOn (fun y => H (L.map (evalParametricGroup y))) V ∧ ∀ y ∈ V, ‖H (L.map (evalParametricGroup y))‖ ≤ b

def IsHolomorphicInGroups (H : List (Grp B) → ℂ) (n : ℕ) : Prop :=
  ∀ (U : Set ℂ) (L : List (ParametricGroupFunctions B ℂ)), IsOpen U → L.length = n → IsAdmissibleGroupList W c i (fun f => DifferentiableOn ℂ f U) U L →
    DifferentiableOn ℂ (fun y => H (L.map (evalParametricGroup y))) U

def cg (Y : Type) (g : Grp B) : ParametricGroupFunctions B Y := (fun _ => g.1, g.2.map fun a => (a.1, fun _ : Y => a.2))

def IsNarrowGroupList (pre : List (Grp B)) : Prop :=
  (∀ g ∈ pre, 0 ≤ g.1.re ∧ Nar W c i g.2) ∧ pre.Pairwise fun g g' => 4 * W.ι i ≤ g.1.re + g'.1.re

variable {W c i}

theorem re_alpha_eq_four_mul_iota (θ : ℝ) : (al W i θ).re = 4 * W.ι i := by simp [al]

theorem evalGroup_cg {Y : Type} (y : Y) (g : Grp B) : evalParametricGroup y (cg Y g) = g := by
  simp [evalParametricGroup, cg, ev_const]

theorem map_cg {Y : Type} (y : Y) (pre : List (Grp B)) : (pre.map (cg Y)).map (evalParametricGroup y) = pre := by
  simp [Function.comp_def, evalGroup_cg]

theorem sm_cg {Y : Type} {V : Set Y} {g : Grp B} (h : Nar W c i g.2) : Sm' W i V (cg Y g) := by
  intro a ha y _
  obtain ⟨ξ, hξ, rfl⟩ := List.mem_map.1 ha
  exact (h.1 ξ hξ).2.2

theorem cons_cg (hι : 0 < W.ι i) {Y : Type} {P : (Y → ℂ) → Prop} (hP : ∀ z, P fun _ => z) {V : Set Y}
    {pre : List (Grp B)} (hpre : IsNarrowGroupList W c i pre) {g₀ : ParametricGroupFunctions B Y} (hα : P g₀.1) (h0 : ∀ y ∈ V, 0 ≤ (g₀.1 y).re)
    (h4 : ∀ g ∈ pre, ∀ y ∈ V, 4 * W.ι i ≤ g.1.re + (g₀.1 y).re)
    (hg : ∀ a ∈ g₀.2, W.Pool c i a.1 ∧ P a.2 ∧ ∀ y ∈ V, W.ι i / 2 < (a.2 y).re ∧ (a.2 y).re < 2 * W.ι i) :
    IsAdmissibleGroupList W c i P V (pre.map (cg Y) ++ [g₀]) := by
  refine ⟨fun g hgm => ?_, List.pairwise_append.2 ⟨List.pairwise_map.2 (hpre.2.imp_of_mem fun {a a'} ha ha' h =>
    ⟨Or.inl (sm_cg (hpre.1 a ha).2), fun y _ => h⟩), List.pairwise_singleton _ _, fun g hgm g' hg' => ?_⟩⟩
  · rcases List.mem_append.1 hgm with h | h
    · obtain ⟨g, hg', rfl⟩ := List.mem_map.1 h
      refine ⟨hP _, fun _ _ => (hpre.1 g hg').1, fun a ha => ?_⟩
      obtain ⟨ξ, hξ, rfl⟩ := List.mem_map.1 ha
      obtain ⟨h1, h2, h3⟩ := (hpre.1 g hg').2.1 ξ hξ
      exact ⟨h1, hP _, fun _ _ => ⟨h2, h3.trans (by linarith)⟩⟩
    · rw [List.mem_singleton.1 h]; exact ⟨hα, h0, hg⟩
  · obtain ⟨g, hgp, rfl⟩ := List.mem_map.1 hgm
    rw [List.mem_singleton.1 hg']
    exact ⟨Or.inl (sm_cg (hpre.1 g hgp).2), fun y hy => h4 g hgp y hy⟩

theorem isAdmissibleGroupList_append_singleton (hι : 0 < W.ι i) {Y : Type} {P : (Y → ℂ) → Prop} {V : Set Y}
    {pre : List (ParametricGroupFunctions B Y)} (hpre : IsAdmissibleGroupList W c i P V pre) {g₀ : ParametricGroupFunctions B Y} (hα : P g₀.1) (h4 : ∀ y ∈ V, (g₀.1 y).re = 4 * W.ι i)
    (hg : ∀ a ∈ g₀.2, W.Pool c i a.1 ∧ P a.2 ∧ ∀ y ∈ V, W.ι i / 2 < (a.2 y).re ∧ (a.2 y).re < 5 / 4 * W.ι i) :
    IsAdmissibleGroupList W c i P V (pre ++ [g₀]) := by
  refine ⟨fun g hgm => ?_, List.pairwise_append.2 ⟨hpre.2, List.pairwise_singleton _ _, fun g hgm g' hg' => ?_⟩⟩
  · rcases List.mem_append.1 hgm with h | h
    · exact hpre.1 g h
    · rw [List.mem_singleton.1 h]
      exact ⟨hα, fun y hy => by rw [h4 y hy]; linarith, fun a ha => ⟨(hg a ha).1, (hg a ha).2.1, fun y hy =>
        ⟨((hg a ha).2.2 y hy).1, ((hg a ha).2.2 y hy).2.trans (by linarith)⟩⟩⟩
  · rw [List.mem_singleton.1 hg']
    exact ⟨Or.inr fun a ha y hy => ((hg a ha).2.2 y hy).2, fun y hy => by
      rw [h4 y hy]; linarith [(hpre.1 g hgm).2.1 y hy]⟩

theorem isAdmissibleGroupList_comp {Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y'] {V : Set Y} {V' : Set Y'}
    {pre : List (ParametricGroupFunctions B Y)} (h : IsAdmissibleGroupList W c i (fun f => ContinuousOn f V) V pre) {q : Y' → Y} (hq : ContinuousOn q V')
    (hm : Set.MapsTo q V' V) :
    IsAdmissibleGroupList W c i (fun f => ContinuousOn f V') V' (pre.map fun g => (g.1 ∘ q, g.2.map fun a => (a.1, a.2 ∘ q))) := by
  refine ⟨fun g hg => ?_, List.pairwise_map.2 (h.2.imp fun {a a'} h' => ⟨?_, fun y hy => h'.2 _ (hm hy)⟩)⟩
  · obtain ⟨g, hg', rfl⟩ := List.mem_map.1 hg
    refine ⟨(h.1 g hg').1.comp hq hm, fun y hy => (h.1 g hg').2.1 _ (hm hy), fun a ha => ?_⟩
    obtain ⟨a, ha', rfl⟩ := List.mem_map.1 ha
    obtain ⟨h1, h2, h3⟩ := (h.1 g hg').2.2 a ha'
    exact ⟨h1, h2.comp hq hm, fun y hy => h3 _ (hm hy)⟩
  · refine h'.1.imp ?_ ?_ <;>
    · intro hs a ha y hy
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      exact hs b hb _ (hm hy)

variable {H : List (Grp B) → ℂ} {n : ℕ} {b : ℝ}

theorem iteratedDifferenceContinuity_of_admissible (hι : 0 < W.ι i) (hC : RegularOnAdmissibleGroupLists W c i H n b) : ∀ (k : ℕ) {Y : Type} [TopologicalSpace Y]
    [FirstCountableTopology Y] {V : Set Y} {pre : List (ParametricGroupFunctions B Y)}, pre.length + k = n →
    IsAdmissibleGroupList W c i (fun f => ContinuousOn f V) V pre → IteratedDifferenceContinuity W c i k V (fun y gs => H (pre.map (evalParametricGroup y) ++ gs)) b := by
  intro k
  induction k with
  | zero => intro Y _ _ V pre hn hp; simpa [IteratedDifferenceContinuity] using hC Y V pre (by simpa using hn) hp
  | succ k ih =>
    intro Y _ _ V pre hn hp Y' _ _ V' p θ L hpc hm hθ hL
    have := ih (pre := (pre.map fun g => (g.1 ∘ p, g.2.map fun a => (a.1, a.2 ∘ p))) ++ [(fun y => al W i (θ y), L)])
      (by simp only [List.length_append, List.length_map, List.length_singleton]; omega)
      (isAdmissibleGroupList_append_singleton hι (isAdmissibleGroupList_comp hp hpc hm) (by unfold al; fun_prop) (fun y _ => re_alpha_eq_four_mul_iota _) hL.1)
    have e : ∀ y, (pre.map fun g => (g.1 ∘ p, g.2.map fun a => (a.1, a.2 ∘ p))).map (evalParametricGroup y) = pre.map (evalParametricGroup (p y)) :=
      fun y => by rw [List.map_map]; exact List.map_congr_left fun g _ => by simp [evalParametricGroup, ev_comp]
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.singleton_append, e] at this
    exact this

theorem hol_of (hι : 0 < W.ι i) (hH : IsHolomorphicInGroups W c i H n) : ∀ (k : ℕ) {U : Set ℂ}, IsOpen U → ∀ {pre : List (ParametricGroupFunctions B ℂ)},
    pre.length + k = n → IsAdmissibleGroupList W c i (fun f => DifferentiableOn ℂ f U) U pre →
    Hol W c i k U (fun y gs => H (pre.map (evalParametricGroup y) ++ gs)) := by
  intro k
  induction k with
  | zero => intro U hU pre hn hp; simpa [Hol] using hH U pre hU (by simpa using hn) hp
  | succ k ih =>
    intro U hU pre hn hp θ cf hc
    have := ih hU (pre := pre ++ [cg ℂ (al W i θ, cf)]) (by simp only [List.length_append, List.length_singleton]; omega)
      (isAdmissibleGroupList_append_singleton hι hp (differentiableOn_const _) (fun y _ => re_alpha_eq_four_mul_iota _) fun a ha => by
        obtain ⟨ξ, hξ, rfl⟩ := List.mem_map.1 ha
        exact ⟨(hc.1 ξ hξ).1, differentiableOn_const _, fun _ _ => (hc.1 ξ hξ).2⟩)
    simpa [evalGroup_cg, List.append_assoc] using this

theorem head_of (hι : 0 < W.ι i) (hC : RegularOnAdmissibleGroupLists W c i H n b) (hH : IsHolomorphicInGroups W c i H n)
    (hperm : ∀ (pre : List (Grp B)) α cf cf' gs, List.Perm cf cf' → H (pre ++ (α, cf) :: gs) = H (pre ++ (α, cf') :: gs))
    {pre : List (Grp B)} (hpre : IsNarrowGroupList W c i pre) {α : ℂ} (hα : 0 ≤ α.re) (h4 : ∀ g ∈ pre, 4 * W.ι i ≤ g.1.re + α.re)
    {k : ℕ} (hn : pre.length + 1 + k = n) : Head W c i k (fun cf gs => H (pre ++ (α, cf) :: gs)) b := by
  refine ⟨fun cf cf' gs h => hperm _ _ _ _ _ h, fun cf hc => ?_, fun l π hl hπ hr => ?_⟩
  · have := iteratedDifferenceContinuity_of_admissible hι hC k (V := (Set.univ : Set Unit)) (pre := pre.map (cg Unit) ++ [cg Unit (α, cf)])
      (by simp only [List.length_append, List.length_map, List.length_singleton]; omega)
      (cons_cg hι (fun z => continuousOn_const) hpre continuousOn_const (fun _ _ => hα) (fun g hg _ _ => h4 g hg)
        fun a ha => by
          obtain ⟨ξ, hξ, rfl⟩ := List.mem_map.1 ha
          exact ⟨(hc.1 ξ hξ).1, continuousOn_const, fun _ _ => (hc.1 ξ hξ).2⟩)
    simpa [evalGroup_cg, Function.comp_def, List.append_assoc] using this
  · have hU : IsOpen {s : ℂ | W.ι i / 2 < s.re ∧ s.re < 2 * W.ι i} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)
    have := hol_of hι hH k hU
      (pre := pre.map (cg ℂ) ++ [((fun _ => α), (π, id) :: l.map fun a => (a.1, fun _ : ℂ => a.2))])
      (by simp only [List.length_append, List.length_map, List.length_singleton]; omega)
      (cons_cg hι (fun z => differentiableOn_const z) hpre (differentiableOn_const _) (fun _ _ => hα)
        (fun g hg _ _ => h4 g hg) fun a ha => by
          rcases List.mem_cons.1 ha with rfl | ha
          · exact ⟨hπ, differentiableOn_id, fun y hy => hy⟩
          · obtain ⟨ξ, hξ, rfl⟩ := List.mem_map.1 ha
            exact ⟨(hl ξ hξ).1, differentiableOn_const _, fun _ _ => (hl ξ hξ).2⟩)
    simpa [evalParametricGroup, ev, cg, Function.comp_def, List.append_assoc] using this

theorem adm_of (hι : 0 < W.ι i) (hC : RegularOnAdmissibleGroupLists W c i H n b) (hH : IsHolomorphicInGroups W c i H n)
    (hperm : ∀ (pre : List (Grp B)) α cf cf' gs, List.Perm cf cf' → H (pre ++ (α, cf) :: gs) = H (pre ++ (α, cf') :: gs)) :
    ∀ (k : ℕ) {pre : List (Grp B)}, IsNarrowGroupList W c i pre → pre.length + k = n → Adm W c i k (fun gs => H (pre ++ gs)) b := by
  intro k
  induction k with
  | zero => intro pre _ _; trivial
  | succ k ih =>
    intro pre hpre hn θ
    have h0 : (0 : ℝ) ≤ (al W i θ).re := by rw [re_alpha_eq_four_mul_iota]; linarith
    have h4 : ∀ g ∈ pre, 4 * W.ι i ≤ g.1.re + (al W i θ).re := fun g hg => by
      rw [re_alpha_eq_four_mul_iota]; linarith [(hpre.1 g hg).1]
    refine ⟨head_of hι hC hH hperm hpre h0 h4 (by omega), fun cf hc => ?_⟩
    have := ih (pre := pre ++ [(al W i θ, cf)]) ⟨fun g hg => ?_, List.pairwise_append.2
      ⟨hpre.2, List.pairwise_singleton _ _, fun g hg g' hg' => by rw [List.mem_singleton.1 hg']; exact h4 g hg⟩⟩
      (by simp only [List.length_append, List.length_singleton]; omega)
    · simpa [List.append_assoc] using this
    · rcases List.mem_append.1 hg with h | h
      · exact hpre.1 g h
      · rw [List.mem_singleton.1 h]; exact ⟨h0, hc⟩

end ArtinGaloisProofs.GroupExpansionBounds
