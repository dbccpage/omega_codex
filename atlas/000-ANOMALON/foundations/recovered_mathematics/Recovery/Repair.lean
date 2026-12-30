import Recovery.Minimal
import «001_RepresentationAndDemand»
import «005_RetentionAndReconstruction»

/-! F345, F352, F363. Colours may be reused across reports only if the report is retained. -/
namespace Recovered.Repair
open RepresentationAndDemand RetentionAndReconstruction

variable {D E W : Type} (p : D → W) (A : D → E → Prop)

def Conflict (s : D → Prop) := ¬ ∃ e, ∀ d, s d → A d e

def Proper {k : Nat} (c : D → Fin k) :=
  ∀ w i, ¬ ∃ s, Minimal (Conflict A) s ∧ Sub s (fun d => p d = w ∧ c d = i)

/-- No monochromatic minimal obstruction iff a repair can be selected per refined report. -/
theorem coloring_iff_selector [Nonempty E] (xs : List D) (all : ∀ d, d ∈ xs)
    {k : Nat} (c : D → Fin k) :
    Proper p A c ↔ ∃ f : W → Fin k → E, ∀ d, A d (f (p d) (c d)) := by
  constructor
  · intro good
    let q := fun d => (p d, c d)
    have joint : CommonOnFibres q A := by
      rintro ⟨w, i⟩ _
      apply Classical.byContradiction
      intro bad
      obtain ⟨s, sub, m⟩ := shrink xs (Conflict A) (fun d => q d = (w,i))
        (fun d _ => all d) bad
      exact good w i ⟨s, m, fun d hd => Prod.mk.inj (sub d hd)⟩
    obtain ⟨f, hf⟩ := (totalDecoder_iff_commonOnFibres q A).mpr joint
    exact ⟨fun w i => f (w,i), hf⟩
  · rintro ⟨f, hf⟩ w i ⟨s, m, sub⟩
    apply m.1
    refine ⟨f w i, fun d hd => ?_⟩
    obtain ⟨rfl, rfl⟩ := sub d hd
    exact hf d

theorem coloring_iff_cover [Nonempty E] (xs : List D) (all : ∀ d, d ∈ xs) (k : Nat) :
    (∃ c : D → Fin k, Proper p A c) ↔
    ∀ w, ∃ es : Fin k → E, ∀ d, p d = w → ∃ i, A d (es i) := by
  simp only [coloring_iff_selector p A xs all]
  exact labels_iff_fibre_cover p A k

/-- A refining alphabet is the disjoint union of the palettes indexed by report.
The per-fibre optima are supplied by upper and lower witnesses. -/
def Palette (k : W → Nat) :=
  ∀ w, ∃ es : Fin (k w) → E, ∀ d, p d = w → ∃ i, A d (es i)

/-- Each label decodes to one report and one answer. Multiple labels may
decode to the same pair. Counting the list thus prices arbitrary finite
refinements, including inefficient ones. -/
def Refines (L : List (W × E)) :=
  ∀ d, ∃ e, (p d, e) ∈ L ∧ A d e

theorem sum_minimum (ws : List W) (unique : ws.Nodup) (covers : ∀ d, p d ∈ ws)
    (k : W → Nat) (ok : Palette p A k)
    (least : ∀ w ∈ ws, ∀ n, (∃ es : Fin n → E, ∀ d, p d = w → ∃ i, A d (es i)) → k w ≤ n) :
    (∃ L, Refines p A L ∧ L.length = (ws.map k).sum) ∧
      ∀ L, Refines p A L → (ws.map k).sum ≤ L.length := by
  classical
  constructor
  · let es := fun w => Classical.choose (ok w)
    let block := fun w => List.ofFn (fun i => (w, es w i))
    refine ⟨ws.flatMap block, fun d => ?_, ?_⟩
    · obtain ⟨i,hi⟩ := Classical.choose_spec (ok (p d)) d rfl
      exact ⟨es (p d) i, List.mem_flatMap.mpr
        ⟨p d, covers d, List.mem_ofFn.mpr ⟨i,rfl⟩⟩,hi⟩
    · simp [List.length_flatMap, block]
  · clear covers
    suffices ∀ L : List (W × E), (∀ d, p d ∈ ws → ∃ e, (p d, e) ∈ L ∧ A d e) →
        (ws.map k).sum ≤ L.length from fun L h => this L (fun d _ => h d)
    induction ws with
    | nil => simp
    | cons w ws ih =>
      intro L h
      obtain ⟨nw,nd⟩ := List.nodup_cons.mp unique
      let same := fun a : W × E => decide (a.1 = w)
      let B := L.filter same
      have bound := least w (by simp) B.length ⟨fun i => (B.get i).2,by
        intro d eq
        obtain ⟨e,he,ae⟩ := h d (by simp [eq])
        have mem : (p d,e) ∈ B := List.mem_filter.mpr ⟨he,by simp [same,eq]⟩
        obtain ⟨i,hi⟩ := List.mem_iff_get.mp mem
        exact ⟨i,by dsimp only; rw [hi]; exact ae⟩⟩
      have rest := ih nd (fun u hu => least u (by simp [hu])) (L.filter (fun a => !same a))
        (fun d hd => by
          obtain ⟨e,he,ae⟩ := h d (by simp [hd])
          have ne : p d ≠ w := fun eq => nw (eq ▸ hd)
          exact ⟨e,List.mem_filter.mpr ⟨he,by simp [same,ne]⟩,ae⟩)
      have len : B.length + (L.filter (fun a => !same a)).length = L.length := by
        unfold B
        clear bound rest h
        induction L with
        | nil => rfl
        | cons a L ih =>
          cases ha : same a <;> simp [ha] <;> omega
      simp only [List.map_cons,List.sum_cons]
      omega

def Joint (R : D → D → Prop) :=
  Equivalence R ∧ ∀ x, ∃ e, ∀ y, R x y → A y e

def Compatible (x y : D) := ∃ e, A x e ∧ A y e

theorem joint_sub {R} (h : Joint A R) {x y} (xy : R x y) : Compatible A x y := by
  obtain ⟨e, he⟩ := h.2 x
  exact ⟨e, he x (h.1.refl x), he y xy⟩

/-- Unlike pairwise adequacy, transitivity alone is insufficient. Every compatible
pair can be merged by choosing its common answer and leaving other choices free. -/
theorem coarsest_iff (nonempty : ∀ d, ∃ e, A d e) :
    (∃ R, Joint A R ∧ ∀ S, Joint A S → ∀ x y, S x y → R x y) ↔
      Joint A (Compatible A) := by
  classical
  constructor
  · rintro ⟨R, good, top⟩
    have eq : R = Compatible A := by
      funext x y
      apply propext
      refine ⟨joint_sub A good, ?_⟩
      rintro ⟨e, hx, hy⟩
      let f := fun d => if A d e then e else Classical.choose (nonempty d)
      have valid (d) : A d (f d) := by
        unfold f
        split
        · assumption
        · exact Classical.choose_spec (nonempty d)
      refine top (fun u v => f u = f v)
        ⟨⟨fun _ => rfl, Eq.symm, Eq.trans⟩, fun d => ⟨f d, ?_⟩⟩ x y (by simp [f, hx, hy])
      intro u eq
      rw [eq]
      exact valid u
    exact eq ▸ good
  · exact fun h => ⟨_, h, fun _ g _ _ => joint_sub A g⟩

theorem pairwise_is_insufficient :
    let A := fun x y : Fin 3 => y ≠ x
    Equivalence (Compatible A) ∧ ¬ Joint A (Compatible A) := by
  intro a
  have all : ∀ x y, Compatible a x y := pairwise_compatible_needs_two_labels.1
  refine ⟨⟨fun x => all x x, fun {_ _} _ => all _ _, fun {_ _ _} _ _ => all _ _⟩, ?_⟩
  intro joint
  obtain ⟨y, h⟩ := joint.2 0
  exact h y (all 0 y) rfl

end Recovered.Repair
