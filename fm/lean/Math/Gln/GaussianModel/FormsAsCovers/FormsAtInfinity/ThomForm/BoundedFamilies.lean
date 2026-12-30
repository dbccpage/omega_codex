import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

namespace FormsAsCovers.Infinity.Thom

open Topology Filter Set
open scoped ContDiff

variable {ι κ X Y E E' E'' : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] {U : Set X} {w w' : ι → ℝ} {F G : ι → X → E} {k : ℕ}

structure Bdd₀ (U : Set X) (w : ι → ℝ) (F : ι → X → E) : Prop where
  isOpen : IsOpen U
  smooth (i) : ∀ x ∈ U, ContDiffAt ℝ ∞ (F i) x
  le (K) : IsCompact K → K ⊆ U → ∃ C ≥ 0, ∀ i, ∀ x ∈ K, ‖F i x‖ ≤ C * |w i|

def BoundedUpToOrder (U : Set X) (w : ι → ℝ) : ℕ → (ι → X → E) → Prop
  | 0, F => Bdd₀ U w F
  | k + 1, F => Bdd₀ U w F ∧ ∀ v, BoundedUpToOrder U w k fun i x => fderiv ℝ (F i) x v

def Bdd (U : Set X) (w : ι → ℝ) (F : ι → X → E) : Prop := ∀ k, BoundedUpToOrder U w k F

theorem Bdd₀.diff (h : Bdd₀ U w F) (i) {x} (hx : x ∈ U) : DifferentiableAt ℝ (F i) x :=
  (h.smooth i x hx).differentiableAt (by simp)

theorem Bdd₀.near (h : Bdd₀ U w F) (e : ∀ i, ∀ x ∈ U, G i x = F i x) (i) {x} (hx : x ∈ U) : G i =ᶠ[𝓝 x] F i :=
  eventually_of_mem (h.isOpen.mem_nhds hx) (e i)

theorem Bdd₀.congr (h : Bdd₀ U w F) (e : ∀ i, ∀ x ∈ U, G i x = F i x) : Bdd₀ U w G :=
  ⟨h.isOpen, fun i x hx => (h.smooth i x hx).congr_of_eventuallyEq (h.near e i hx), fun K c s =>
    (h.le K c s).imp fun _ l => ⟨l.1, fun i x hx => e i x (s hx) ▸ l.2 i x hx⟩⟩

namespace BoundedUpToOrder

theorem base (h : BoundedUpToOrder U w k F) : Bdd₀ U w F := by cases k; exacts [h, h.1]

theorem pred (h : BoundedUpToOrder U w (k + 1) F) : BoundedUpToOrder U w k F := by
  induction k generalizing F with
  | zero => exact h.1
  | succ k ih => exact ⟨h.1, fun v => ih (h.2 v)⟩

theorem congr (h : BoundedUpToOrder U w k F) (e : ∀ i, ∀ x ∈ U, G i x = F i x) : BoundedUpToOrder U w k G := by
  induction k generalizing F G with
  | zero => exact h.base.congr e
  | succ k ih => exact ⟨h.1.congr e, fun v => ih (h.2 v) fun i x hx => by rw [(h.1.near e i hx).fderiv_eq]⟩

theorem add (f : BoundedUpToOrder U w k F) (g : BoundedUpToOrder U w k G) : BoundedUpToOrder U w k fun i x => F i x + G i x := by
  have b {F G : ι → X → E} (f : Bdd₀ U w F) (g : Bdd₀ U w G) : Bdd₀ U w fun i x => F i x + G i x := by
    refine ⟨f.isOpen, fun i x hx => (f.smooth i x hx).add (g.smooth i x hx), fun K c s => ?_⟩
    obtain ⟨C, p, l⟩ := f.le K c s; obtain ⟨D, q, m⟩ := g.le K c s
    exact ⟨C + D, by positivity, fun i x hx => add_mul C D _ ▸ norm_add_le_of_le (l i x hx) (m i x hx)⟩
  induction k generalizing F G with
  | zero => exact b f g
  | succ k ih => exact ⟨b f.1 g.1, fun v => (ih (f.2 v) (g.2 v)).congr fun i x hx => by
      rw [fderiv_fun_add (f.1.diff i hx) (g.1.diff i hx)]; rfl⟩

theorem bilin (B : E →L[ℝ] E' →L[ℝ] E'') {G : ι → X → E'} (f : BoundedUpToOrder U 1 k F) (g : BoundedUpToOrder U w k G) :
    BoundedUpToOrder U w k fun i x => B (F i x) (G i x) := by
  have b {F : ι → X → E} {G : ι → X → E'} (f : Bdd₀ U 1 F) (g : Bdd₀ U w G) :
      Bdd₀ U w fun i x => B (F i x) (G i x) := by
    refine ⟨f.isOpen, fun i x hx => (B.contDiff.contDiffAt.comp x (f.smooth i x hx)).clm_apply (g.smooth i x hx),
      fun K c s => ?_⟩
    obtain ⟨C, p, l⟩ := f.le K c s; obtain ⟨D, q, m⟩ := g.le K c s
    refine ⟨‖B‖ * C * D, by positivity, fun i x hx => (B.le_opNorm₂ _ _).trans ?_⟩
    rw [mul_assoc _ D]; gcongr
    exacts [by simpa using l i x hx, m i x hx]
  induction k generalizing F G with
  | zero => exact b f g
  | succ k ih => exact ⟨b f.1 g.1, fun v => ((ih f.pred (g.2 v)).add (ih (f.2 v) g.pred)).congr fun i x hx => by
      rw [B.fderiv_of_bilinear (f.1.diff i hx) (g.1.diff i hx)]; simp⟩

theorem zero (o : IsOpen U) : BoundedUpToOrder U w k fun _ _ => (0 : E) := by
  have b : Bdd₀ U w fun _ _ => (0 : E) := ⟨o, fun _ _ _ => contDiffAt_const, fun _ _ _ => ⟨0, by simp⟩⟩
  induction k with
  | zero => exact b
  | succ k ih => exact ⟨b, fun v => by simpa using ih⟩

theorem sum {α : Type} (o : IsOpen U) (s : Finset α) {F : α → ι → X → E} (h : ∀ a ∈ s, BoundedUpToOrder U w k (F a)) :
    BoundedUpToOrder U w k fun i x => ∑ a ∈ s, F a i x := by
  induction s using Finset.cons_induction with
  | empty => exact zero o
  | cons a s _ ih =>
    simp only [Finset.sum_cons]
    exact (h a (by simp)).add (ih fun b m => h b (by simp [m]))

theorem comp [FiniteDimensional ℝ X] {V : Set Y} {Φ : ι → Y → X} (f : BoundedUpToOrder U w k F) (g : BoundedUpToOrder V 1 k Φ)
    (m : ∀ K, IsCompact K → K ⊆ V → ∃ L, IsCompact L ∧ L ⊆ U ∧ ∀ i, MapsTo (Φ i) K L) :
    BoundedUpToOrder V w k fun i y => F i (Φ i y) := by
  have u (i) {y} (hy : y ∈ V) : Φ i y ∈ U := by
    obtain ⟨L, -, s, t⟩ := m {y} isCompact_singleton (by simpa)
    exact s (t i rfl)
  have b {F : ι → X → E} (f : Bdd₀ U w F) : Bdd₀ V w fun i y => F i (Φ i y) := by
    refine ⟨g.base.isOpen, fun i y hy => (f.smooth i _ (u i hy)).comp y (g.base.smooth i y hy), fun K c s => ?_⟩
    obtain ⟨L, c, s, t⟩ := m K c s
    exact (f.le L c s).imp fun _ l => ⟨l.1, fun i y hy => l.2 i _ (t i hy)⟩
  induction k generalizing F with
  | zero => exact b f
  | succ k ih =>
    let e := Module.finBasis ℝ X
    refine ⟨b f.1, fun v => (sum g.1.isOpen .univ fun a _ => bilin ((ContinuousLinearMap.lsmul ℝ ℝ).comp
      (e.coord a).toContinuousLinearMap) (g.2 v) (ih (f.2 (e a)) g.pred)).congr fun i y hy => ?_⟩
    change fderiv ℝ (F i ∘ Φ i) y v = _
    rw [fderiv_comp y (f.1.diff i (u i hy)) (g.1.diff i hy)]
    conv_lhs => rw [ContinuousLinearMap.comp_apply, ← e.sum_repr (fderiv ℝ (Φ i) y v), map_sum]
    simp

end BoundedUpToOrder

namespace Bdd

theorem base (h : Bdd U w F) : Bdd₀ U w F := h 0
theorem der (h : Bdd U w F) (v) : Bdd U w fun i x => fderiv ℝ (F i) x v := fun k => (h (k + 1)).2 v
theorem congr (h : Bdd U w F) (e : ∀ i, ∀ x ∈ U, G i x = F i x) : Bdd U w G := fun k => (h k).congr e
theorem add (f : Bdd U w F) (g : Bdd U w G) : Bdd U w fun i x => F i x + G i x := fun k => (f k).add (g k)
theorem zero (o : IsOpen U) : Bdd U w fun _ _ => (0 : E) := fun _ => .zero o

theorem sum {α : Type} (o : IsOpen U) (s : Finset α) {F : α → ι → X → E} (h : ∀ a ∈ s, Bdd U w (F a)) :
    Bdd U w fun i x => ∑ a ∈ s, F a i x := fun k => .sum o s fun a m => h a m k

theorem bilin (B : E →L[ℝ] E' →L[ℝ] E'') {G : ι → X → E'} (f : Bdd U 1 F) (g : Bdd U w G) :
    Bdd U w fun i x => B (F i x) (G i x) := fun k => (f k).bilin B (g k)

theorem comp [FiniteDimensional ℝ X] {V : Set Y} {Φ : ι → Y → X} (f : Bdd U w F) (g : Bdd V 1 Φ)
    (m : ∀ K, IsCompact K → K ⊆ V → ∃ L, IsCompact L ∧ L ⊆ U ∧ ∀ i, MapsTo (Φ i) K L) :
    Bdd V w fun i y => F i (Φ i y) := fun k => (f k).comp (g k) m

theorem coind {α : Sort*} (F : α → ι → X → E) (b : ∀ a, Bdd₀ U w (F a))
    (d : ∀ a v, ∃ a', ∀ i, ∀ x ∈ U, fderiv ℝ (F a i) x v = F a' i x) (a) : Bdd U w (F a) := fun k => by
  induction k generalizing a with
  | zero => exact b a
  | succ k ih => exact ⟨b a, fun v => (d a v).elim fun a' => (ih a').congr⟩

theorem index (h : Bdd U w F) (j : κ → ι) {w' : κ → ℝ} (c : ℝ) (l : ∀ a, |w (j a)| ≤ |c| * |w' a|) :
    Bdd U w' fun a => F (j a) := by
  refine coind (fun (F : {F : ι → X → E // Bdd U w F}) a => F.1 (j a)) (fun ⟨F, h⟩ => ?_)
    (fun F v => ⟨⟨_, F.2.der v⟩, fun _ _ _ => rfl⟩) ⟨F, h⟩
  refine ⟨h.base.isOpen, fun _ => h.base.smooth _, fun K k s => ?_⟩
  obtain ⟨C, p, m⟩ := h.base.le K k s
  exact ⟨C * |c|, by positivity, fun a x hx => (m _ x hx).trans (by rw [mul_assoc]; gcongr; exact l a)⟩

theorem reindex (h : Bdd U w F) (j : κ → ι) : Bdd U (fun a => w (j a)) fun a => F (j a) := h.index j 1 (by simp)

theorem const {f : X → E} (o : IsOpen U) (s : ∀ x ∈ U, ContDiffAt ℝ ∞ f x) : Bdd U (1 : ι → ℝ) fun _ => f := by
  refine coind (fun (f : {f : X → E // ∀ x ∈ U, ContDiffAt ℝ ∞ f x}) (_ : ι) => f.1) (fun ⟨f, s⟩ => ?_)
    (fun f v => ⟨⟨fun x => fderiv ℝ f.1 x v, fun x hx => ((f.2 x hx).fderiv_right (by simp)).clm_apply contDiffAt_const⟩,
      fun _ _ _ => rfl⟩) ⟨f, s⟩
  refine ⟨o, fun _ => s, fun K c u => ?_⟩
  obtain ⟨C, l⟩ := c.exists_bound_of_continuousOn fun x hx => (s x (u hx)).continuousAt.continuousWithinAt
  exact ⟨|C|, abs_nonneg _, fun _ x hx => by simpa using (l x hx).trans (le_abs_self C)⟩

theorem scale (h : Bdd U w F) (c : ι → ℝ) : Bdd U (fun i => c i * w i) fun i x => c i • F i x := by
  refine coind (fun (F : {F : ι → X → E // Bdd U w F}) i x => c i • F.1 i x) (fun ⟨F, h⟩ => ?_)
    (fun F v => ⟨⟨_, F.2.der v⟩, fun i _ hx => by rw [fderiv_fun_const_smul (F.2.base.diff i hx)]; rfl⟩) ⟨F, h⟩
  refine ⟨h.base.isOpen, fun i x hx => (h.base.smooth i x hx).const_smul _, fun K k s => ?_⟩
  obtain ⟨C, p, m⟩ := h.base.le K k s
  exact ⟨C, p, fun i x hx => by rw [norm_smul, abs_mul, mul_left_comm]; exact mul_le_mul_of_nonneg_left (m i x hx) (abs_nonneg _)⟩

theorem apply {L : X → E →L[ℝ] E'} (h : Bdd U w F) (s : ∀ x ∈ U, ContDiffAt ℝ ∞ L x) :
    Bdd U w fun i x => L x (F i x) := bilin (.id ℝ _) (const h.base.isOpen s) h

theorem clm (h : Bdd U w F) (L : E →L[ℝ] E') : Bdd U w fun i x => L (F i x) := h.apply fun _ _ => contDiffAt_const
theorem neg (h : Bdd U w F) : Bdd U w fun i x => -F i x := h.clm (-.id ℝ E)

theorem sub (f : Bdd U w F) (g : Bdd U w G) : Bdd U w fun i x => F i x - G i x := by
  simpa [sub_eq_add_neg] using f.add g.neg

theorem smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {c : ι → X → ℂ} {F : ι → X → E}
    (a : Bdd U 1 c) (f : Bdd U w F) : Bdd U w fun i x => c i x • F i x := bilin (.lsmul ℝ ℂ) a f

theorem smul' {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {c : ι → X → ℂ} {F : ι → X → E}
    (a : Bdd U w c) (f : Bdd U 1 F) : Bdd U w fun i x => c i x • F i x :=
  bilin (ContinuousLinearMap.lsmul ℝ ℂ).flip f a

variable [FiniteDimensional ℝ X]

theorem pull {V : Set Y} {Φ : Y → X} (f : Bdd U w F) (o : IsOpen V) (s : ∀ y ∈ V, ContDiffAt ℝ ∞ Φ y)
    (m : MapsTo Φ V U) : Bdd V w fun i y => F i (Φ y) :=
  f.comp (const o s) fun K c u => ⟨Φ '' K, c.image_of_continuousOn fun y hy => (s y (u hy)).continuousAt.continuousWithinAt,
    (m.mono_left u).image_subset, fun _ => mapsTo_image _ _⟩

theorem slice [FiniteDimensional ℝ Y] {V L : Set Y} {F : ι → Y × X → E} (f : Bdd (V ×ˢ U) w F) (o : IsOpen U)
    (c : IsCompact L) (s : L ⊆ V) {t : ι → Y} (m : ∀ i, t i ∈ L) : Bdd U w fun i x => F i (t i, x) := by
  refine f.comp ?_ fun K k u => ⟨L ×ˢ K, c.prod k, prod_mono s u, fun i x hx => ⟨m i, hx⟩⟩
  obtain ⟨C, p, l⟩ := c.isBounded.exists_pos_norm_le
  have b : Bdd₀ U 1 fun i (_ : X) => t i :=
    ⟨o, fun _ _ _ => contDiffAt_const, fun _ _ _ => ⟨C, p.le, fun i _ _ => by simpa using l _ (m i)⟩⟩
  have b : Bdd U 1 fun i (_ : X) => t i := by
    rintro (_ | k); exacts [b, ⟨b, fun v => by simpa using BoundedUpToOrder.zero o⟩]
  simpa using (b.clm (.inl ℝ Y X)).add (const (f := fun x : X => ((0 : Y), x)) o fun _ _ => by fun_prop)

theorem move [FiniteDimensional ℝ Y] {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {V L : Set Y} {S : Set Z} {Φ : Y × Z → X} (f : Bdd U w F) (o : IsOpen V) (o' : IsOpen S)
    (s : ∀ y ∈ V ×ˢ S, ContDiffAt ℝ ∞ Φ y) (u : MapsTo Φ (V ×ˢ S) U) (c : IsCompact L) (l : L ⊆ V)
    {t : ι → Y} (m : ∀ i, t i ∈ L) : Bdd S w fun i z => F i (Φ (t i, z)) :=
  (f.pull (o.prod o') s u).slice o' c l m

theorem along {v : ι → X → X} (f : Bdd U w F) (h : Bdd U 1 v) : Bdd U w fun i x => fderiv ℝ (F i) x (v i x) := by
  let e := Module.finBasis ℝ X
  refine (sum f.base.isOpen .univ fun a _ => bilin ((ContinuousLinearMap.lsmul ℝ ℝ).comp
    (e.coord a).toContinuousLinearMap) h (f.der (e a))).congr fun i y _ => ?_
  conv_lhs => rw [← e.sum_repr (v i y), map_sum]
  simp

end Bdd

end FormsAsCovers.Infinity.Thom
