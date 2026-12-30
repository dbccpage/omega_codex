import Gln.GaussianModel.AllRanks.Heights.Discrepancy
import Gln.GaussianModel.MaassForms.Curve.Hom
namespace Grand
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

structure Mean (P : Type*) where
  Le : (P → ℝ) → ℝ → Prop
  filter : Filter P
  le_const (c) : Le (fun _ => c) c
  le_of_const {c s} : Le (fun _ => c) s → c ≤ s
  le_mono {f g s} : Le g s → (∀ᶠ y in filter, f y ≤ g y) → Le f s
  le_add {f g s t} : Le f s → Le g t → Le (fun y => f y + g y) (s + t)
  le_mul {f s c} : Le f s → 0 ≤ c → Le (fun y => c * f y) (c * s)
  le_closed {f s} : (∀ ε > 0, Le f (s + ε)) → Le f s

namespace Mean.Le
variable {P β : Type*} {M : Mean P} {f g : P → ℝ} {s t c : ℝ}

theorem mono (h : M.Le g s) (l : ∀ᶠ y in M.filter, f y ≤ g y) : M.Le f s := M.le_mono h l
protected theorem add (h : M.Le f s) (k : M.Le g t) : M.Le (fun y => f y + g y) (s + t) := M.le_add h k
theorem add_const (h : M.Le f s) (c : ℝ) : M.Le (fun y => f y + c) (s + c) := h.add (M.le_const c)
protected theorem mul (h : M.Le f s) (p : 0 ≤ c) : M.Le (fun y => c * f y) (c * s) := M.le_mul h p
protected theorem trans (h : M.Le f s) (l : s ≤ t) : M.Le f t := add_sub_cancel s t ▸ (h.add_const (t - s)).mono (.of_forall fun _ => by linarith)

protected theorem sum {A : Finset β} {f : β → P → ℝ} {s : β → ℝ} (h : ∀ a ∈ A, M.Le (f a) (s a)) : M.Le (fun y => ∑ a ∈ A, f a y) (∑ a ∈ A, s a) := by
  induction A using Finset.cons_induction with
  | empty => exact M.le_const 0
  | cons a A _ ih => rw [Finset.forall_mem_cons] at h; simpa only [Finset.sum_cons] using h.1.add (ih h.2)

theorem approx (h : M.Le g s) (l : ∀ ε > 0, ∀ᶠ y in M.filter, f y ≤ g y + ε) : M.Le f s := M.le_closed fun ε p => (h.add_const ε).mono (l ε p)

protected theorem frequently (h : M.Le f s) (l : s < t) : ∃ᶠ y in M.filter, f y < t := fun k =>
  l.not_ge (M.le_of_const (h.mono (k.mono fun _ => not_lt.1)))

theorem nonneg (h : M.Le f s) (l : ∀ y, 0 ≤ f y) : 0 ≤ s := M.le_of_const (h.mono (.of_forall l))

end Mean.Le

instance {P : Type*} (M : Mean P) : M.filter.NeBot := (frequently_true_iff_neBot _).1 (((M.le_const 0).frequently one_pos).mono fun _ _ => trivial)

variable {Ω L : Lin} [Tensor Ω] [Complete Ω] [World L] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Curve Ω G P} {v : C.Var}
  {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {s t δ ε Λ : ℝ}

structure General (v : C.Var) (L : Lin) [World L] extends Mean P where
  emb : PartialFieldEmb v.const L
  surjective {ι : Type} [Finite ι] (X : L.Sub ι) : ∃ Y, v.const Y ∧ emb Y = X
  le_far : filter ≤ far G P
  rational : ∀ᶠ y in filter, v.Rational y

theorem Theta.tiltHt_le_of_size {X : L.Sub ι} {Y : L.Sub κ} (p : 0 ≤ Λ) (h : ∀ {s δ}, HasSize X s δ → HasSize Y s δ) : tiltHt Λ Y ≤ tiltHt Λ X :=
  have ⟨B, b, _, e⟩ := exists_tiltHt' p X
  e ▸ (h ⟨B, b, le_rfl, le_rfl⟩).tiltHt_le p

namespace General
variable (H : General v L)

noncomputable def tilt (Λ : ℝ) (X : Ω.Sub ι) (y : P) : ℝ := tiltHt Λ (H.emb (v.val y X))

structure Size (X : Ω.Sub ι) (s δ : ℝ) : Prop where
  field : v.field X
  le : ∀ Λ ≥ 0, H.Le (H.tilt Λ X) (s + Λ * δ)

variable {H} {X Y : Ω.Sub ι} {a b : Auto Ω}

theorem size_of_mean {f g : P → ℝ} (x : v.field X) (a : H.Le f s) (b : H.Le g δ) (h : ∀ᶠ y in H.filter, HasSize (H.emb (v.val y X)) (f y) (g y)) :
    H.Size X s δ := ⟨x, fun _ p => (a.add (b.mul p)).mono (h.mono fun _ h => h.tiltHt_le p)⟩

theorem size_of_eventually (x : v.field X) (h : ∀ᶠ y in H.filter, HasSize (H.emb (v.val y X)) s δ) : H.Size X s δ :=
  size_of_mean x (H.le_const s) (H.le_const δ) h

theorem size_of_forall (h : ∀ ε > 0, H.Size X (s + ε) (δ + ε)) : H.Size X s δ := ⟨(h 1 one_pos).1, fun Λ p => H.le_closed fun ε q =>
  ((h (ε / (1 + Λ)) (by positivity)).le Λ p).trans (le_of_eq (by field_simp; ring))⟩

namespace Size

theorem size_nonneg (h : H.Size X s δ) : 0 ≤ s := by simpa using (h.le 0 le_rfl).nonneg fun _ => tiltHt_nonneg le_rfl _

theorem error_nonneg (h : H.Size X s δ) : 0 ≤ δ := not_lt.1 fun n => by
  have p : 0 ≤ (s + 1) / -δ := div_nonneg (by linarith [h.size_nonneg]) (by linarith)
  linarith [(h.le _ p).nonneg fun _ => tiltHt_nonneg p _, div_mul_cancel₀ (s + 1) (neg_ne_zero.2 n.ne)]

theorem mono (h : H.Size X s δ) (l : s ≤ t) (l' : δ ≤ ε) : H.Size X t ε := ⟨h.1, fun Λ p => (h.le Λ p).trans (by gcongr)⟩

theorem frequently_tilt (h : H.Size X s δ) (p : 0 ≤ Λ) (l : s + Λ * δ < t) : ∃ᶠ y in far G P, v.Rational y ∧ H.tilt Λ X y < t :=
  (H.rational.and_frequently ((h.le Λ p).frequently l)).filter_mono H.le_far

protected theorem frequently (h : H.Size X s δ) (l : 2 * s < t) (l' : 2 * δ < ε) : ∃ᶠ y in H.filter, HasSize (H.emb (v.val y X)) t ε := by
  have p : 0 < t := by linarith [h.size_nonneg]
  have q : 0 < ε := by linarith [h.error_nonneg]
  have r := div_pos p q
  refine ((h.le _ r.le).frequently (t := t) (by nlinarith [div_mul_cancel₀ t q.ne'])).mono fun y k => ?_
  simpa [p.ne'] using hasSize_tiltHt r k.le

end Size

variable [IsRich Ω]

theorem size_const (c : v.const X) (h : HasSize (H.emb X) s δ) : H.Size X s δ :=
  size_of_eventually (v.const_le c) (.of_forall fun y => by rwa [v.val_const y c])

namespace Size

theorem tiltHt_le (h : H.Size X s δ) (c : v.const X) (p : 0 ≤ Λ) : tiltHt Λ (H.emb X) ≤ s + Λ * δ :=
  H.le_of_const ((h.le Λ p).mono (.of_forall fun y => by rw [tilt, v.val_const y c]))

theorem move (h : H.Size X s δ) (y : v.field Y) (d : dist X Y ≤ ε) : H.Size Y s (δ + ε) := ⟨y, fun Λ p => by
  rw [mul_add, ← add_assoc]
  refine ((h.le Λ p).add_const _).mono (H.rational.mono fun z r => (tiltHt_le_add p _ (H.emb (v.val z X))).trans ?_)
  rw [H.emb.dist_eq (v.const_val r y) (v.const_val r h.1), dist_comm, tilt]
  grw [(v.val z).dist_le h.1 y, d]⟩

end Size

theorem le_of_near {Z : P → Ω.Sub ι} {f : P → ℝ} (x : v.field X) (p : 0 ≤ Λ) (h : H.Le f s)
    (t : Tendsto (fun y => dist (v.val y X) (Z y)) (far G P) (𝓝 0)) (l : ∀ y, v.Rational y → v.const (Z y) ∧ tiltHt Λ (H.emb (Z y)) ≤ f y) :
    H.Le (H.tilt Λ X) s := h.approx fun ε q => by
  filter_upwards [H.rational, H.le_far ((t.const_mul Λ).eventually_le_const (u := ε) (by simpa))] with y r (d : _ ≤ _)
  refine (tiltHt_le_add p _ (H.emb (Z y))).trans (add_le_add (l y r).2 ?_)
  rwa [H.emb.dist_eq (v.const_val r x) (l y r).1]

namespace Size

protected theorem map (h : H.Size X s δ) (f : Mat ι κ) : H.Size (X.map f) s δ :=
  ⟨v.field.map h.1, fun Λ p => le_of_near (v.field.map h.1) p (h.le Λ p) (v.tendsto_val_map h.1 f) fun _ r =>
    have c := v.const_val r h.1
    ⟨v.const.map c, H.emb.map_map f c ▸ Theta.tiltHt_le_of_size p (·.map f)⟩⟩

protected theorem comap (h : H.Size X s δ) (f : Mat κ ι) : H.Size (X.comap f) s δ :=
  ⟨v.field.comap h.1, fun Λ p => le_of_near (v.field.comap h.1) p (h.le Λ p) (v.tendsto_val_comap h.1 f) fun _ r =>
    have c := v.const_val r h.1
    ⟨v.const.comap c, H.emb.map_comap f c ▸ Theta.tiltHt_le_of_size p (·.comap f)⟩⟩

protected theorem inf (h : H.Size X s δ) (k : H.Size Y t ε) : H.Size (X ⊓ Y) (s + t) (δ + ε) :=
  ⟨v.field.inf h.1 k.1, fun Λ p => le_of_near (v.field.inf h.1 k.1) p (((h.le Λ p).add (k.le Λ p)).trans (by linarith))
    (v.tendsto_val_inf h.1 k.1) fun _ r =>
      have c := v.const_val r h.1; have d := v.const_val r k.1
      ⟨v.const.inf c d, H.emb.map_inf c d ▸ tiltHt_inf_le p ..⟩⟩

protected theorem prod {Y : Ω.Sub κ} (h : H.Size X s δ) (k : H.Size Y t ε) : H.Size (X.prod Y) (s + t) (δ + ε) := (h.comap _).inf (k.comap _)
protected theorem sup (h : H.Size X s δ) (k : H.Size Y t ε) : H.Size (X ⊔ Y) (s + t) (δ + ε) := Lin.Sub.sup_eq_map X Y ▸ (h.prod k).map _
protected theorem reindex (h : H.Size X s δ) (e : ι ≃ κ) : H.Size (X.reindex e) s δ := h.comap _
protected theorem relSymm {R : Ω.Sub (ι ⊕ κ)} (h : H.Size R s δ) : H.Size R.relSymm s δ := h.comap _

protected theorem relComp {S : Ω.Sub (κ ⊕ μ)} {R : Ω.Sub (ι ⊕ κ)} (h : H.Size S s δ) (k : H.Size R t ε) : H.Size (S.relComp R) (s + t) (δ + ε) := by
  rw [add_comm s, add_comm δ]; exact ((k.comap _).inf (h.relSymm.comap _)).map _

protected theorem relImage {R : Ω.Sub (ι ⊕ κ)} (h : H.Size R s δ) (k : H.Size X t ε) : H.Size (R.relImage X) (s + t) (δ + ε) := by
  rw [add_comm s, add_comm δ]; exact ((k.comap _).inf h).map _

protected theorem neutral (c : v.const X) (n : Neutral (H.emb X)) : H.Size X 0 0 := size_const c (.of_neutral n)
protected theorem top : H.Size (⊤ : Ω.Sub ι) 0 0 := .neutral v.const.top (by simpa using Neutral.top)

protected theorem finsetInf {β : Type*} {A : Finset β} {X : β → Ω.Sub ι} {s δ : β → ℝ} (h : ∀ a ∈ A, H.Size (X a) (s a) (δ a)) :
    H.Size (A.inf X) (∑ a ∈ A, s a) (∑ a ∈ A, δ a) := by
  induction A using Finset.cons_induction with
  | empty => exact .top
  | cons a A _ ih => rw [Finset.inf_cons, Finset.sum_cons, Finset.sum_cons]; exact (h a (by simp)).inf (ih fun b m => h b (by simp [m]))

protected theorem pi [Fintype κ] {X : κ → Ω.Sub ι} {s δ : κ → ℝ} (h : ∀ a, H.Size (X a) (s a) (δ a)) : H.Size (pi X) (∑ a, s a) (∑ a, δ a) := by
  convert Size.finsetInf (A := .univ) fun a _ => (h a).comap (.pull (a, ·)); ext; simp

protected theorem perm (h : H.Size X s δ) (g) : H.Size (perm g X) s δ := ⟨(SubField.perm_iff ..).2 h.1, fun Λ p => (h.le Λ p).mono <|
  H.rational.mono fun y r => by rw [tilt, (v.val y).map_perm g h.1, H.emb.map_perm g (v.const_val r h.1), tiltHt_perm, tilt]⟩

theorem inf_pow {Q : Ω.Sub Unit} (h : H.Size X s δ) (c : v.const Q) (n : Neutral (H.emb Q)) (i : Indep X Q) :
    H.Size (X ⊓ Q.pow ι) (rk Q * s) (rk Q * δ) := ⟨v.field.inf h.1 (v.field.pow (v.const_le c)), fun Λ p => by
  refine (((h.le Λ p).mul (rk_nonneg Q)).trans (by linarith)).mono (H.rational.mono fun y r => ?_)
  have x := v.const_val r h.1
  have j := (v.val y).indep h.1 (v.const_le c) i
  rw [v.val_const y c] at j
  rw [tilt, (v.val y).map_inf_pow h.1 (v.const_le c) i, v.val_const y c, H.emb.map_inf x (v.const.pow c), H.emb.map_pow c, ← H.emb.rk_eq c]
  exact tiltHt_inf_pow_le p n (H.emb.toPPoint.indep x c j)⟩

protected theorem one : H.Size (1 : Auto Ω).1.graph 0 0 := .neutral (Auto.one_mem _) (by rw [Auto.graph_one]; simp)

protected theorem mul (h : H.Size a.1.graph s δ) (k : H.Size b.1.graph t ε) : H.Size (a * b).1.graph (s + t) (δ + ε) :=
  Auto.graph_mul a b ▸ h.relComp k

protected theorem inv (h : H.Size a.1.graph s δ) : H.Size a⁻¹.1.graph s δ := Auto.graph_inv a ▸ h.relSymm

protected theorem pow (h : H.Size a.1.graph s δ) : ∀ m : ℕ, H.Size (a ^ m).1.graph (m * s) (m * δ)
  | 0 => by simpa only [Nat.cast_zero, zero_mul, pow_zero] using Size.one
  | m + 1 => by simpa only [Nat.cast_succ, add_one_mul, pow_succ] using (h.pow m).mul h

end Size

@[simp] theorem size_perm (g) : H.Size (perm g X) s δ ↔ H.Size X s δ := ⟨fun h => by simpa using h.perm g⁻¹, (·.perm g)⟩
theorem size_matrixClass : H.Size (matrixClass a).graph s δ ↔ H.Size a.1.graph s δ := by obtain ⟨g, e⟩ := InvertibleMatrixClass.exists_perm a; rw [← e, size_perm]

theorem Size.tensor {X Y : InvertibleMatrixClass Ω} (h : H.Size X.graph s δ) (k : H.Size Y.graph t ε) : H.Size (X * Y).graph (s + t) (δ + ε) := by
  obtain ⟨a, b, i, rfl, rfl⟩ := InvertibleMatrixClass.exists_pair X Y
  rw [← matrixClass_mul_of_indep i]; rw [size_matrixClass] at *; exact h.mul k

variable (H) in
def sizes : Sizes (InvertibleMatrixClass Ω) where
  Has X := H.Size X.graph
  size_nonneg := Size.size_nonneg
  error_nonneg := Size.error_nonneg
  mono := Size.mono
  one := size_matrixClass.2 .one
  mul h k := (h.tensor k).mono (by linarith [mul_nonneg h.size_nonneg k.error_nonneg, mul_nonneg k.size_nonneg h.error_nonneg])
    (by linarith [mul_nonneg h.error_nonneg k.error_nonneg])

theorem sizes_mtx_iff_size_graph : H.sizes (matrixClass a) s δ ↔ H.Size a.1.graph s δ := size_matrixClass

theorem sizes_div (i : Indep a.1.graph b.1.graph) : H.sizes (matrixClass a / matrixClass b) s δ ↔ H.Size (a * b⁻¹).1.graph s δ := by
  rw [← sizes_mtx_iff_size_graph, matrixClass_mul_of_indep (Auto.indep_inv i.symm).symm, matrixClass_inv, div_eq_mul_inv]

instance : H.sizes.Cancels where
  add := Size.tensor
  inv h := sizes_mtx_iff_size_graph.2 (Size.inv h)
  trans {X Y Z s δ t ε} x y := by
    obtain ⟨a, b, c, i, j, k, rfl, rfl, rfl⟩ := InvertibleMatrixClass.exists_triple X Y Z
    exact (sizes_div j).2 (by convert ((sizes_div i).1 x).mul ((sizes_div k).1 y) using 3; group)

theorem size_mul_inv {X : InvertibleMatrixClass Ω} (h : H.sizes (matrixClass a / X) s δ) (k : H.sizes (matrixClass b / X) t ε) :
    H.Size (a * b⁻¹).1.graph (s + t) (δ + ε) ∧ H.Size (b⁻¹ * a).1.graph (s + t) (δ + ε) := by
  obtain ⟨c, i, j, rfl⟩ := X.exists_indep a b
  rw [sizes_div i] at h; rw [sizes_div j] at k
  refine ⟨by convert h.mul k.inv using 3; group, ?_⟩
  rw [(Auto.commute i).inv_right.eq] at h; rw [(Auto.commute j).inv_right.eq] at k
  rw [add_comm s, add_comm δ]; convert k.inv.mul h using 3; group

end General
end Grand
