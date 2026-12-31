import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickDiagonal.Separation
import Gln.GaussianModel.AllRanks.Variety.StructureModule

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.Layers

open Grand GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Filter Topology Set FormsAsCovers.Blur.Diagonal
open QuaternionForms hiding red ulim
open Grand.Variety (late ev od tens tens_subset commute_evenEmbedding_oddEmbedding evenEmbedding_apart_oddEmbedding norm_hom)

section

variable {E : Type} [VField E] {θ θ' ε ε' r α β : ℝ} {T T' : Set E}

def Shared (θ ε : ℝ) (T : Set E) : Prop := ∃ e : E, ‖e‖ ≤ ε ∧ ∀ a ∈ T, ∃ b, θ ≤ v (a - e * b)

namespace Shared

theorem mono (l : θ' ≤ θ) (k : ε ≤ ε') (s : T' ⊆ T) : Shared θ ε T → Shared θ' ε' T'
  | ⟨e, n, h⟩ => ⟨e, n.trans k, fun a m => (h a (s m)).imp fun _ => (EReal.coe_le_coe l).trans⟩

theorem union : Shared θ ε T → Shared θ ε' T' → Shared θ (ε + ε') (T ∪ T')
  | ⟨e, n, h⟩, ⟨e', n', h'⟩ => by
    obtain ⟨y, x, x', l⟩ := letI : Variety.Consts E E := ⟨.id E⟩; Variety.exists_ideal_sup E e e'
    obtain ⟨⟨c, rfl⟩, c', rfl⟩ := And.intro (x (dvd_refl e)) (x' (dvd_refl e'))
    exact ⟨y, by linarith, fun a m => m.elim (fun m => (h a m).elim fun b k => ⟨_, mul_assoc y c b ▸ k⟩) fun m => (h' a m).elim fun b k => ⟨_, mul_assoc y c' b ▸ k⟩⟩

theorem of_le (h : ∀ a ∈ T, θ ≤ v a) : Shared θ 0 T := ⟨0, by simp, by simpa⟩

theorem of_rks (a : E) : Shared θ (rks θ a) {a} := let ⟨c, s⟩ := exists_splits θ a; ⟨a * c, s.rank_left.le, by rintro _ rfl; exact ⟨_, s.rest⟩⟩

theorem closure : Shared θ ε T → Shared θ ε (AddSubmonoid.closure (image2 (· * ·) T {c | 0 ≤ v c}) : Set E)
  | ⟨e, n, h⟩ => ⟨e, n, fun _ => AddSubmonoid.closure_induction (forall_mem_image2.2 fun a m c p => (h a m).elim fun b l =>
    ⟨b * c, by simpa only [sub_mul, mul_assoc] using l.trans (v_le_mul_right p _)⟩) ⟨0, by simp⟩
      fun _ _ _ _ ⟨b, x⟩ ⟨c, y⟩ => ⟨b + c, by simpa only [mul_add, add_sub_add_comm] using le_v_add x y⟩⟩

theorem left {c : E} (p : 0 ≤ v c) : Shared θ ε T → Shared θ ε ((c * ·) '' T)
  | ⟨e, n, h⟩ => ⟨c * e, (rank_mul_le_right ..).trans n, forall_mem_image.2 fun a m => (h a m).imp fun b l => by
    simpa only [mul_sub, mul_assoc] using l.trans (v_le_mul_left p _)⟩

protected theorem tens (int : ∀ a ∈ T, 0 ≤ v a) : Shared θ ε T → Shared r α T' → Shared (r - θ) β T' → Shared r (ε * α + β) (tens T T')
  | ⟨e, n, h⟩, ⟨e₁, n₁, h₁⟩, ⟨e₂, n₂, h₂⟩ => by
    have one {e : E} {ε} (l : ‖e‖ ≤ ε) : Shared r ε {a | ∃ b, r ≤ v (a - e * b)} := ⟨e, l, fun _ => id⟩
    have val {x y : ℝ} {a b : E} (p : x ≤ v a) (q : y ≤ v b) : (x + y : ℝ) ≤ v (ev a * od b) := le_v_mul (p.trans (v_smul _ a).ge) (q.trans (v_smul _ b).ge)
    refine ((one ((evenEmbedding_apart_oddEmbedding e e₁).rank_mul.trans_le (by simp only [norm_hom]; exact mul_le_mul n n₁ (norm_nonneg _) ((norm_nonneg _).trans n)))).union
      (one ((norm_hom od e₂).trans_le n₂))).closure.mono le_rfl le_rfl (tens_subset.2 fun a m t k => ?_)
    obtain ⟨b, p, l⟩ : ∃ b, 0 ≤ v (e * b) ∧ θ ≤ v (a - e * b) := (le_total θ 0).elim (fun l => ⟨0, by simpa using (EReal.coe_le_coe l).trans (int a m)⟩) fun l =>
      (h a m).imp fun b k => ⟨by simpa using le_v_add (int a m) (((EReal.coe_le_coe l).trans k).trans (v_neg _).ge), k⟩
    obtain ⟨⟨b₁, l₁⟩, b₂, l₂⟩ := And.intro (h₁ t k) (h₂ t k)
    rw [show ev a * od t = ev (e * b) * od t * 1 + ev (a - e * b) * od t * 1 by simp [sub_mul]]
    refine add_mem (AddSubmonoid.subset_closure (mem_image2_of_mem (.inl ⟨ev b * od b₁, ?_⟩) v_one.ge))
      (AddSubmonoid.subset_closure (mem_image2_of_mem (.inr ⟨ev (a - e * b) * od b₂, ?_⟩) v_one.ge))
    · simpa [mul_sub, (commute_evenEmbedding_oddEmbedding b e₁).mul_mul_mul_comm] using val (x := 0) p l₁
    · generalize a - e * b = c at l
      simpa only [add_sub_cancel, map_sub, map_mul, mul_sub, (commute_evenEmbedding_oddEmbedding c e₂).left_comm] using val l l₂

end Shared

end

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] (P : Pair L n) {A A' : Set (Label n)} {θ θ' ε ε' r α β : ℝ}

open Blur.Contact (value)

local notation "𝔽" => Op (Sht (matrices L) n)

def fixedHom : 𝔽 →ₒ P.F₁ := (ofOp P.F₁).comp (.ofFEmb P.emb)

def plain : Subring P.F := .closure (range (P.y <| P.fixed ·) ∪ range (P.x <| P.fixed ·))

structure Spot where
  E : Type
  [field : VField E]
  (y x : SitedFieldEmbedding (Sht (matrices L) n) (lin E))
  label : Label n
  near : Blur.Contact.IsContact (y.comp (Sht.act _ label.1)) x
  z : plain P →+* E
  left (a : 𝔽) : z ⟨_, Subring.subset_closure (.inl ⟨a, rfl⟩)⟩ = value y a
  right (a : 𝔽) : z ⟨_, Subring.subset_closure (.inr ⟨a, rfl⟩)⟩ = value x a
  rank (a : plain P) : ‖z a‖ ≤ ‖a.1‖

attribute [instance] Spot.field

variable {P} {T T' : Set P.F} {a b : P.F} {φ : P.F →ₒ P.F}

theorem y_plain (a) : P.y (P.fixed a) ∈ plain P := Subring.subset_closure (.inl ⟨a, rfl⟩)
theorem x_plain (a) : P.x (P.fixed a) ∈ plain P := Subring.subset_closure (.inr ⟨a, rfl⟩)

theorem map_plain (φ : P.F →+* P.F) (ψ : 𝔽 → 𝔽) (h : ∀ a, φ (P.y (P.fixed a)) = P.y (P.fixed (ψ a)) ∧ φ (P.x (P.fixed a)) = P.x (P.fixed (ψ a))) : plain P ≤ (plain P).comap φ :=
  Subring.closure_le.2 (by rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩) <;> simp [h, y_plain, x_plain])

theorem smul_fixed (γ : 𝔖) (j : P.F₁ →ₒ P.F) (a) : γ • j (P.fixed a) = j (P.fixed (γ • a)) := (map_smul (j.comp (fixedHom P)) γ a).symm

theorem copy_plain (γ : 𝔖) (m : a ∈ plain P) : γ • a ∈ plain P := map_plain (MulSemiringAction.toRingHom 𝔖 _ γ) _ (fun _ => ⟨smul_fixed .., smul_fixed ..⟩) m

theorem value_comp {E : Type} [VField E] (y : SitedFieldEmbedding (Sht (matrices L) n) (lin E)) (σ : SitedFieldEmbedding (Sht (matrices L) n) (Sht (matrices L) n)) (a) :
    value (y.comp σ) a = value y (OpHom.ofFEmb σ a) := (toOp E).injective (Op.graph_inj.1 (by simp [Blur.Contact.graph_value]))

theorem lifts_fixed {σ} (l : P.Lifts φ σ σ) (a) : φ (P.y (P.fixed a)) = P.y (P.fixed (OpHom.ofFEmb σ a)) ∧ φ (P.x (P.fixed a)) = P.x (P.fixed (OpHom.ofFEmb σ a)) := by
  have one {j : P.F₁ →ₒ P.F} : (∃ ψ : P.F₁ →ₒ P.F₁, φ.comp j = j.comp ψ ∧ (linEmb ψ).comp P.emb = P.emb.comp σ) → φ (j (P.fixed a)) = j (P.fixed (OpHom.ofFEmb σ a)) :=
    fun ⟨ψ, e, k⟩ => congr($e (P.fixed a)).trans <| congrArg j <| (toOp _).injective <| Op.graph_inj.1 <| (linEmb_graph ψ _).symm.trans <| by
      simpa [Pair.fixed] using congr($k a.graph)
  exact ⟨one l.1, one l.2⟩

namespace Spot

variable (p : Spot P)

open Classical in
def val (a : P.F) : p.E := if m : a ∈ plain P then p.z ⟨a, m⟩ else 0

theorem val_eq (m : a ∈ plain P) : p.val a = p.z ⟨a, m⟩ := dite_eq_left m

@[simp] theorem val_y (a) : p.val (P.y (P.fixed a)) = value p.y a := (p.val_eq _).trans (p.left a)
@[simp] theorem val_x (a) : p.val (P.x (P.fixed a)) = value p.x a := (p.val_eq _).trans (p.right a)

theorem val_add (x : a ∈ plain P) (y : b ∈ plain P) : p.val (a + b) = p.val a + p.val b := by rw [p.val_eq x, p.val_eq y, ← map_add]; exact p.val_eq _
theorem val_sub (x : a ∈ plain P) (y : b ∈ plain P) : p.val (a - b) = p.val a - p.val b := by rw [p.val_eq x, p.val_eq y, ← map_sub]; exact p.val_eq _
theorem val_mul (x : a ∈ plain P) (y : b ∈ plain P) : p.val (a * b) = p.val a * p.val b := by rw [p.val_eq x, p.val_eq y, ← map_mul]; exact p.val_eq _

@[elab_as_elim] theorem _root_.FormsAsCovers.Summit.Diagonal.Layers.plain_induction {q : P.F → Prop} (m : a ∈ plain P) (gen : ∀ a, q (P.y (P.fixed a)) ∧ q (P.x (P.fixed a)))
    (step : ∀ a b, a ∈ plain P → b ∈ plain P → q a → q b → q (a + b) ∧ q (a * b)) : q a :=
  Subring.closure_induction (by rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩) <;> simp [gen]) (by simpa using gen 0) (by simpa using gen 1) (fun a b x y h k => (step a b x y h k).1)
    (fun a x h => by simpa using (step _ a (y_plain (-1)) x (gen _).1 h).2) (fun a b x y h k => (step a b x y h k).2) m

theorem value_y (a) : value p.y (translate p.label a) = value (p.y.comp (Sht.act _ p.label.1)) a := (value_comp ..).symm

theorem _root_.FormsAsCovers.Summit.Diagonal.Layers.translate_mul (g h : Label n) (a : 𝔽) : translate g (translate h a) = translate (g * h) a :=
  Op.graph_inj.1 (by simp [Sht.act_act _ g.2.1 h.2.1])

theorem int (m : a ∈ plain P) : 0 ≤ v (p.val a) := plain_induction m
  (fun a => ⟨by simpa [← value_y, translate_mul] using p.near.left.v_nonneg (translate p.label⁻¹ a), by simpa using p.near.right.v_nonneg a⟩)
  fun _ _ x y h k => ⟨p.val_add x y ▸ le_v_add h k, p.val_mul x y ▸ v_mul_nonneg h k⟩

theorem val_map (q : Spot P) (φ : P.F →+* P.F) (ψ : q.E →+* p.E) (l : plain P ≤ (plain P).comap φ)
    (h : ∀ a, p.val (φ (P.y (P.fixed a))) = ψ (value q.y a) ∧ p.val (φ (P.x (P.fixed a))) = ψ (value q.x a)) (m : a ∈ plain P) : p.val (φ a) = ψ (q.val a) :=
  plain_induction m (by simpa using h) fun _ _ x y h k => by simp [p.val_add (l x) (l y), p.val_mul (l x) (l y), q.val_add x y, q.val_mul x y, h, k]

theorem val_copy (γ : 𝔖) (a) : p.val (γ • a) = γ • p.val a := by
  by_cases m : a ∈ plain P
  · have e (y : SitedFieldEmbedding (Sht (matrices L) n) (lin p.E)) (a) : value y (γ • a) = γ • value y a := map_smul ((ofOp p.E).comp (.ofFEmb y)) γ a
    exact p.val_map p (MulSemiringAction.toRingHom 𝔖 _ γ) (MulSemiringAction.toRingHom 𝔖 _ γ) (fun _ => copy_plain γ) (by simp [smul_fixed, e]) m
  · simp [val, m, show γ • a ∉ plain P from fun k => m (by simpa using copy_plain γ⁻¹ k)]

theorem val_move (J a) : p.val (move J a) = move J (p.val a) := map_move J p.val p.val_copy a

end Spot

variable (P) in
structure Low (A : Set (Label n)) (θ ε : ℝ) (T : Set P.F) : Prop where
  plain : T ⊆ plain P
  shared (p : Spot P) : p.label ∈ A → Shared θ ε (p.val '' T)

namespace Low

theorem mono (h : Low P A θ ε T) (a : θ' ≤ θ) (b : ε ≤ ε') (c : T' ⊆ T) : Low P A θ' ε' T' := ⟨c.trans h.1, fun p m => (h.2 p m).mono a b (image_mono c)⟩

theorem subset (h : Low P A θ ε T) (l : A' ⊆ A) : Low P A' θ ε T := ⟨h.1, fun p m => h.2 p (l m)⟩

theorem labels (h : Low P A θ ε T) (k : Low P A' θ ε T) : Low P (A ∪ A') θ ε T := ⟨h.1, fun p m => m.elim (h.2 p) (k.2 p)⟩

theorem of_plain (h : T ⊆ Layers.plain P) : Low P A 0 0 T := ⟨h, fun p _ => .of_le (forall_mem_image.2 fun _ m => p.int (h m))⟩

theorem of_rks (m : a ∈ Layers.plain P) (h : ∀ p : Spot P, p.label ∈ A → rks θ (p.val a) ≤ ε) : Low P A θ ε {a} :=
  ⟨by simpa, fun p k => (Shared.of_rks _).mono le_rfl (h p k) (by simp)⟩

theorem of_norm (m : a ∈ Layers.plain P) (h : ‖a‖ ≤ ε) : Low P A θ ε {a} := of_rks m fun p _ => by grw [rks_le_rank, p.val_eq m, p.rank, h]

theorem union (h : Low P A θ ε T) (k : Low P A θ ε' T') : Low P A θ (ε + ε') (T ∪ T') := ⟨union_subset h.1 k.1, fun p m => image_union .. ▸ (h.2 p m).union (k.2 p m)⟩

theorem iUnion {ι : Type} {N : ι → Set P.F} {ε : ι → ℝ} (s : Finset ι) (h : ∀ j, Low P A θ (ε j) (N j)) : Low P A θ (∑ j ∈ s, ε j) (⋃ j ∈ s, N j) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨by simp, fun _ _ => .of_le (by simp)⟩
  | insert j s n ih => rw [Finset.sum_insert n, Finset.set_biUnion_insert]; exact (h j).union ih

theorem span (h : Low P A θ ε T) (l : T' ⊆ Submodule.span (Layers.plain P).op T) : Low P A θ ε T' := by
  have one {f} (m : f ∈ T') : f ∈ Layers.plain P ∧ ∀ p : Spot P, p.val f ∈ AddSubmonoid.closure (image2 (· * ·) (p.val '' T) {c | 0 ≤ v c}) := by
    obtain ⟨k, c, g, e⟩ := Submodule.mem_span_set'.1 (l m)
    obtain rfl : ∑ i, (g i).1 * (c i).1.unop = f := e
    clear m
    induction (Finset.univ : Finset (Fin k)) using Finset.induction with
    | empty => exact ⟨zero_mem _, fun p => by simp [show p.val 0 = 0 by simpa using p.val_y 0]⟩
    | insert i s ne ih =>
      have x := h.1 (g i).2
      have y : (c i).1.unop ∈ Layers.plain P := (c i).2
      rw [Finset.sum_insert ne]
      refine ⟨add_mem (mul_mem x y) ih.1, fun p => ?_⟩
      rw [p.val_add (mul_mem x y) ih.1, p.val_mul x y]
      exact add_mem (AddSubmonoid.subset_closure (mem_image2_of_mem (mem_image_of_mem _ (g i).2) (p.int y))) (ih.2 p)
  exact ⟨fun _ m => (one m).1, fun p m => (h.2 p m).closure.mono le_rfl le_rfl (image_subset_iff.2 fun _ m => (one m).2 p)⟩

theorem add (h : Low P A θ ε {a}) (k : Low P A θ ε' {b}) : Low P A θ (ε + ε') {a + b} :=
  (h.union k).span (singleton_subset_iff.2 (add_mem (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))))

theorem perturb {ι : Type} [Fintype ι] {a b : ι → P.F} (h : Low P A θ ε (range a)) (m : ∀ j, b j ∈ Layers.plain P) (l : ε + ∑ j, ‖b j - a j‖ ≤ ε') : Low P A θ ε' (range b) :=
  ((h.union (.iUnion .univ fun j => of_norm (sub_mem (m j) (h.1 ⟨j, rfl⟩)) le_rfl)).mono le_rfl l le_rfl).span <| range_subset_iff.2 fun j =>
    add_sub_cancel (a j) (b j) ▸ add_mem (Submodule.subset_span (.inl ⟨j, rfl⟩)) (Submodule.subset_span (.inr (mem_iUnion₂.2 ⟨j, by simp, rfl⟩)))

theorem right (h : Low P A θ ε {a}) (m : b ∈ Layers.plain P) : Low P A θ ε {a * b} :=
  h.span (singleton_subset_iff.2 (Submodule.smul_mem _ (⟨.op b, m⟩ : (Layers.plain P).op) (Submodule.mem_span_singleton_self a)))

theorem left (h : Low P A θ ε {a}) (m : b ∈ Layers.plain P) : Low P A θ ε {b * a} :=
  ⟨singleton_subset_iff.2 (mul_mem m (h.1 rfl)), fun p k => by simpa [p.val_mul m (h.1 rfl)] using (h.2 p k).left (p.int m)⟩

theorem moved (h : Low P A θ ε T) (J) : Low P A θ ε (move J '' T) := ⟨image_subset_iff.2 fun _ m => copy_plain _ (h.1 m), fun p m =>
  let ⟨e, n, k⟩ := h.2 p m
  ⟨moveHom J e, (norm_hom ..).trans_le n, forall_mem_image.2 <| forall_mem_image.2 fun a i => (k _ ⟨a, i, rfl⟩).elim fun b l => ⟨moveHom J b, by
    rw [show p.val _ = moveHom J _ from p.val_move J a, ← map_mul, ← map_sub]; exact l.trans (v_smul ..).ge⟩⟩⟩

protected theorem tens (h : Low P A θ ε T) (x : Low P A r α T') (y : Low P A (r - θ) β T') : Low P A r (ε * α + β) (tens T T') :=
  ⟨tens_subset.2 fun _ a _ b => mul_mem (copy_plain _ (h.1 a)) (copy_plain _ (x.1 b)), fun p m =>
    ((h.2 p m).tens (forall_mem_image.2 fun _ k => p.int (h.1 k)) (x.2 p m) (y.2 p m)).mono le_rfl le_rfl <| image_subset_iff.2 <| tens_subset.2 fun a i b j =>
      (Variety.mem_tens (S := p.val '' T) (T := p.val '' T')).2 ⟨_, ⟨a, i, rfl⟩, _, ⟨b, j, rfl⟩, .symm <| (p.val_mul (a := ev a) (b := od b) (copy_plain _ (h.1 i)) (copy_plain _ (x.1 j))).trans
        (congrArg₂ _ (p.val_move ..) (p.val_move ..))⟩⟩

theorem flow {ξ : ℝ} (h : Low P A θ ε T) (l : P.Lifts φ (Sht.flow _ n ξ) (Sht.flow _ n ξ)) : Low P A (ξ.exp * θ) ε (φ '' T) := by
  have sub := map_plain φ.toRingHom _ (lifts_fixed l)
  refine ⟨image_subset_iff.2 fun _ m => sub (h.1 m), fun p m => ?_⟩
  have s := Rescale.scales (E := p.E) (inv_pos.2 ξ.exp_pos)
  have onto : Function.Surjective (Rescale.of (E := p.E) ξ.exp⁻¹) := Rescale.surjective_of
  have e (y : SitedFieldEmbedding (Sht (matrices L) n) (lin p.E)) (a) : Rescale.of ξ.exp⁻¹ (value y (OpHom.ofFEmb (Sht.flow _ n ξ) a)) =
      value ((linEmb (Rescale.of ξ.exp⁻¹)).comp (y.comp (Sht.flow _ n ξ))) a :=
    (toOp _).injective (Op.graph_inj.1 ((linEmb_graph ..).symm.trans (by simp [Blur.Contact.graph_value])))
  let q : Spot P := ⟨Rescale p.E ξ.exp⁻¹, (linEmb (Rescale.of ξ.exp⁻¹)).comp (p.y.comp (Sht.flow _ n ξ)), (linEmb (Rescale.of ξ.exp⁻¹)).comp (p.x.comp (Sht.flow _ n ξ)), p.label,
    by convert p.near.flow ξ s using 1 <;> exact SitedFieldEmbedding.ext (by simp [Sht.act_flow]), ((Rescale.of _).toRingHom.comp p.z).comp (φ.toRingHom.restrict _ _ sub),
    fun a => (congrArg _ ((p.val_eq _).symm.trans ((congrArg _ (lifts_fixed l a).1).trans (p.val_y _)))).trans (e ..),
    fun a => (congrArg _ ((p.val_eq _).symm.trans ((congrArg _ (lifts_fixed l a).2).trans (p.val_x _)))).trans (e ..), fun _ => (p.rank _).trans (φ.rank_map _).le⟩
  obtain ⟨e, n, k⟩ := onto.exists.1 (h.2 q m)
  refine ⟨e, n, forall_mem_image.2 <| forall_mem_image.2 fun a i => (onto.exists.1 (k _ ⟨a, i, rfl⟩)).imp fun b l => ?_⟩
  rw [show q.val a = Rescale.of _ (p.val (φ a)) from (q.val_eq (h.1 i)).trans (congrArg (Rescale.of _) (p.val_eq _).symm), ← map_mul, ← map_sub] at l
  grw [EReal.coe_mul, l, s.2, ← mul_assoc, ← EReal.coe_mul]; simp

theorem congruence (a : 𝔽) (h : Label n) (pos : 0 < ε) : ∃ A ∈ 𝓝 h, ∀ᶠ θ in 𝓝[>] 0, Low P A θ ε {P.y (P.fixed (translate h a)) - P.x (P.fixed a)} := by
  obtain ⟨θ, z, near⟩ := Blur.Contact.matrix_congruence a (half_pos pos)
  refine ⟨_, eventually_translate h a (half_pos pos), nhdsWithin_le_nhds ((eventually_le_nhds z).mono fun _ l =>
    (of_rks (sub_mem (y_plain _) (x_plain _)) fun p m => ?_).mono l le_rfl le_rfl)⟩
  have := (near _ _ _ p.near).le
  rw [← p.value_y] at this
  grw [p.val_sub (y_plain _) (x_plain _), p.val_y, p.val_x, ← sub_add_sub_cancel _ (value p.y (translate p.label a)), rks_add_le, this, rks_le_rank, ← map_sub, norm_hom]
  linarith [m.out]

end Low

end FormsAsCovers.Summit.Diagonal.Layers
