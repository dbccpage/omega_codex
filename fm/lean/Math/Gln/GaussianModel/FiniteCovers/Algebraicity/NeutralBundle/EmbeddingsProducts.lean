import Gln.GaussianModel.Foundations.ChargedBits.Covariances
import Gln.GaussianModel.Foundations.Motives.Reductions.Automorphisms

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Host
open GaussianFoundations GaussianFoundations.Motives Equiv Set
open GaussianFoundations.TestsBoundedBy (move move_eq even odd halves)

section
variable {W : Lin} [Sited W] {ι : Type} [Finite ι] {S : Set Site} {X : W.Sub ι} {u w : Site ↪ Site}

theorem on_move (o : On S X) (u : Site ↪ Site) : On (u '' S) (move u X) := by
  obtain ⟨T, l, c, o⟩ := On.exists_countable o
  obtain ⟨g, h⟩ := Site.exists_extend c u.injective.injOn
  rw [move_eq o h]
  exact On.mono (On.image o g) ((image_congr h).subset.trans (image_mono l))

theorem on_range (u : Site ↪ Site) (X : W.Sub ι) : On (range u) (move u X) := by simpa using on_move (on_univ X) u

@[simp] theorem move_perm (g : Perm Site) (X : W.Sub ι) : move g.toEmbedding X = perm g X := move_eq (on_univ X) fun _ _ => rfl

theorem move_eq_self (o : On S X) (h : ∀ s ∈ S, u s = s) : move u X = X := (move_eq (g := 1) o fun s m => (h s m).symm).trans (perm_one X)

theorem move_move (u w : Site ↪ Site) (X : W.Sub ι) : move w (move u X) = move (u.trans w) X := by
  obtain ⟨S, c, o⟩ := exists_on X
  obtain ⟨g, a⟩ := Site.exists_extend c u.injective.injOn
  obtain ⟨h, b⟩ := Site.exists_extend (c.image g) w.injective.injOn
  rw [move_eq o a, move_eq (On.image o g) b, ← perm_mul, move_eq o fun s m => ?_]
  rw [Perm.mul_apply, b _ (mem_image_of_mem g m), a s m]; rfl

theorem move_square {u w u' w' : Site ↪ Site} (h : ∀ s, w (u s) = w' (u' s)) (X : W.Sub ι) : move w (move u X) = move w' (move u' X) := by
  rw [move_move, move_move, show u.trans w = u'.trans w' from Function.Embedding.ext h]

def left : GaussianFoundations.Flag.Map (W.Sub Unit) (W.Sub Unit) := .ofEmb (move even)

def right : GaussianFoundations.Flag.Map (W.Sub Unit) (W.Sub Unit) := .ofEmb (move odd)

theorem left_apply (X : W.Sub Unit) : left X = move even X := rfl

theorem right_apply (X : W.Sub Unit) : right X = move odd X := rfl

theorem disjoint_halves : Disjoint (range even) (range odd) := disjoint_range_iff.2 TestsBoundedBy.even_ne_odd

theorem on_left (X : W.Sub Unit) : On (range even) (left X) := on_range ..

theorem on_right (X : W.Sub Unit) : On (range even)ᶜ (right X) := On.compl (on_range ..) disjoint_halves

theorem exists_glue (d : Disjoint (range u) (range w)) : ∃ e : Site ↪ Site, (∀ s, e (even s) = u s) ∧ ∀ s, e (odd s) = w s :=
  ⟨halves.symm.toEmbedding.trans ⟨_, u.injective.sumElim w.injective (disjoint_range_iff.1 d)⟩, by simp [even], by simp [odd]⟩

end

variable {W : Lin} [World W] {φ ψ χ : GaussianFoundations.Flag.Map (W.Sub Unit) (W.Sub Unit)} {S T : Set Site}

theorem exists_move_smul (u : Site ↪ Site) (τ : Aut W) :
    ∃ σ : Aut W, On (range u) (Aut.graph σ) ∧ ∀ X : W.Sub Unit, move u (τ • X) = σ • move u X := by
  obtain ⟨S, c, o⟩ := exists_on (Aut.graph τ)
  obtain ⟨g, a⟩ := Site.exists_extend c u.injective.injOn
  refine ⟨Aut.copy g τ, by rw [Aut.graph_copy, ← move_eq o a]; exact on_range .., fun X => ?_⟩
  obtain ⟨T, d, x⟩ := exists_on X
  obtain ⟨h, b⟩ := Site.exists_extend (c.union d) u.injective.injOn
  rw [move_eq (Aut.on_smul (On.inl o) (On.inr x)) b, move_eq (On.inr x) b, Aut.perm_smul]
  congr 1
  refine Subtype.ext (Units.ext (Lin.Map.graph_injective ?_))
  exact (Aut.graph_copy τ h).trans ((On.congr o fun s m => (b s (.inl m)).trans (a s m).symm).trans (Aut.graph_copy τ g).symm)

def IsEmb (φ : GaussianFoundations.Flag.Map (W.Sub Unit) (W.Sub Unit)) : Prop := ∃ (τ : Aut W) (u : Site ↪ Site), ∀ X, φ X = τ • move u X

def IsProd (φ ψ : GaussianFoundations.Flag.Map (W.Sub Unit) (W.Sub Unit)) : Prop :=
  ∃ (τ : Aut W) (u w : Site ↪ Site), Disjoint (range u) (range w) ∧ (∀ X, φ X = τ • move u X) ∧ ∀ X, ψ X = τ • move w X

theorem isEmb_move (u : Site ↪ Site) : IsEmb (W := W) (.ofEmb (move u)) := ⟨1, u, by simp⟩

theorem isEmb_perm (g : Perm Site) : IsEmb (W := W) (.ofEmb (perm g)) := ⟨1, g.toEmbedding, by simp⟩

theorem isEmb_smul (τ : Aut W) : IsEmb (Aut.toMap τ) := ⟨τ, (1 : Perm Site).toEmbedding, fun X => show τ • X = _ by simp⟩

theorem isEmb_id : IsEmb (W := W) .id := ⟨1, (1 : Perm Site).toEmbedding, by simp⟩

theorem isProd : IsProd (W := W) left right := ⟨1, even, odd, disjoint_halves, by simp [left], by simp [right]⟩

theorem IsEmb.comp (k : IsEmb ψ) (h : IsEmb φ) : IsEmb (ψ.comp φ) := by
  obtain ⟨τ, u, a⟩ := h
  obtain ⟨τ', w, b⟩ := k
  obtain ⟨σ, -, e⟩ := exists_move_smul w τ
  exact ⟨τ' * σ, u.trans w, fun X => by simp only [Flag.Map.comp_apply, a, b, e, move_move, mul_smul]⟩

theorem IsProd.symm (h : IsProd φ ψ) : IsProd ψ φ := let ⟨τ, u, w, d, a, b⟩ := h; ⟨τ, w, u, d.symm, b, a⟩

theorem IsProd.left (h : IsProd φ ψ) : IsEmb φ := let ⟨τ, u, _, _, a, _⟩ := h; ⟨τ, u, a⟩

theorem IsProd.right (h : IsProd φ ψ) : IsEmb ψ := h.symm.left

theorem isEmb_left : IsEmb (W := W) left := isProd.left

theorem isEmb_right : IsEmb (W := W) right := isProd.right

theorem IsEmb.isProd (k : IsEmb χ) (h : IsProd φ ψ) : IsProd (χ.comp φ) (χ.comp ψ) := by
  obtain ⟨τ, u, u', d, a, a'⟩ := h
  obtain ⟨τ', w, b⟩ := k
  obtain ⟨σ, -, e⟩ := exists_move_smul w τ
  refine ⟨τ' * σ, u.trans w, u'.trans w, by simpa [disjoint_range_iff] using d, ?_, ?_⟩ <;>
    simp only [Flag.Map.comp_apply, a, a', b, e, move_move, mul_smul, implies_true]

theorem IsProd.comp_left (h : IsProd φ ψ) (k : IsEmb χ) : IsProd (φ.comp χ) ψ := by
  obtain ⟨τ, u, u', d, a, a'⟩ := h
  obtain ⟨τ', w, b⟩ := k
  obtain ⟨σ, o, e⟩ := exists_move_smul u τ'
  refine ⟨τ * σ, w.trans u, u', d.mono_left (range_comp_subset_range w u), fun X => ?_, fun X => ?_⟩
  · simp only [Flag.Map.comp_apply, a, b, e, move_move, mul_smul]
  · rw [a', mul_smul, Aut.smul_eq_self o (On.compl (on_range ..) d)]

theorem IsProd.comp_right (h : IsProd φ ψ) (k : IsEmb χ) : IsProd φ (ψ.comp χ) := (h.symm.comp_left k).symm

theorem IsProd.exists_emb (h : IsProd φ ψ) : ∃ χ : GaussianFoundations.Flag.Map (W.Sub Unit) (W.Sub Unit), IsEmb χ ∧ (∀ X, χ (Host.left X) = φ X) ∧ ∀ X, χ (Host.right X) = ψ X := by
  obtain ⟨τ, u, w, d, a, b⟩ := h
  obtain ⟨e, l, r⟩ := exists_glue d
  refine ⟨(Aut.toMap τ).comp (.ofEmb (move e)), ⟨τ, e, fun _ => rfl⟩, fun X => show τ • move e (move even X) = _ from ?_,
    fun X => show τ • move e (move odd X) = _ from ?_⟩
  · rw [a, move_move, show even.trans e = u from Function.Embedding.ext l]
  · rw [b, move_move, show odd.trans e = w from Function.Embedding.ext r]

theorem exists_isProd (s : S.Countable) (t : T.Countable) (d : Disjoint S T) :
    ∃ φ ψ : GaussianFoundations.Flag.Map (W.Sub Unit) (W.Sub Unit), IsProd φ ψ ∧ (∀ X, On S X → φ X = X) ∧ ∀ X, On T X → ψ X = X := by
  obtain ⟨g, a⟩ := Site.exists_extend s even.injective.injOn
  obtain ⟨h, b⟩ := Site.exists_extend t odd.injective.injOn
  obtain ⟨k, l, r⟩ := Site.exists_glue₂ s t g h d (by
    rw [image_congr a, image_congr b]; exact disjoint_halves.mono (image_subset_range ..) (image_subset_range ..))
  refine ⟨_, _, (isEmb_perm k⁻¹).isProd isProd, fun X o => ?_, fun X o => ?_⟩
  · simp [left, move_eq o fun s m => (l s m).trans (a s m)]
  · simp [right, move_eq o fun s m => (r s m).trans (b s m)]

theorem exists_prod (h : IsProd φ ψ) : ∃ Φ : GaussianFoundations.Flag.Map (W.Sub Unit) (W.Sub Unit), IsProd Φ (right.comp ψ) ∧
    (∀ Y, Φ (left Y) = left Y) ∧ ∀ Z, Φ (right Z) = right (φ Z) := by
  obtain ⟨τ, u, w, d, a, b⟩ := h
  obtain ⟨σ, o, c⟩ := exists_move_smul odd τ
  obtain ⟨e, l, r⟩ := exists_glue (u := even) (w := u.trans odd) (by simp [disjoint_range_iff])
  refine ⟨(Aut.toMap σ).comp (.ofEmb (move e)), ⟨σ, e, w.trans odd, disjoint_range_iff.2 fun s t => ?_, fun _ => rfl, fun X => ?_⟩,
    fun Y => show σ • move e (left Y) = _ from ?_, fun Z => show σ • move e (right Z) = _ from ?_⟩
  · obtain ⟨s, rfl⟩ | ⟨s, rfl⟩ := TestsBoundedBy.even_or_odd s <;> simp [l, r, disjoint_range_iff.1 d]
  · simp only [Flag.Map.comp_apply, right_apply, b, c, move_move]
  · simp only [left_apply, move_move, show even.trans e = even from Function.Embedding.ext l]
    exact Aut.smul_eq_self o (On.compl (on_range ..) disjoint_halves.symm)
  · simp only [right_apply, a, c, move_square (u' := u) (w' := odd) r]

theorem IsEmb.exists_tensor (h : IsEmb φ) : ∃ Φ : GaussianFoundations.Flag.Map (W.Sub Unit) (W.Sub Unit), IsEmb Φ ∧ (∀ Y, Φ (left Y) = left Y) ∧
    ∀ Z, Φ (right Z) = right (φ Z) := (Host.isProd.comp_right h).exists_emb

theorem IsEmb.exists_perm (h : IsEmb φ) (c : S.Countable) : ∃ (τ : Aut W) (g : Perm Site), ∀ X, On S X → φ X = τ • perm g X :=
  let ⟨τ, u, a⟩ := h
  let ⟨g, b⟩ := Site.exists_extend c u.injective.injOn
  ⟨τ, g, fun X o => by rw [a, move_eq o b]⟩

theorem IsEmb.exists_emb (h : IsEmb φ) : ∃ e : Emb W W, ∀ X, φ X = e X :=
  let ⟨τ, u, a⟩ := h
  ⟨(Aut.emb τ).comp (move u), by simpa using a⟩

end FiniteCoverTheory.DivisibilityMarkings.Host
