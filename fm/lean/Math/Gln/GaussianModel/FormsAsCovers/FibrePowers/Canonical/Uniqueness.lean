import Gln.GaussianModel.AllRanks.ShtukaField.FrameComparison

noncomputable section
namespace FormsAsCovers.Powers.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass Grand Filter Topology

variable {K F Ω Ω' : Lin} [Tensor K] [Tensor F] [Tensor Ω] [Tensor Ω'] {𝒲 : Ultrafilter ℕ} {J J' ι : Type} [Fintype J] [Fintype J'] [Finite ι] {ε : ℝ}

def IsValue (p : SitedFieldEmbedding F (FieldUltrapower 𝒲 K)) (ε : ℝ) (X : F.Sub ι) (Y : K.Sub ι) : Prop := ∀ C : K.Sub ι, rk (p X ⊓ udiag 𝒲 K C) ≤ rk (Y ⊓ C) + ε

def IsUniform (p : SitedFieldEmbedding F (FieldUltrapower 𝒲 K)) : Prop :=
  ∀ ⦃ι : Type⦄ [Finite ι] (X : F.Sub ι), ∃ Y : ℕ → K.Sub ι, ulim 𝒲 Y = p X ∧ ∀ ε > 0, ∀ᶠ ω in 𝒲, IsValue p ε X (Y ω)

def meet (b : SitedFieldEmbedding K Ω) (e : J → SitedFieldEmbedding F Ω) (X : J → F.Sub ι) (C : K.Sub ι) : Ω.Sub ι := Finset.univ.inf (fun j => e j (X j)) ⊓ b C

structure IsFree (p : SitedFieldEmbedding F (FieldUltrapower 𝒲 K)) (b : SitedFieldEmbedding K Ω) (e : J → SitedFieldEmbedding F Ω) : Prop where
  le {ι : Type} [Finite ι] {ε : ℝ} {X : J → F.Sub ι} {Y : J → K.Sub ι} : (∀ j, IsValue p ε (X j) (Y j)) →
    ∀ C, rk (meet b e X C) ≤ rk (Finset.univ.inf Y ⊓ C) + Fintype.card J * ε
  ge {ι : Type} [Finite ι] {ε : ℝ} (X : J → F.Sub ι) (C) : 0 < ε → ∃ Y : J → K.Sub ι, (∀ j, IsValue p ε (X j) (Y j)) ∧ rk (Finset.univ.inf Y ⊓ C) ≤ rk (meet b e X C) + ε

variable {p : SitedFieldEmbedding F (FieldUltrapower 𝒲 K)} {b : SitedFieldEmbedding K Ω} {e : J → SitedFieldEmbedding F Ω} {b' : SitedFieldEmbedding K Ω'} {e' : J → SitedFieldEmbedding F Ω'}

theorem IsValue.mono {X : F.Sub ι} {Y δ} (h : IsValue p ε X Y) (l : ε ≤ δ) : IsValue p δ X Y := fun C => by grw [h C, l]

theorem emb_inf (σ : SitedFieldEmbedding Ω Ω') {α : Type} (s : Finset α) (X : α → Ω.Sub ι) : σ (s.inf X) = s.inf fun a => σ (X a) :=
  Finset.apply_inf_eq_inf_comp (σ ·) (by simp) (by simp)

theorem emb_meet (σ : SitedFieldEmbedding Ω Ω') (X : J → F.Sub ι) (C) : σ (meet b e X C) = meet (σ.comp b) (σ.comp <| e ·) X C := by simp [meet, emb_inf]

theorem inf_equiv {α : Type*} [SemilatticeInf α] [OrderTop α] (π : J' ≃ J) (f : J → α) : Finset.univ.inf (f <| π ·) = Finset.univ.inf f := by
  rw [← Finset.univ_map_equiv_to_embedding π, Finset.inf_map]; rfl

def Keeps (p : SitedFieldEmbedding F (FieldUltrapower 𝒲 K)) (α : SitedFieldEmbedding F F) (β : SitedFieldEmbedding K K) : Prop :=
  ∀ ⦃ι : Type⦄ [Finite ι] (X : F.Sub ι) (C), rk (p (α X) ⊓ udiag 𝒲 K (β C)) = rk (p X ⊓ udiag 𝒲 K C)

theorem Keeps.isValue {α β} (h : Keeps p α β) (onto : Function.Surjective fun C : K.Sub ι => β C) {X : F.Sub ι} {Y} : IsValue p ε (α X) (β Y) ↔ IsValue p ε X Y :=
  onto.forall.trans (forall_congr' fun C => by rw [h, show rk (β Y ⊓ β C) = rk (β (Y ⊓ C)) from congrArg rk (by simp), β.toEmb.rk_eq])

namespace IsFree

theorem map_iff (σ : SitedFieldEmbedding Ω Ω') : IsFree p (σ.comp b) (σ.comp <| e ·) ↔ IsFree p b e := by
  have same {ι : Type} [Finite ι] (X : J → F.Sub ι) (C) : rk (meet (σ.comp b) (σ.comp <| e ·) X C) = rk (meet b e X C) := by rw [← emb_meet]; simp
  constructor <;> exact fun h => ⟨fun v C => by simpa only [same] using h.le v C, fun X C z => by simpa only [same] using h.ge X C z⟩

theorem zero [IsEmpty J] : IsFree p b e := ⟨by simp [meet], fun _ _ z => ⟨isEmptyElim, isEmptyElim, by simp [meet, z.le]⟩⟩

theorem succ {u : ℕ} {e : Fin u → SitedFieldEmbedding F Ω} (h : IsFree p b e) (uniform : IsUniform p) :
    IsFree p ((udiag 𝒲 Ω).comp b) (Fin.cons ((b.upow 𝒲).comp p) fun j => (udiag 𝒲 Ω).comp (e j)) := by
  have split {α : Type} [SemilatticeInf α] [OrderTop α] (f : Fin (u + 1) → α) : Finset.univ.inf f = f 0 ⊓ Finset.univ.inf fun j : Fin u => f j.succ := by
    rw [Fin.univ_succ, Finset.inf_cons, Finset.inf_map]; rfl
  have lim {ι : Type} [Finite ι] {X : Fin (u + 1) → F.Sub ι} {Y} (eq : ulim 𝒲 Y = p (X 0)) (C) : Tendsto (fun ω => rk (meet b e (X ·.succ) (Y ω ⊓ C))) 𝒲
      (𝓝 (rk (meet ((udiag 𝒲 Ω).comp b) (Fin.cons ((b.upow 𝒲).comp p) fun j => (udiag 𝒲 Ω).comp (e j)) X C))) := by
    convert tendsto_rk_ultralimit 𝒲 fun ω => meet b e (X ·.succ) (Y ω ⊓ C) using 3
    simp [meet, split, ← eq, emb_inf, inf_assoc, inf_left_comm]
  refine ⟨fun {ι _ ε X Y} v C => ?_, fun {ι _ ε} X C z => ?_⟩ <;> obtain ⟨Z, eq, near⟩ := uniform (X 0)
  · refine (le_of_tendsto_of_tendsto' (lim eq C) ((tendsto_rk_ultralimit 𝒲 _).add_const _) fun ω => h.le (v ·.succ) _).trans ?_
    rw [show (ulim 𝒲 fun ω => Finset.univ.inf (Y <| Fin.succ ·) ⊓ (Z ω ⊓ C)) = p (X 0) ⊓ udiag 𝒲 K (Finset.univ.inf (Y <| Fin.succ ·) ⊓ C) by simp [← eq, inf_left_comm]]
    grw [v 0 _, split, inf_assoc]; simp; linarith
  · obtain ⟨ω, v, l⟩ := ((near ε z).and ((lim eq C).eventually_le_const (lt_add_of_pos_right _ (half_pos z)))).exists
    obtain ⟨Y, w, l'⟩ := h.ge (X ·.succ) (Z ω ⊓ C) (half_pos z)
    refine ⟨Fin.cons (Z ω) Y, Fin.cases v fun j => (w j).mono (half_le_self z.le), ?_⟩
    rw [split, inf_assoc, inf_left_comm]
    simp only [Fin.cons_zero, Fin.cons_succ]; linarith

theorem rk_eq (h : IsFree p b e) (h' : IsFree p b' e') (X : J → F.Sub ι) (C) : rk (meet b e X C) = rk (meet b' e' X C) := eq_of_forall_dist_le fun δ z => by
  obtain ⟨ε, z, small⟩ := exists_pos_mul_lt z (Fintype.card J + 1)
  obtain ⟨Y, v, l⟩ := h.ge X C z
  obtain ⟨Y', v', l'⟩ := h'.ge X C z
  exact abs_sub_le_iff.2 ⟨by linarith [h.le v' C], by linarith [h'.le v C]⟩

theorem reindex (h : IsFree p b e) (π : J' ≃ J) : IsFree p b (e <| π ·) := by
  have same {ι : Type} [Finite ι] (X : J' → F.Sub ι) (C) : meet b (e <| π ·) X C = meet b e (X <| π.symm ·) C := by simp [meet, ← inf_equiv π]
  refine ⟨fun v C => ?_, fun X C z => ?_⟩
  · simpa only [same, inf_equiv, Fintype.card_congr π] using h.le (v <| π.symm ·) C
  · obtain ⟨Y, v, l⟩ := h.ge (X <| π.symm ·) C z
    exact ⟨(Y <| π ·), fun j => by simpa using v (π j), by rwa [same, inf_equiv]⟩

theorem twist (h : IsFree p b e) {α : J → SitedFieldEmbedding F F} {β : SitedFieldEmbedding K K} (keeps : ∀ j, Keeps p (α j) β) (onto : ∀ {ι : Type} [Finite ι], Function.Surjective fun C : K.Sub ι => β C) :
    IsFree p (b.comp β) fun j => (e j).comp (α j) := by
  have same {ι : Type} [Finite ι] (Y : J → K.Sub ι) (C) : rk (Finset.univ.inf (β <| Y ·) ⊓ β C) = rk (Finset.univ.inf Y ⊓ C) :=
    Eq.trans (congrArg rk (by simp [emb_inf])) (β.toEmb.rk_eq _)
  refine ⟨fun v C => by simpa only [same] using! h.le (fun j => ((keeps j).isValue onto).2 (v j)) (β C), fun X C z => ?_⟩
  obtain ⟨Y, v, l⟩ := h.ge (fun j => α j (X j)) (β C) z
  obtain ⟨Y, rfl⟩ := onto.comp_left Y
  exact ⟨Y, fun j => ((keeps j).isValue onto).1 (v j), same Y C ▸ l⟩

end IsFree
end FormsAsCovers.Powers.Canonical
