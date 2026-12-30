import Gln.GaussianModel.MaassForms.RichFields.ExactIsomorphism
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations

namespace Grand.Mirror
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Function
noncomputable section

variable {k k' : Lin} {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {f : k.Map ι κ} {B : k.Sub Unit} {S : Set Site}

def through (X : k.Sub ι) (h : k.Map ι κ) (g : k.Map μ κ) : k.Sub (μ ⊕ ι) := X.comap .snd ⊓ h.graph.relSymm.relComp g.graph

variable {X : k.Sub ι} {h : k.Map ι κ} {g : k.Map μ κ}

@[simp] theorem rel_through {x y} : (through X h g).Rel y x ↔ x ∈ X ∧ h x = g y :=
  mem_inf.trans (and_congr (by simp) (show (h.graph.relSymm.relComp g.graph).Rel y x ↔ _ by simp))

theorem relImage_through (Y) : (through X h g).relImage Y = X ⊓ h.preimage (g.image Y) := by
  ext x; simp; grind

theorem map_through (φ : Hom k k') : φ (through X h g) = through (φ X) (φ.onMap h) (φ.onMap g) := by simp [through]

theorem excess_right₂ [Ranked k] (X Y : k.Sub ι) : exc (X.right κ) (Y.right κ) = Nat.card κ * exc X Y := by
  rw [excess_eq_rank_sub_rank_inf₂, show X.right κ ⊓ Y.right κ = (X ⊓ Y).right κ by ext; simp [forall_and], excess_eq_rank_sub_rank_inf₂, rk_right, rk_right, mul_sub]

theorem excess_pow_eq_card_mul [Ranked k] (X Y : k.Sub Unit) : exc (X.pow κ) (Y.pow κ) = Nat.card κ * exc X Y := by
  rw [excess_eq_rank_sub_rank_inf₂, show X.pow κ ⊓ Y.pow κ = (X ⊓ Y).pow κ by ext; simp [forall_and], excess_eq_rank_sub_rank_inf₂, rk_pow, rk_pow, mul_sub]

variable [Tensor k]

theorem apply_mem_pow (i : Indep f.graph B) {x} (m : x ∈ B.pow ι) : f x ∈ B.pow κ := by
  obtain ⟨v, ⟨a, b⟩, rfl⟩ := mem_map.1 ((map_inf_pow i .fst).ge (mem_inf.2 ⟨by simp, m⟩))
  rw [Mat.pull_app, Lin.Map.mem_graph.1 a]
  exact mem_pow.2 fun _ => mem_pow.1 b _

theorem image_pow (i : Indep f.graph B) : f.image (B.pow ι) = f.range ⊓ B.pow κ := by
  refine (le_inf (f.image_mono le_top) (Lin.Map.image_le_iff.2 fun _ m => Lin.Map.mem_preimage.2 (apply_mem_pow i m))).antisymm fun y m => ?_
  obtain ⟨x, -, rfl⟩ := Lin.Map.mem_image.1 m.1
  obtain ⟨v, ⟨a, b⟩, e⟩ := mem_map.1 ((map_inf_pow i .snd).ge (mem_inf.2 ⟨mem_map_snd.2 ⟨x, Lin.Map.rel_graph.2 rfl⟩, m.2⟩))
  exact Lin.Map.mem_image.2 ⟨_, mem_pow.2 fun _ => mem_pow.1 b _, (Lin.Map.mem_graph.1 a).trans (by simpa using e)⟩

theorem mem_pow_of_apply (i : Indep f.graph B) (j : Injective f) {x} (m : f x ∈ B.pow κ) : x ∈ B.pow ι := by
  simpa [j.eq_iff] using (image_pow i).ge (mem_inf.2 ⟨by simp, m⟩)

theorem le_rk_through (l : h.range ≤ g.range) (i : Indep g.graph B) : rk X - rk g.range * (1 - rk B) ≤ rk ((through X h g).relImage (B.pow μ)) := by
  have a := (excess_mono₃ (le_top.trans (Lin.Map.image_le_iff.1 l) : X ≤ _) le_rfl).trans (h.excess_preimage_le₄ g.range (g.image (B.pow μ)))
  rw [excess_eq_rank_sub_rank_inf₂, ← relImage_through, image_pow i, excess_of_ge₂ inf_le_left, rk_inf_pow (Class.HasMap.image (P := Apart B) i (Class.top _))] at a
  linarith

variable [Complete k] [IsRich k]

theorem exists_rk_off (c : S.Countable) {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ Nat.card ι) : ∃ X : k.Sub ι, On Sᶜ X ∧ rk X = t := by
  obtain ⟨X, -, -, -, e⟩ := rich_top.exists_between (N' := (⊥ : k.Sub ι)) (N := ⊤) (t := t) trivial trivial bot_le (by simpa) (by simpa)
  obtain ⟨g, -, o⟩ := exists_perm_off (X := (⊤ : k.Sub ι)) c (Class.top _) X
  exact ⟨_, o, by simpa⟩

theorem exists_onto (ι : Type) [Finite ι] (c : S.Countable) {Y : k.Sub κ} (o : On Sᶜ Y) (l : rk Y ≤ Nat.card ι) :
    ∃ f : k.Map ι κ, On Sᶜ f.graph ∧ f.range = Y := by
  obtain ⟨X, -, e⟩ := exists_rk_off (k := k) (ι := ι) c (sub_nonneg.2 l) (by simp)
  obtain ⟨f, -, -, r⟩ := rich_top.exists_map (E := X) (F := Y) trivial trivial (by simp [e])
  obtain ⟨g, e, o⟩ := exists_perm_off c o f.graph
  exact ⟨(perm g).onMap f, by simpa using o, by rw [← e, ← r]; simp⟩

theorem exists_auto_through {g : k.Map ι κ} (i : Injective g) (j : ∀ x ∈ X, h x = 0 → x = 0) :
    ∃ u : k.Map ι ι, Bijective u ∧ ∀ x ∈ X, ∀ y, h x = g y → u x = y := by
  have r : GraphIso (through X h g).relSymm ⊥ _ ⊥ _ :=
    ⟨rfl, le_bot_iff.1 fun x m => mem_bot.2 (And.elim (j x) (by simpa using mem_comap_inl.1 m)), rfl,
      le_bot_iff.1 fun x m => mem_bot.2 (i (by simpa [eq_comm] using mem_comap_inr.1 m))⟩
  obtain ⟨f, -, l, e⟩ := rich_top.exists_extension (R := (through X h g).relSymm) trivial r.slack
  obtain ⟨Y, -, c⟩ := rich_top.exists_isCompl (X := f.range) (by simp)
  obtain ⟨f', -, a, b⟩ := rich_top.exists_map (E := (through X h g).relSymm.map .fst) (F := Y) trivial trivial
    (by rw [← rk_add_of_isCompl c, e, add_left_inj]; simpa using r.rk_sub)
  have u : Injective (f + f') := (injective_iff_map_eq_zero _).2 fun x z => by
    have n : f x = 0 := mem_bot.1 (c.inf_eq_bot.le (mem_inf.2 ⟨by simp, eq_neg_of_add_eq_zero_left z ▸ neg_mem (by simp [← b])⟩))
    obtain ⟨y, m⟩ := r.mem_source.1 (a.le (show x ∈ f'.ker by simpa [n] using z))
    exact mem_bot.1 (r.mem_kernel.2 (by rwa [← n, Lin.Map.rel_graph.1 (l m)]))
  refine ⟨f + f', ⟨u, ((f + f').injective_iff_surjective rfl).1 u⟩, fun x m y z => ?_⟩
  have m : (through X h g).relSymm.Rel x y := by simp [m, z]
  simpa [Lin.Map.rel_graph.1 (l m)] using a.ge (r.mem_source.2 ⟨y, m⟩)

end
end Grand.Mirror
