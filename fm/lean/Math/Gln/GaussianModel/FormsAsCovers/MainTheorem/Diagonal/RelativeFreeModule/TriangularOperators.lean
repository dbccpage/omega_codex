import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.ContinuousExtension

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.Seeds

open GaussianFoundations.Laurent QuaternionForms Set
open scoped ENNReal

variable {Φ M : Type} [OpField Φ] [AddCommGroup M] [Module Φᵐᵒᵖ M]

theorem Rk_map_hom_le' [IsLat Φ M] (y : Φ →+* Module.End Φᵐᵒᵖ M) {Y W : Submodule Φᵐᵒᵖ M} (h : ∀ φ, Y.map (y φ) ≤ Y) (k : ∀ φ, W.map (y φ) ≤ W) (φ : Φ) :
    Rk (Y.map (y φ)) W ≤ .ofReal ‖φ‖ * Rk Y W := by
  let z : Φ →+* Module.End Φᵐᵒᵖ (M ⧸ W) :=
    .mk' ⟨⟨fun φ => W.mapQ W (y φ) (Submodule.map_le_iff_le_comap.1 (k φ)), by ext; simp⟩, fun _ _ => by ext; simp⟩ fun _ _ => by ext; simp
  have e (φ) : (Y.map W.mkQ).map (z φ) = (Y.map (y φ)).map W.mkQ := by simp only [← Submodule.map_comp]; rfl
  simpa only [e, Rk.map_bot W.mkQ, W.ker_mkQ] using Rk_map_hom_le z (Y := Y.map W.mkQ) (fun φ => (e φ).trans_le (Submodule.map_mono (h φ))) φ
    (by rw [Rk.map_bot]; exact Rk.ne_top _ _)

structure Flag (y : Φ →+* Module.End Φᵐᵒᵖ M) where
  n : ℕ
  G : ℕ → Submodule Φᵐᵒᵖ M
  fg (i) : (G i).FG
  keep (i φ) : (G i).map (y φ) ≤ G i

namespace Flag

variable {y : Φ →+* Module.End Φᵐᵒᵖ M} (F : Flag y) {f g : Module.End Φᵐᵒᵖ M} {φ ψ : ℕ → Φ} {R : Submodule Φᵐᵒᵖ M} {r s : ℝ≥0∞}

def after (i : ℕ) : Submodule Φᵐᵒᵖ M := ⨆ j ∈ Finset.Ioo i F.n, F.G j

theorem le_after {i j} (a : i < j) (b : j < F.n) : F.G j ⊔ F.after j ≤ F.after i :=
  sup_le (le_iSup₂_of_le j (by simp [a, b]) le_rfl) (biSup_mono fun _ m => Finset.Ioo_subset_Ioo_left a.le m)

def Agrees (R : Submodule Φᵐᵒᵖ M) (f : Module.End Φᵐᵒᵖ M) (φ : ℕ → Φ) : Prop := ∀ i < F.n, ∀ v ∈ F.G i, f v - y (φ i) v ∈ F.after i ⊔ R

def Near (r : ℝ≥0∞) (f : Module.End Φᵐᵒᵖ M) (φ : ℕ → Φ) : Prop := ∃ R, Rk R ⊥ ≤ r ∧ F.Agrees R f φ

variable {F}

theorem Agrees.keep (h : F.Agrees R f φ) (i) : (F.after i).map f ≤ F.after i ⊔ R := Submodule.map_le_iff_le_comap.2 (iSup₂_le fun j m v k => by
  obtain ⟨a, b⟩ := Finset.mem_Ioo.1 m
  simpa using add_mem (sup_le_sup_right (le_sup_right.trans (F.le_after a b)) R (h j b v k))
    (Submodule.mem_sup_left (le_sup_left.trans (F.le_after a b) (F.keep j (φ j) ⟨v, k, rfl⟩))))

theorem Agrees.onto (h : F.Agrees R f φ) (e : φ * ψ = 1) {i} (l : i < F.n) : F.G i ≤ (F.G i ⊔ F.after i).map f ⊔ R := fun v m => by
  have k := F.keep i (ψ i) ⟨v, m, rfl⟩
  have le : F.after i ≤ (F.G i ⊔ F.after i).map f ⊔ R := iSup₂_le fun j m => let ⟨a, b⟩ := Finset.mem_Ioo.1 m
    (h.onto e b).trans (sup_le_sup_right (Submodule.map_mono (le_sup_of_le_right (F.le_after a b))) R)
  simpa only [sub_sub_cancel, ← Module.End.mul_apply, ← map_mul, ← Pi.mul_apply, e, Pi.one_apply, map_one, Module.End.one_apply] using
    sub_mem (Submodule.mem_sup_left (Submodule.mem_map_of_mem (f := f) (Submodule.mem_sup_left k))) (sup_le le le_sup_right (h i l _ k))
termination_by F.n - i

namespace Near

theorem mono (h : F.Near r f φ) (l : r ≤ s) : F.Near s f φ := h.imp fun _ h => ⟨h.1.trans l, h.2⟩

theorem const (c : Φ) : F.Near r (y c) fun _ => c := ⟨⊥, by simp, by simp [Agrees]⟩

theorem add : F.Near r f φ → F.Near s g ψ → F.Near (r + s) (f + g) (φ + ψ) := fun ⟨R, a, h⟩ ⟨S, b, k⟩ => ⟨R ⊔ S, by grw [Rk.sup_le_add, a, b], fun i l v m => by
  simpa [add_sub_add_comm] using add_mem (sup_le_sup_left (le_sup_left (b := S)) _ (h i l v m)) (sup_le_sup_left (le_sup_right (a := R)) _ (k i l v m))⟩

theorem mul : F.Near r f φ → F.Near s g ψ → F.Near (r + s) (f * g) (φ * ψ) := fun ⟨R, a, h⟩ ⟨S, b, k⟩ =>
  ⟨R ⊔ S.map f, (Rk.sup_le_add ..).trans (add_le_add a ((gauge_smul_le Rk f S).trans b)), fun i l v m => by
    have le : (F.after i ⊔ S).map f ≤ F.after i ⊔ (R ⊔ S.map f) := by grw [Submodule.map_sup, h.keep i, sup_assoc]
    simpa using add_mem (le ⟨_, k i l v m, rfl⟩) (sup_le_sup_left (le_sup_left (a := R)) _ (h i l _ (F.keep i (ψ i) ⟨v, m, rfl⟩)))⟩

theorem inv (e : φ * ψ = 1) (o : g * f = 1) : F.Near r f φ → F.Near r g ψ := fun ⟨R, a, h⟩ => ⟨R.map g, (gauge_smul_le Rk g R).trans a, fun i l v m => by
  have le : F.after i ⊔ R ≤ (F.after i).map f ⊔ R := sup_le (iSup₂_le fun j m => let ⟨a, b⟩ := Finset.mem_Ioo.1 m
    (h.onto e b).trans (sup_le_sup_right (Submodule.map_mono (F.le_after a b)) R)) le_sup_right
  simpa only [Submodule.map_sup, ← Submodule.map_comp, ← Module.End.mul_eq_comp, neg_sub, map_sub, ← Module.End.mul_apply, ← mul_assoc, o, ← map_mul, ← Pi.mul_apply, e,
    Pi.one_apply, map_one, mul_one, one_mul, show (F.after i).map (1 : Module.End Φᵐᵒᵖ M) = _ from Submodule.map_id _] using
    Submodule.mem_map_of_mem (f := g) (neg_mem (le (h i l _ (F.keep i (ψ i) ⟨v, m, rfl⟩))))⟩

theorem onto (u : ∀ i, IsUnit (φ i)) {i} (l : i < F.n) : F.Near r f φ → Rk (F.G i) f.range ≤ r := fun ⟨R, a, h⟩ => by
  obtain ⟨ψ, e⟩ := (Pi.isUnit_iff.2 u).exists_right_inv
  grw [h.onto e l, LinearMap.map_le_range, Rk.self_sup, Rk.anti_right bot_le, a]

variable [IsLat Φ M]

theorem of_sum (g : R.FG) : F.Near (Rk R ⊥ + ∑ i ∈ .range F.n, Rk ((F.G i).map (f - y (φ i))) (F.after i ⊔ R)) f φ := by
  have this (i) (X : Submodule Φᵐᵒᵖ M) : ∃ S, Rk S ⊥ = Rk X (F.after i ⊔ R) ∧ X ≤ F.after i ⊔ R ⊔ S := by
    obtain ⟨Y, c, -⟩ := Saturated.exists_isCompl (sup_bot_eq (F.after i ⊔ R) ▸ QuaternionForms.saturated_bot.sup_of_field ((Submodule.fg_biSup _ _ fun j _ => F.fg j).sup g))
    exact ⟨X.map (Y.projection _ c), by rw [Rk.map_bot, Submodule.ker_projection], fun v m =>
      Submodule.mem_sup.2 ⟨_, Submodule.sub_projection_mem c v, _, ⟨v, m, rfl⟩, sub_add_cancel ..⟩⟩
  choose S e le using fun i => this i ((F.G i).map (f - y (φ i)))
  exact ⟨R ⊔ (Finset.range F.n).sup S, by grw [Rk.sup_le_add, Rk.finsetSup_le]; simp only [e, le_rfl], fun i l v m =>
    sup_assoc (F.after i) .. ▸ sup_le_sup_left (Finset.le_sup (f := S) (Finset.mem_range.2 l)) _ (le i ⟨v, m, rfl⟩)⟩

theorem small {ε : ℝ} (h : ∀ i, ‖φ i‖ ≤ ε) : F.Near (Rk f.range ⊥ + .ofReal ε * Rk (⊤ : Submodule Φᵐᵒᵖ M) ⊥) f φ := by
  refine (of_sum (Submodule.fg_range f)).mono (add_le_add le_rfl ?_)
  let T (i) := ⨆ j ∈ Finset.Ico i F.n, F.G j
  have anti : Antitone T := fun _ _ l => biSup_mono fun _ m => Finset.Ico_subset_Ico_left l m
  grw [← Rk.mono (le_top (a := T 0)) (bot_le (a := T F.n)), ← Rk.sum_chain anti, Finset.mul_sum]
  refine Finset.sum_le_sum fun i m => ?_
  have keep (φ) : (F.after i).map (y φ) ≤ F.after i := by simp only [after, Submodule.map_iSup]; exact iSup₂_mono fun j _ => F.keep j φ
  grw [sub_eq_add_neg, Submodule.map_add_le, Submodule.map_neg, sup_comm, Rk.sup_sup, Rk.eq_zero LinearMap.map_le_range, add_zero, Rk_map_hom_le' y (F.keep i) keep, h i]
  have le : F.G i ≤ T i := le_iSup₂_of_le i (Finset.left_mem_Ico.2 (Finset.mem_range.1 m)) le_rfl
  grw [le]; simp only [T, after, Finset.Ico_add_one_left_eq_Ioo, le_rfl]

end Near

end FormsAsCovers.Summit.Diagonal.Seeds.Flag
