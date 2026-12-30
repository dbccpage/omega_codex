import Gln.GaussianModel.FiniteCovers.Shadows.Basic
import Gln.GaussianModel.Foundations.Motives.Reductions.Main
import Gln.GaussianModel.Foundations.Motives.Reductions.Layer
import Gln.GaussianModel.Foundations.Motives.Reductions.Liouville

noncomputable section
namespace FiniteCoverTheory.Shadows
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Sheaf GaussianFoundations.Places GaussianFoundations.Motives Lin.Sub MeasureTheory Set
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι κ : Type} [Finite ι] [Finite κ] {F G : L.Sheaf ι} {v : L.Place} {a b s t : ℝ}

theorem rk_imAt_inf_twist (r : RegularPlace v) (p : 0 < s) (l : s ≤ a) (F : L.Sheaf ι) :
    a * rk (imAt v a F ⊓ (twistAt v a s).pow ι) = lenTo F v a - lenTo F v s := by
  have h := rk_layerAt v (.lower p l) (imAt v a F)
  rw [r.layerAt_imAt, r.rk_imAt p, twistAt_eq_top (p.trans_le l) le_rfl, zero_add, show (⊤ : (Loc v a).Sub Unit).pow ι = ⊤ by ext; simp, inf_top_eq] at h
  linarith [r.rk_imAt (p.trans_le l) F]

theorem rk_layerAt_imAt (r : RegularPlace v) (h : IsLayer a s b) (p : 0 < s) (F : L.Sheaf ι) :
    b * rk (layerAt v h (imAt v a F)) = lenTo F v (s + b) - lenTo F v s := by
  rw [rk_layerAt, mul_sub, rk_imAt_inf_twist r p (by linarith [h.pos, h.le]), rk_imAt_inf_twist r (add_pos p h.pos) h.le]; ring

theorem excess_comap_sup {K : Lin} [Ranked K] (f : Mat κ ι) (A C : K.Sub κ) (B : K.Sub ι) : exc A (B.comap f ⊔ C) = exc (A.map f) (B ⊔ C.map f) := by
  have e : B.comap f ⊔ C = (B ⊔ C.map f).comap f := by
    refine le_antisymm (sup_le (comap_mono f le_sup_left) (map_le_iff.1 le_sup_right)) fun x h => ?_
    obtain ⟨b, hb, _, ⟨c, hc, rfl⟩, e⟩ := mem_sup.1 (mem_comap.1 h)
    exact mem_sup.2 ⟨x - c, by simpa [← e], c, hc, by simp⟩
  have h := rk_exact f (A ⊓ (B ⊔ C.map f).comap f)
  rw [map_inf_comap, inf_assoc, inf_eq_right.2 (comap_mono f bot_le)] at h
  rw [e, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; linarith [rk_exact f A]

namespace Probe
variable (P : Probe L Z)

@[irreducible] def layer (t : ℝ) (v : L.Place) : Lax (Core.lin L) (Loc v (t * order P.J v)) :=
  if h : 0 < t * order P.J v then (layerAt v ⟨order_nonneg P.J v, h, le_rfl⟩).comp (imAt v _) else imAt v _

theorem layer_move (g) (F : L.Sheaf ι) : P.layer t v (move g F) = perm g (P.layer t v F) := by
  unfold layer; split <;> simp [← layerAt_perm]

theorem on_layer {S} : Lies S F → On S (P.layer t v F) := fun ⟨T, l, c, e⟩ => ⟨T, l, c, fun g h => by rw [← layer_move, e g h]⟩

def above (t : ℝ) (F : L.Sheaf ι) (v : L.Place) : ℝ := tail F v ((1 + t) * order P.J v)

@[fun_prop] theorem measurable_above (t) (F : L.Sheaf ι) : Measurable (P.above t F) :=
  (measurable_tail F).comp (measurable_id.prodMk ((measurable_order _).const_mul _))

theorem above_mem (t) (F : L.Sheaf ι) (v) : P.above t F v ∈ Icc (0 : ℝ) (Nat.card ι) := ⟨tail_nonneg .., tail_le_card ..⟩

theorem integrable_above (t) (F : L.Sheaf ι) : Integrable (P.above t F) P.μ := .of_mem_Icc _ _ (by fun_prop) (.of_forall (P.above_mem t F))

theorem above_anti (l : s ≤ t) (F : L.Sheaf ι) (v) : P.above t F v ≤ P.above s F v := by
  have := order_nonneg P.J v
  exact measureReal_mono (Ioi_subset_Ioi (by gcongr))

variable {P} (h : P.Good v) (p : 0 < t)
include h p
namespace Good

theorem isLayer : IsLayer (order P.J v + t * order P.J v) (order P.J v) (t * order P.J v) := ⟨h.pos.le, mul_pos p h.pos, le_rfl⟩

theorem layer_eq (F : L.Sheaf ι) : P.layer t v F = layerAt v (h.isLayer p) (imAt v _ F) := by simp [layer, mul_pos p h.pos]

theorem rk_layerAt (k : IsLayer a (order P.J v) (t * order P.J v)) (F : L.Sheaf ι) : rk (layerAt v k (imAt v a F)) = Nat.card ι - P.layerCorank 1 t F v := by
  rw [layerCorank_eq, add_mul, one_mul, ← rk_layerAt_imAt h.regular k h.pos, mul_div_cancel_left₀ _ (mul_pos p h.pos).ne']; ring

theorem rk_layer (F : L.Sheaf ι) : rk (P.layer t v F) = Nat.card ι - P.layerCorank 1 t F v := by rw [h.layer_eq p, h.rk_layerAt p]

theorem layer_inf_ideal (F : L.Sheaf ι) : P.layer t v (F ⊓ (ideal P.J).pow ι) = P.layer t v F := by
  rw [h.layer_eq p, h.layer_eq p, h.regular.imAt_inf_ideal (h.isLayer p).pos' h.hasOrder, layerAt_inf_top]

theorem imAt_le (l : F ≤ (ideal P.J).pow ι) : imAt v (order P.J v + t * order P.J v) F ≤ (twistAt v _ (order P.J v)).pow ι := by
  rw [← h.regular.imAt_ideal (h.isLayer p).pos' h.hasOrder, ← Lax.map_pow]; exact Lax.mono _ l

theorem layer_map (l : F ≤ (ideal P.J).pow ι) (f : Mat ι κ) : P.layer t v (F.map f) = (P.layer t v F).map f := by
  rw [h.layer_eq p, h.layer_eq p, imAt_map, layerAt_map _ _ _ (h.imAt_le p l)]

theorem layer_sup (l : F ≤ (ideal P.J).pow ι) (G) : P.layer t v (F ⊔ G) = P.layer t v F ⊔ P.layer t v G := by
  simp only [h.layer_eq p, imAt_sup, layerAt_sup _ _ (h.imAt_le p l)]

theorem layer_sheaf {X : L.Sub ι} (x : Bdl X) : P.layer t v (sheaf X) = redAt v _ X := by simp [h.layer_eq p, x]

theorem above_le_corank (F : L.Sheaf ι) : P.above t F v ≤ P.layerCorank 1 t F v := P.tail_le_corank zero_le_one p h.pos F

theorem corank_le_above_add {c : ℝ} (c0 : 0 < c) (c1 : c < 1) (F : L.Sheaf ι) : P.layerCorank 1 t F v ≤ P.above (c * t) F v + c * Nat.card ι := by
  have q := sub_pos.2 c1
  have e : P.layerCorank 1 t F v = c * P.layerCorank 1 (c * t) F v + (1 - c) * P.layerCorank (1 + c * t) ((1 - c) * t) F v := by
    rw [layerCorank, layerCorank, layerCorank, show 1 + c * t + (1 - c) * t = 1 + t by ring]; field_simp; ring
  have k : _ ≤ P.above (c * t) F v := P.corank_le_tail (s := 1 + c * t) (by positivity) (mul_pos q p) h.pos F
  nlinarith [(P.corank_mem_Icc zero_le_one (mul_pos c0 p) F v).2, (P.above_mem (c * t) F v).1]

theorem dist_comap_le (l : F ≤ (ideal P.J).pow ι) (f : Mat κ ι) (ts : t ≤ s) :
    dist ((P.layer t v F).comap f) (P.layer t v ((F ⊔ (ideal ((1 + s) • P.J)).pow ι).comap f)) ≤
      P.layerCorank 1 t (F ⊔ ((ideal P.J).pow κ).map f) v - P.above s (F ⊔ ((ideal P.J).pow κ).map f) v := by
  have r := h.regular; have o := h.pos; have s0 := p.trans_le ts
  have os := h.hasOrder.smul (c := 1 + s) (by positivity); have ot := h.hasOrder.smul p.le
  have a0 : 0 < (1 + s) * order P.J v := by positivity
  have k : IsLayer ((1 + s) * order P.J v) (order P.J v) (t * order P.J v) := ⟨o.le, by positivity, by nlinarith⟩
  set Q := F ⊔ ((ideal P.J).pow κ).map f with hQ
  set G := (F ⊔ (ideal ((1 + s) • P.J)).pow ι).comap f with hG
  have im {a} (p : 0 < a) (l : a ≤ (1 + s) * order P.J v) : imAt v a (F ⊔ (ideal ((1 + s) • P.J)).pow ι) = imAt v a F := by
    rw [imAt_sup, Lax.map_pow, r.imAt_ideal p os, twistAt_eq_bot p l]; simp
  have le : P.layer t v G ≤ (P.layer t v F).comap f := (Lax.comap_le ..).trans (by rw [h.layer_eq p, h.layer_eq p, im (by positivity) k.le])
  have e : P.layer t v Q = map f ⊤ ⊔ P.layer t v F := by
    rw [h.layer_sup p l, h.layer_map p le_rfl, ← top_inf_eq ((ideal P.J).pow κ), h.layer_inf_ideal p, Lax.map_top, sup_comm]
  rw [dist_comm, dist_of_le le, rk_comap, exc, ← e, h.rk_layer p, h.rk_layer p, h.rk_layer p]
  suffices t * order P.J v * P.layerCorank 1 t G v ≤ t * order P.J v * (P.layerCorank 1 t F v - P.above s Q v) by linarith [le_of_mul_le_mul_left this k.pos]
  set R := F ⊔ ((ideal (t • P.J + P.J)).pow κ).map f with hR
  have rq : R ≤ Q := sup_le_sup_left (map_mono f (by gcongr; exact le_add_of_nonneg_left ot.effective)) _
  have qr : ideal (t • P.J) • Q ≤ R := by
    rw [Apart.smul_sup (by apart) (by apart), smul_map _ (by apart), smul_pow_eq, ← ideal_add ot.effective P.nonneg]
    exact sup_le_sup_right (smul_le_self ..) _
  have e₁ := mul_excess_layerAt_eq v k ⊤ (imAt v _ G)
  have e₂ : exc (⊤ ⊓ (twistAt v _ (order P.J v)).pow κ) (imAt v ((1 + s) * order P.J v) G ⊔ (twistAt v _ (order P.J v + t * order P.J v)).pow κ) =
      exc (imAt v ((1 + s) * order P.J v) Q) (imAt v _ R) := by
    rw [r.imAt_comap a0 os le_rfl f le_sup_right, im a0 le_rfl, excess_comap_sup, top_inf_eq, add_comm (order P.J v)]
    simp only [hQ, hR, imAt_sup, imAt_map, Lax.map_pow, r.imAt_ideal a0 h.hasOrder, r.imAt_ideal a0 (ot.add h.hasOrder), exc]
    congr 2; ac_rfl
  rw [e₂, Lax.map_top, excess_of_ge₂ le_top, excess_of_ge₂ (Lax.mono _ rq), h.rk_layerAt p, rk_top, sub_sub_cancel, mul_sub, r.rk_imAt a0, r.rk_imAt a0] at e₁
  have zero {H : L.Sheaf ι} (l : H ≤ (ideal P.J).pow ι) : lenTo H v (order P.J v) = 0 :=
    le_antisymm ((lenTo_mono l v le_rfl).trans (by rw [← smul_top, h.hasOrder.lenTo_smul]; simp)) (lenTo_nonneg ..)
  have h₁ : lenTo (ideal (t • P.J) • Q) v ((1 + s) * order P.J v) - lenTo (ideal (t • P.J) • Q) v (order P.J v + t * order P.J v) ≤
      lenTo R v ((1 + s) * order P.J v) - lenTo R v (order P.J v + t * order P.J v) := by
    rw [lenTo_sub _ v (by positivity) k.le, lenTo_sub _ v (by positivity) k.le]
    exact integral_mono (integrableOn_sub_tail ..) (integrableOn_sub_tail ..) fun a => sub_le_sub_left (tail_anti qr v a) _
  rw [ot.lenTo_smul, ot.lenTo_smul, add_sub_cancel_right, zero (H := Q) (sup_le l (map_le_iff.2 (pow_le_comap ..)))] at h₁
  have h₂ := lenTo_sub_le Q v (a := (1 + s) * order P.J v - t * order P.J v) (b := (1 + s) * order P.J v) (by linarith [k.le]) (by linarith [k.pos])
  have h₃ := rk_layerAt_imAt r k o F
  rw [h.rk_layerAt p, zero l] at h₃
  unfold above; linarith [lenTo_mono (le_sup_left : F ≤ R) v (le_refl (order P.J v + t * order P.J v))]

end Good
end Probe
end FiniteCoverTheory.Shadows
