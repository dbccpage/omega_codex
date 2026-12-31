import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.DirectImage.Product
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Models.Frames
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.RuzsaCovering

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.Layers

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Set MulOpposite Filter Topology
open FormsAsCovers.Blur.True (Close Tower real)
open Submodule (span subset_span span_le)
open scoped Pointwise ENNReal

variable {K K' F G : Type} [OpField K] [OpField K'] [OpField F] [OpField G] [Consts K F] {A A' B B' : Set F} {δ δ' r r' ε η Λ : ℝ}

theorem close_span (a : A' ⊆ span Kᵐᵒᵖ A) (b : B ⊆ span Kᵐᵒᵖ B') : Close K δ r A B → Close K δ r A' B'
  | ⟨p, y, n, h⟩ => ⟨p, y, n, (Rk.mono (span_le.2 a) (sup_le_sup_right (span_le.2 b) _)).trans h⟩

theorem close_mono (a : A' ⊆ A) (b : B ⊆ B') : Close K δ r A B → Close K δ r A' B' := close_span (a.trans subset_span) (b.trans subset_span)

theorem close_of_dvd {y : F} (h : ∀ a ∈ A, ∃ b ∈ span Kᵐᵒᵖ B, y ∣ a - b) : Close K ‖y‖ 0 A B :=
  ⟨le_rfl, y, le_rfl, (Rk.eq_zero (span_le.2 fun a m => Seeds.mem_share.2 (h a m))).trans_le bot_le⟩

variable (K) in
include K in
theorem exists_common_dvd {ι : Type} (s : Finset ι) (f : ι → F) : ∃ w, (∀ j ∈ s, w ∣ f j) ∧ ‖w‖ ≤ ∑ j ∈ s, ‖f j‖ := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert j s ne ih =>
    obtain ⟨w, d, l⟩ := ih
    obtain ⟨y, a, b, k⟩ := exists_ideal_sup K (f j) w
    exact ⟨y, (Finset.forall_mem_insert ..).2 ⟨a dvd_rfl, fun i m => b (d i m)⟩, by rw [Finset.sum_insert ne]; linarith⟩

theorem close_union (h : Close K δ r A B) (k : Close K δ' r' A' B) : Close K (δ + δ') (r + r') (A ∪ A') B :=
  (close_mono (by grind) le_rfl (close_mono le_rfl subset_union_left h).union).trans k.union

theorem close_image [Consts K' G] (ψ : K →+* K') (φ : F →+* G) (e : ∀ a, φ (emb K F a) = emb K' G (ψ a)) : Close K δ r A B → Close K' δ r (φ '' A) (φ '' B)
  | ⟨p, y, n, h⟩ =>
    have lin (a : K) (x : F) : φ (op a • x) = op (ψ a) • φ x := (map_mul φ x _).trans (congrArg _ (e a))
    ⟨p, φ y, by rwa [norm_hom], (Rk_image_le ψ φ.toAddMonoidHom lin A fun _ m => let ⟨_, b, d⟩ := Seeds.mem_share.1 m
      Seeds.mem_share.2 ⟨_, map_mem_span ψ φ.toAddMonoidHom lin b, by simpa using map_dvd φ d⟩).trans h⟩

theorem close_finite (f : A.Finite) (p : 0 < η) : Close K δ r A B → ∃ B' ⊆ B, B'.Finite ∧ Close K δ (r + η) A B'
  | ⟨z, y, n, h⟩ => by
    let S (Y : {Y // Y ⊆ B ∧ Y.Finite}) := span Kᵐᵒᵖ Y.1 ⊔ ideal K y
    have mono : Monotone S := fun _ _ l => sup_le_sup_right (Submodule.span_mono l) _
    have dir : Directed (· ≤ ·) S := fun a b => ⟨⟨_, union_subset a.2.1 b.2.1, a.2.2.union b.2.2⟩, mono subset_union_left, mono subset_union_right⟩
    have le : span Kᵐᵒᵖ B ⊔ ideal K y ≤ ⨆ Y, S Y := sup_le (span_le.2 fun b m => le_iSup S ⟨{b}, by simpa⟩ (Submodule.mem_sup_left (subset_span (mem_singleton b))))
      (le_sup_right.trans (le_iSup S ⟨∅, by simp⟩))
    have := ((Rk.iSup_right (i := ⟨∅, by simp⟩) dir (Seeds.Rk_ne_top f _)).ge.trans ((Rk.anti_right le).trans h)).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg z).2 (lt_add_of_pos_right r p))
    obtain ⟨Y, l⟩ := iInf_lt_iff.1 this
    exact ⟨Y, Y.2.1, Y.2.2, by positivity, y, n, l.le⟩

theorem exists_best_share (f : A.Finite) (p : 0 < Λ) (q : 0 < η) (rich : 1 - ε ≤ excess K (2 * Λ) A ∅) : ∃ y : F, 1 - 2 * ε - η ≤ ‖y‖ ∧
    ∀ z, od y ∣ z → .ofReal (Λ * (‖od y‖ - ‖z‖ - η)) ≤ Rk (span Kᵐᵒᵖ (od '' A) ⊓ ideal K (od y)) (ideal K z) := by
  let c (y : F) := (Rk (span Kᵐᵒᵖ A) (ideal K y)).toReal
  obtain ⟨y, l⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ y, c y + Λ * ‖y‖) (mul_pos p q))
  replace l (z) := l.le.trans (add_le_add (ciInf_le ⟨0, forall_mem_range.2 fun _ => by positivity⟩ z) le_rfl)
  refine ⟨y, ?_, fun z d => ENNReal.ofReal_le_of_le_toReal ?_⟩
  · have one : c 1 = 0 := by simp only [c, Rk.eq_zero (X := span Kᵐᵒᵖ A) (Y := ideal K 1) fun _ _ => one_dvd _, ENNReal.toReal_zero]
    have := rich.trans (excess_le (y := y) (r := c y / (2 * Λ)) (by positivity) (by simp [mul_div_cancel₀, p.ne', c, Seeds.Rk_ne_top f]))
    rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)] at this
    nlinarith [l 1, Laurent.rank_le_one (1 : F)]
  obtain ⟨γ, e⟩ := exists_move_on TestsBoundedBy.odd (f.insert y).countable
  have sum := Rk.inf_right (span Kᵐᵒᵖ (od '' A)) (ideal K (od y)) (ideal K z)
  have eq : od '' A = (γ • ·) '' A := image_congr fun a m => e a (.inr m)
  rw [inf_eq_right.2 (ideal_mono d)] at sum
  have a : c (γ⁻¹ • z) ≤ _ := (ENNReal.toReal_mono (Seeds.Rk_ne_top (f.image od) _)
    (by simpa only [eq, image_image, inv_smul_smul, image_id', image_empty, Submodule.span_empty, bot_sup_eq] using Seeds.Rk_copy (K := K) γ⁻¹ (od '' A) ∅ z)).trans
      ((congrArg _ sum).trans_le ENNReal.toReal_add_le)
  have b : (Rk (span Kᵐᵒᵖ (od '' A)) (ideal K (od y))).toReal ≤ c y := ENNReal.toReal_mono (Seeds.Rk_ne_top f _)
    (by simpa only [eq, show od y = _ from e y (.inl rfl), image_empty, Submodule.span_empty, bot_sup_eq] using Seeds.Rk_copy (K := K) γ A ∅ y)
  linarith [rank_smul (g := γ⁻¹) z ▸ l (γ⁻¹ • z), congrArg (Λ * ·) (norm_hom od y)]

theorem Rk_self_span {y z : F} (d : y ∣ z) : Rk (img y) (img z) = .ofReal (‖y‖ - ‖z‖) := by
  have := Rk.add_of_le (show img z ≤ img y from fun _ m => mem_img.2 (d.trans (mem_img.1 m))) bot_le
  rw [ENNReal.ofReal_sub _ (norm_nonneg _)]
  exact ENNReal.eq_sub_of_add_eq (by simp) (by simpa using this)

variable [Consts K G] [Consts F G] (tower : ∀ a, emb F G (emb K F a) = emb K G a)

include tower in
theorem close_of_rich_factor {V Z : Set G} (fin : V.Finite) (f : A.Finite) (p : 0 < Λ) (q : 0 < η) (rich : 1 - ε ≤ excess K (2 * Λ) A ∅) :
    Close K δ r (tens V (emb F G '' A)) (tens Z (emb F G '' A)) → Close F (2 * ε + η + δ) (r / Λ + η) (ev '' V) (ev '' Z)
  | ⟨pr, w, small, h⟩ => by
    classical
    lift V to Finset G using fin
    obtain ⟨e, pe, lt⟩ := exists_pos_mul_lt q (V.card * 2 + 1)
    obtain ⟨y₀, big, best⟩ := exists_best_share f p pe rich
    let y := od y₀
    let low (Y : Submodule Fᵐᵒᵖ G) : Submodule Kᵐᵒᵖ G := ⟨Y.toAddSubmonoid, fun a x m => show x * emb K G a.unop ∈ Y from tower _ ▸ Y.smul_mem (op _) m⟩
    let Φ (v : G) : F →ₗ[Fᵐᵒᵖ] G := ⟨⟨(ev v * emb F G ·), by simp [mul_add]⟩, fun a x => (congrArg _ (map_mul ..)).trans (mul_assoc ..).symm⟩
    let φ (v : G) : F →ₗ[Kᵐᵒᵖ] G := ⟨Φ v, fun a x => ((Φ v).map_smul (op (emb K F a.unop)) x).trans (congrArg (Φ v x * ·) (tower _))⟩
    have one (v Y) : .ofReal Λ * Rk ((img y).map (Φ v)) Y ≤ Rk ((span Kᵐᵒᵖ (od '' A) ⊓ ideal K y).map (φ v)) (low Y) + .ofReal (Λ * e + Λ * e) := by
      rw [Rk.map_left, Rk.map_left]
      obtain ⟨_, sub, ⟨s, rfl⟩, near⟩ := Rk.exists_fg_near (X := span Kᵐᵒᵖ (od '' A) ⊓ ideal K y ⊓ (low Y).comap (φ v))
        (ne_top_of_le_ne_top (Seeds.Rk_ne_top (K := K) (f.image od) ⊥) (Rk.mono_left (inf_le_left.trans inf_le_left))) (ENNReal.ofReal_pos.2 (mul_pos p pe)).ne'
      obtain ⟨z, eq⟩ := exists_eq_img (Submodule.fg_span (R := Fᵐᵒᵖ) s.finite_toSet)
      have inside : img z ≤ (img y) ⊓ Y.comap (Φ v) := eq.ge.trans (span_le.2 fun _ m => ⟨mem_img.2 (sub (subset_span m)).1.2, (sub (subset_span m)).2⟩)
      have d : y ∣ z := mem_img.1 (inside (Submodule.mem_span_singleton_self z)).1
      have := (best z d).trans ((Rk.triangle ..).trans (add_le_add (Rk.self_inf ..).le ((Rk.anti_right
        (sup_le (span_le.2 fun _ m => mem_img.1 (eq.le (subset_span m))) bot_le)).trans near.le)))
      grw [Rk.anti_right (inside.trans inf_le_right), Rk_self_span d, ← ENNReal.ofReal_mul p.le, ENNReal.ofReal_add (by positivity) (by positivity), ← add_assoc, ← this,
        ← ENNReal.ofReal_add_le]
      exact le_of_eq (congrArg _ (by dsimp only [y]; ring))
    have all (V : Finset G) (Y) : .ofReal Λ * Rk (V.sup fun v => (img y).map (Φ v)) Y ≤
        Rk (V.sup fun v => (span Kᵐᵒᵖ (od '' A) ⊓ ideal K y).map (φ v)) (low Y) + V.card • .ofReal (Λ * e + Λ * e) := by
      induction V using Finset.induction generalizing Y with
      | empty => simp
      | insert v V ne ih =>
        simp only [Finset.sup_insert, Rk.sup_left, mul_add, Finset.card_insert_of_notMem ne, succ_nsmul']
        grw [one, ih, add_add_add_comm]
        gcongr
        exact sup_le (fun _ ⟨a, m, e⟩ => Submodule.mem_sup_left (T := Y) ⟨a, mem_img.2 m.2, e⟩) fun _ => Submodule.mem_sup_right (T := Y)
    obtain ⟨c, idem⟩ := OpField.regular y₀
    have idem' : y₀ * c * (y₀ * c) = y₀ * c := by rw [← mul_assoc, idem]
    refine (((close_of_dvd (y := emb F G (od (1 - y₀ * c))) (B := (V.sup fun v => (img y).map (Φ v) :)) (forall_mem_image.2 fun v m =>
      ⟨_, subset_span (Finset.le_sup (f := fun v => (img y).map (Φ v)) m ⟨y * od c, mem_img.2 (dvd_mul_right ..), rfl⟩), ev v, ?_⟩)).weaken ?_ le_rfl).trans
        ⟨by positivity, w, small, ?_⟩).weaken le_rfl (zero_add _).le
    · rw [map_oddEmbedding, ← (commute_evenEmbedding_oddEmbedding ..).eq, ← map_oddEmbedding, show Φ v _ = ev v * emb F G (od y₀ * od c) from rfl]; simp [mul_sub]
    · rw [OpHom.rank_map, norm_hom, rank_one_sub idem']
      nlinarith [idem ▸ rank_mul_le_left (y₀ * c) y₀, V.card.cast_nonneg (α := ℝ)]
    rw [Submodule.span_eq]
    refine (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 p).ne' ENNReal.ofReal_ne_top).1 ((all V _).trans ((add_le_add ((Rk.mono ?_ ?_).trans h) le_rfl).trans ?_))
    · exact Finset.sup_le fun v m => (Submodule.map_mono inf_le_left).trans ((Submodule.map_span_le ..).2 (forall_mem_image.2 fun a k =>
        subset_span (mem_tens.2 ⟨v, m, _, ⟨a, k, rfl⟩, congrArg (ev v * ·) (map_oddEmbedding ..).symm⟩)))
    · refine sup_le (span_le.2 (tens_subset.2 fun z m => forall_mem_image.2 fun a _ => ?_)) fun _ => Submodule.mem_sup_right (T := ideal F w)
      exact map_oddEmbedding (emb F G) a ▸ Submodule.mem_sup_left (T := ideal F w) (Submodule.smul_mem _ (op (od a)) (subset_span (mem_image_of_mem ev m)))
    rw [← ENNReal.ofReal_nsmul, ← ENNReal.ofReal_add pr (by positivity), ← ENNReal.ofReal_mul p.le, nsmul_eq_mul, mul_add Λ, mul_div_cancel₀ _ p.ne']
    exact ENNReal.ofReal_le_ofReal (by nlinarith)

end FormsAsCovers.Summit.Diagonal.Layers
