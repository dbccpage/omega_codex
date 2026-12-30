import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Regular.Ruzsa
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.LosTheorem

noncomputable section

namespace FormsAsCovers.Summit.Far.Regular

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Set Diagonal.Seeds
open GaussianFoundations.TestsBoundedBy (even odd)
open Submodule (span subset_span span_le span_mono)
open scoped Pointwise ENNReal

variable {K Ω F : Type} [OpField K] [OpField Ω] [OpField F] [Consts K F] [Consts K Ω] [Consts Ω F] [Serves K Ω] (tower : ∀ a, emb Ω F (emb K Ω a) = emb K F a)
  {N : Set Ω} {A : Set F} {θ ρ δ C : ℝ}
include tower

theorem vector_le (f : N.Finite) (θ1 : θ ≤ 1) (ρ0 : 0 < ρ) (no : ¬HasFewFunctions K (2 * θ) (2 * θ * ρ) N) (a : F) {Y₀ Y : Submodule Ωᵐᵒᵖ F} {Y' : Submodule Kᵐᵒᵖ F}
    (h : ∀ x ∈ Y₀, od x ∈ Y) (k : ∀ x ∈ Y', x ∈ Y) {u r : ℝ} (dim : Rk (Ωᵐᵒᵖ ∙ a) Y₀ < .ofReal u) (len : Rk (span Kᵐᵒᵖ (tens (emb Ω F '' N) {a})) Y' < .ofReal r) :
    ρ * (Rk (Ωᵐᵒᵖ ∙ od a) Y).toReal ≤ ρ * (1 - θ) * u + r := by
  have r0 := ENNReal.ofReal_pos.1 (pos_of_gt len)
  obtain ⟨c, nc, m⟩ := exists_of_Rk_lt dim
  obtain ⟨q, ann⟩ := exists_ann (1 - c)
  let φ : Ω →ₗ[Kᵐᵒᵖ] F := ⟨⟨(od a * emb Ω F ·), by simp [mul_add]⟩, by simp [tower, mul_assoc]⟩
  let Z : Submodule Kᵐᵒᵖ F := ⟨Y.toAddSubmonoid, fun c _ m => by simpa [tower] using Y.smul_mem (.op (emb K Ω c.unop)) m⟩
  rw [show tens (emb Ω F '' N) {a} = φ '' (ev '' N) by simp [φ, tens_eq, image_image, (commute_evenEmbedding_oddEmbedding _ a).eq], Submodule.span_image, Rk.map_left] at len
  obtain ⟨S, sub, fS, len⟩ := exists_finite_right Rk (S := (Z.comap φ : Set Ω)) (Y := (Kᵐᵒᵖ ∙ ·)) (Diagonal.Seeds.Rk_ne_top (f.image ev) _)
    ((Rk.anti_right fun x m => (le_iSup₂ (f := fun x (_ : x ∈ Z.comap φ) => Kᵐᵒᵖ ∙ x) x (k _ m)) (subset_span rfl)).trans_lt len)
  obtain ⟨z, mem, d⟩ := exists_sample K (fS.insert (od (1 - c)))
  replace mem : od a * emb Ω F z ∈ Y := (span_le (p := Z.comap φ)).2 (insert_subset (show od a * _ ∈ Y by simpa [mul_sub] using h _ m) sub) mem
  obtain ⟨p, kills⟩ := exists_ann z
  obtain ⟨s, t, e⟩ := kills.one
  have left : (Rk (Ωᵐᵒᵖ ∙ od a) Y).toReal ≤ ‖p‖ := (ENNReal.toReal_le_of_le_ofReal (norm_nonneg _) (Rk_span_le_norm (a := s * p) (by
    rw [eq_sub_of_add_eq e]; simpa [mul_sub, mul_assoc] using Y.smul_mem (.op t) mem))).trans (rank_mul_le_right ..)
  have few : HasFewFunctions K ‖od q * z‖ r (tens {q} N) := by
    refine .of ⟨r0.le, _, le_rfl, ?_⟩ (.comm (finite_singleton q) f)
    rw [show tens N {q} = (od q * ·) '' (ev '' N) by simp [tens_eq, image_image, (commute_evenEmbedding_oddEmbedding _ q).eq], (ann.map od).Rk_eq]
    exact (Rk.anti_right (le_sup_of_le_left (iSup₂_le fun x m => by simpa using d x (.inr m)))).trans len.le
  have gap := (ann.map od).norm_mul (d _ (.inl rfl))
  rw [norm_hom] at gap
  have le : ‖q‖ ≤ u := by have := norm_add_le (1 - c) c; rw [sub_add_cancel, norm_one] at this; linarith [ann.norm]
  have := sub_nonneg.2 θ1
  grw [left, ← le, show ‖p‖ = ‖q‖ - ‖od q * z‖ by linarith [ann.norm, kills.norm]]
  by_contra! lt
  have pos : 0 < ρ * θ * ‖q‖ := by nlinarith [norm_nonneg (od q * z)]
  have q0 : 0 < ‖q‖ := norm_pos_iff.2 fun e => by simp [e] at pos
  have θ0 := pos_of_mul_pos_right (pos_of_mul_pos_left pos q0.le) ρ0.le
  obtain ⟨n, one, two⟩ : ∃ n : ℕ, 1 ≤ n * ‖q‖ ∧ n * ‖q‖ ≤ 2 := ⟨⌈‖q‖⁻¹⌉₊, by grw [← Nat.le_ceil, inv_mul_cancel₀ q0.ne'], by
    grw [Nat.ceil_lt_add_one (by positivity), add_mul, inv_mul_cancel₀ q0.ne']; linarith [rank_le_one q]⟩
  have : ρ * (n * ‖od q * z‖) + n * r ≤ 2 * θ * ρ := by
    linarith [mul_le_mul_of_nonneg_left lt.le n.cast_nonneg, mul_le_mul_of_nonneg_left two (mul_pos ρ0 θ0).le]
  exact no ((few_of_corner_translates (B := ∅) (η := 0) (b := 0) f (by simpa using close_empty.2 few) (by simp [HasFewFunctions]) one).weaken
    (le_of_mul_le_mul_left (by linarith [mul_nonneg n.cast_nonneg r0.le]) ρ0) (by linarith [show 0 ≤ ρ * (n * ‖od q * z‖) by positivity]))

theorem lattice_le (f : N.Finite) (θ1 : θ ≤ 1) (ρ0 : 0 < ρ) (no : ¬HasFewFunctions K (2 * θ) (2 * θ * ρ) N) (fA : A.Finite) {Y₀ Y : Submodule Ωᵐᵒᵖ F} {Y' : Submodule Kᵐᵒᵖ F}
    (h : ∀ x ∈ Y₀, od x ∈ Y) (k : ∀ x ∈ Y', x ∈ Y) : ρ * (Rk (span Ωᵐᵒᵖ (od '' A)) Y).toReal ≤
      ρ * (1 - θ) * (Rk (span Ωᵐᵒᵖ A) Y₀).toReal + (Rk (span Kᵐᵒᵖ (tens (emb Ω F '' N) A)) Y').toReal := by
  induction A, fA using Finite.induction_on generalizing Y₀ Y Y' with
  | empty => simp
  | @insert a A _ fA ih =>
  have add (L : Type) [OpField L] [Consts L F] {S T : Set F} (s : S.Finite) (t : T.Finite) (Y) :
      (Rk (span Lᵐᵒᵖ (S ∪ T)) Y).toReal = (Rk (span Lᵐᵒᵖ S) Y).toReal + (Rk (span Lᵐᵒᵖ T) (span Lᵐᵒᵖ S ⊔ Y)).toReal := by
    rw [Submodule.span_union, Rk.sup_left, ENNReal.toReal_add (Diagonal.Seeds.Rk_ne_top s _) (Diagonal.Seeds.Rk_ne_top t _)]
  have fa := finite_tens (f.image (emb Ω F)) (finite_singleton a)
  rw [image_insert_eq, insert_eq, insert_eq, tens_eq, image2_union_right, ← tens_eq, ← tens_eq, add Ω (finite_singleton _) (fA.image _), add Ω (finite_singleton _) fA,
    add K fa (finite_tens (f.image _) fA)]
  have rest := ih (Y₀ := (Ωᵐᵒᵖ ∙ a) ⊔ Y₀) (Y := (Ωᵐᵒᵖ ∙ od a) ⊔ Y) (Y' := span Kᵐᵒᵖ (tens (emb Ω F '' N) {a}) ⊔ Y')
    ((Submodule.forall_mem_sup ..).2 fun x m y n => map_add od x y ▸ Submodule.add_mem_sup (by simpa using od_mem_span_image m) (h y n))
    ((Submodule.forall_mem_sup ..).2 fun x m y n => Submodule.add_mem_sup (span_le.2 (tens_subset.2 <| forall_mem_image.2 fun x _ b e => by
      rw [e, (commute_evenEmbedding_oddEmbedding ..).eq, ← map_ev]; exact Submodule.smul_mem _ (MulOpposite.op (ev x)) (subset_span rfl))
      (span_tower (range_subset_iff.2 fun c => ⟨_, tower c⟩) m)) (k y n))
  have one : ρ * (Rk (Ωᵐᵒᵖ ∙ od a) Y).toReal ≤ ρ * (1 - θ) * (Rk (Ωᵐᵒᵖ ∙ a) Y₀).toReal + (Rk (span Kᵐᵒᵖ (tens (emb Ω F '' N) {a})) Y').toReal :=
    le_of_forall_pos_le_add fun ε p => by
      obtain ⟨η, z, l⟩ := exists_pos_mul_lt p (ρ * (1 - θ) + 1)
      have lt {x : ℝ≥0∞} (n : x ≠ ∞) : x < .ofReal (x.toReal + η) := (ENNReal.lt_ofReal_iff_toReal_lt n).2 (by linarith)
      linarith [vector_le tower f θ1 ρ0 no a h k (lt (Diagonal.Seeds.Rk_ne_top (finite_singleton a) _)) (lt (Diagonal.Seeds.Rk_ne_top fa _))]
  linarith

theorem few_of_short_tensor (δ0 : 0 < δ) (C0 : 0 < C) (θ0 : 0 < θ) : ∃ η > 0, ∀ ⦃N : Set Ω⦄ ⦃A : Set F⦄ ⦃κ τ : ℝ⦄, N.Finite → A.Finite → 0 < κ → 0 < τ →
    HasFewFunctions Ω η (C * κ) A → ¬HasFewFunctions Ω δ κ A → HasFewFunctions K η (τ * κ) (tens (emb Ω F '' N) A) → HasFewFunctions K θ (4 * τ) N := by
  obtain ⟨ε, ε0, small⟩ := exists_between (lt_min (half_pos θ0) one_pos)
  obtain ⟨η, η0, tiny⟩ := exists_between (show 0 < min (δ / 4) (ε / (4 * (2 * C / δ))) by positivity)
  rw [lt_min_iff] at small tiny
  refine ⟨η, η0, fun N A κ τ f fA κ0 τ0 up low ⟨v0, y, ny, h⟩ => by_contra fun no => ?_⟩
  have Λ0 : 0 < 2 * C / δ * κ := by positivity
  obtain ⟨z, r, r0, best, cost⟩ := exists_of_excess_lt (lt_add_of_pos_right (excess Ω (2 * C / δ * κ) A ∅) η0)
  replace up := up.excess_le Λ0
  rw [show C * κ / (2 * C / δ * κ) = δ / 2 by field_simp] at up
  obtain ⟨w, i, j, nw⟩ := exists_ideal_sup Ω y (od z)
  have key := lattice_le tower (ρ := 2 * τ / ε) f small.2.le (by positivity) (mt (·.weaken (by linarith) (by field_simp; norm_num)) no) fA (Y₀ := ideal Ω z) (Y := ideal Ω w)
    (Y' := ideal K y) (fun _ d => j (map_dvd od d)) fun _ d => i d
  obtain ⟨⟨u, u0, e⟩, v, v0', k⟩ := And.intro (exists_real fA (ideal Ω z)) (exists_real (fA.image od) (ideal Ω w))
  have other := HasFewFunctions.excess_le Λ0 ⟨v0', w, nw, k.le⟩
  rw [← image_empty od, excess_image_oddEmbedding fA finite_empty, norm_hom] at other
  rw [Submodule.span_empty, bot_sup_eq, e, ENNReal.ofReal_le_ofReal_iff (by positivity)] at best
  have large : κ < u := not_le.1 fun l => low ⟨κ0.le, z, by linarith, e.trans_le (by gcongr)⟩
  have near := (le_div_iff₀ Λ0).1 (show r - 2 * η ≤ v / _ by linarith)
  have price := mul_lt_mul_of_pos_right ((lt_div_iff₀ (by positivity)).1 tiny.2) κ0
  rw [e, k, ENNReal.toReal_ofReal u0, ENNReal.toReal_ofReal v0'] at key
  have := mul_lt_mul_of_pos_left (show ε * κ / 2 < v - (1 - ε) * u by nlinarith) (show 0 < 2 * τ / ε by positivity)
  rw [show 2 * τ / ε * (ε * κ / 2) = τ * κ by field_simp] at this
  linarith [ENNReal.toReal_le_of_le_ofReal v0 h]

end FormsAsCovers.Summit.Far.Regular
