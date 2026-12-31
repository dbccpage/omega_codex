import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.ThickPointRepresentation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.ThickPointRank

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.True

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Set
open Submodule (span subset_span span_le)
open FormsAsCovers.Blur.True (Close)
open FormsAsCovers.Blur.Dense (Thin)
open FormsAsCovers.Blur.ModuleRanks.Models (dvd_of_span)

variable {k F Q : Type} [OpField k] [OpField F] [OpField Q] [Consts k F] [Consts F Q] {x : F →ₒ Q} {η δ ε μ : ℝ} {A : Set F} {n : ℕ}

theorem IsPair.le {K R : Type} [OpField K] [OpField R] [Consts k K] {a : F →+* R} {c : K →+* R} (h : IsPair k a c) {z : F} (p : 0 < μ)
    (l : ∀ b : k, η - (1 - ‖b‖) / μ ≤ ‖z * emb k F b‖) (t) : η - (1 - ‖t‖) / μ ≤ ‖a z * c t‖ :=
  have e (s : ℝ) : η - (1 - s) / μ = μ⁻¹ * (s - (1 - μ * η)) := by field_simp; ring
  e _ ▸ h.rich (inv_pos.2 p) (fun b => e _ ▸ l b) t

def IsSharp (r : poly x → ℝ) (η δ : ℝ) (A : Set F) : Prop := ∀ g : poly x, g.1 ∈ span Fᵐᵒᵖ (x '' A) → 1 - η ≤ ‖g.1‖ → 1 - δ ≤ r g

theorem IsSharp.corner [Serves F Q] {r : poly x → ℝ} {J : Site ↪ Site} (h : IsSharp r η δ (move J '' (ev '' A))) (zero : r 0 ≤ 0) (add : ∀ a b, r (a + b) ≤ r a + r b)
    (mul : ∀ a g b, r (a * g * b) ≤ r g) (same : ∀ c, x (emb k F c) = emb F Q (emb k F c)) (f : A.Finite) (pos : 0 < n) {z a}
    (m : z ∈ span kᵐᵒᵖ (tens A {emb k F (corner k n)})) (l : 1 - η ≤ n * ‖x (move J z) * emb F Q a‖) : 1 - δ ≤ n * r (px x (move J z) * py x a) := by
  have := f.to_subtype
  let p := ((moveHom J).comp od).comp (emb k F).toRingHom
  have ap (s : F) : p (Variety.corner k n) ⫫ move J (ev s) := let ⟨_, a, b⟩ := evenEmbedding_apart_oddEmbedding s (emb k F (Variety.corner k n))
    (lies_move J b).apart (lies_move J a) ((disjoint_image_iff J.injective).2 disjoint_compl_left)
  have y (c) : x (move J (emb k F c)) = emb F Q (move J (emb k F c)) := by rw [← hom_move, same]
  have yp (c) : x (p c) = emb F Q (p c) := by simpa [p] using y (od c)
  obtain ⟨u, c, off, e⟩ := exists_spread (n := n) (IsIdempotentElem.map corner_spec.1 p) (by rw [norm_hom, rank_corner pos])
    (pi_apart.2 fun s : A => (ap s).symm).symm (g := x (move J z) * emb F Q a) (.mul_right (yp _ ▸ map_dvd x (map_dvd (moveHom J) (dvd_of_span m))) _)
  refine (h (∑ i, py x (u i) * (px x (move J z) * py x a) * py x (c i)) ?_ (by simpa [e] using l)).trans ((Finset.le_sum_of_subadditive r zero add ..).trans
    ((Finset.sum_le_card_nsmul _ _ _ fun i _ => mul ..).trans (by simp)))
  rw [AddSubmonoidClass.coe_finsetSum]
  refine sum_mem fun i _ => Submodule.smul_mem _ (MulOpposite.op (c i)) (mem_of_eq_of_mem (mul_assoc ..).symm (Submodule.smul_mem _ (MulOpposite.op a) ?_))
  refine (span_le (p := (span Fᵐᵒᵖ _).comap (lmul F (emb F Q (u i))))).2 (image_subset_iff.2 (tens_subset.2 ?_))
    (map_mem_span ((moveHom J).comp (emb k F).toRingHom) (x.toRingHom.comp (moveHom J)).toAddMonoidHom (fun c s => (map_mul (x.toRingHom.comp (moveHom J)) ..).trans (congrArg _ (y c))) m)
  rintro s j _ rfl
  refine mem_of_eq_of_mem (s := (span Fᵐᵒᵖ (x '' (move J '' (ev '' A))) : Set Q)) ?_ (Submodule.smul_mem _ (MulOpposite.op (u i * p (Variety.corner k n))) 
    (subset_span (mem_image_of_mem x (mem_image_of_mem (move J) (mem_image_of_mem ev j)))))
  rw [smul_eq, MulOpposite.unop_op, map_mul (emb F Q), ← yp, (x.apart ((emb F Q).apart ((off.apply i).symm.apply (⟨s, j⟩ : A)).symm).symm).commute.left_comm]
  exact congrArg (emb F Q (u i) * ·) (map_mul (x.toRingHom.comp (moveHom J)) ..)

variable {D : Depths x}

theorem Depths.IsSlight.near {N B : Set Q} (h : D.IsSlight ε N) (l : Rk (span Fᵐᵒᵖ B) (span Fᵐᵒᵖ N) ≤ .ofReal μ) (q : 0 ≤ ε) (z : 0 ≤ μ) {J : Site ↪ Site} {p : F}
    (idem : p * p = p) (off : Lies (range J)ᶜ p) : D.Near ‖p‖ ε (‖p‖ * μ) ((move J · * emb F Q p) '' B) ∅ := by
  have ap (a : F) : move J a ⫫ p := (lies_move J (Nominal.lies a)).apart off (disjoint_compl_right.mono_left (image_subset_range ..))
  let f : Q →+ Q := (AddMonoidHom.mulRight (emb F Q p)).comp (moveHom J).toAddMonoidHom
  have e (a : F) (g) : f (MulOpposite.op a • g) = move J g * emb F Q (move J a * p) := by rw [map_mul, ← mul_assoc, hom_move]; exact congrArg (· * emb F Q p) (map_mul (moveHom J) g (emb F Q a))
  have smul (a : F) (g) : f (MulOpposite.op a • g) = MulOpposite.op (moveHom J a) • f g := by rw [e, (ap a).commute.eq, map_mul, ← mul_assoc]; rfl
  refine ⟨q, by positivity, span _ (f '' N), fun g m => ?_, ?_⟩
  · have mem := span_le_poly x (image_subset_iff.2 fun _ i => mul_mem (move_mem x J (h.1 i)) (y_mem x p)) m
    refine ⟨mem, (D.mono mem (sub_le_self 1 q)).trans ((h.2 J p idem off g ?_).trans (by simp))⟩
    obtain ⟨_, c, a, rfl⟩ := Submodule.mem_span_set'.1 m
    exact sum_mem fun i _ => mul_mem_multiples (a i).2 (y_mem x _)
  grw [ENNReal.ofReal_mul (norm_nonneg p), ← l]
  refine Rk_span_le_mul (moveHom J) (fun _ : Unit => f) (fun _ => map_add f) (fun _ => smul) B (fun _ m => ⟨(), m⟩)
    (fun _ m _ => Submodule.mem_sup_right (map_mem_span _ f smul m)) fun g _ a => ?_
  obtain ⟨w, reg⟩ := OpField.regular (move J a * p)
  rw [range_const, e, ← ENNReal.ofReal_mul (norm_nonneg p), mul_comm ‖p‖, ← norm_hom (moveHom J) a, moveHom_apply, ← (ap a).rank_mul, ← rank_quasi_mul reg]
  exact Rk_span_le_norm (by rw [smul_eq, MulOpposite.unop_op, mul_assoc, ← map_mul, ← mul_assoc _ w, reg]; simp)

theorem Depths.nonempty_point [Serves k F] [Serves F Q] (pair : IsPair k x.toRingHom (emb F Q).toRingHom) {𝓩 : Set (Valued x)}
    (slight : ∀ {γ N}, (∀ t ∈ 𝓩, Thin 1 γ (t.z '' N)) → D.IsSlight γ (Subtype.val '' N))
    (cofinal : ∃ T : ℕ → Finset F, ∀ S : Finset F, ∀ ε > 0, ∀ᶠ m in atTop, Under k ε (S : Set F) (T m)) {C} (C0 : 0 < C) (q : 0 < η)
    (fin : ∀ S : Finset F, ∀ ε > 0, ∃ A : Set F, ∃ μ, A.Finite ∧ 1 ≤ C * μ ∧ IsSharp (x := x) (D.ν 2⁻¹ ·) (3 * η) 2⁻¹ (od '' (ev '' A)) ∧ 1 - η ≤ excess k μ A ∅ ∧
      Close k η (C * μ) A ∅ ∧ Reduces 𝓩 (.id F) 1 ε (C * μ) (tens S A)) : Nonempty (D.Point iteratedPairUltrafilter) := by
  obtain ⟨T, cofinal⟩ := cofinal
  choose A μ f large sharp many few red using fun m : ℕ => fin (T m) _ (Nat.one_div_pos_of_nat (n := m))
  have pos (m) : 0 < ⌈C * μ m⌉₊ := Nat.ceil_pos.2 (one_pos.trans_le (large m))
  have μ0 (m) : 0 < μ m := pos_of_mul_pos_right (one_pos.trans_le (large m)) C0.le
  choose z mem _ rich using fun m => exists_vector (f m) (pos m) ((few m).weaken le_rfl (Nat.le_ceil _))
  have same (c) : x (emb k F c) = emb F Q (emb k F c) := pair.const c
  obtain ⟨c, c0, c1, c2⟩ := ((eventually_lt_nhds (inv_pos.2 two_pos)).and (eventually_lt_nhds (show 0 < η / (2 * C) by positivity))).exists_gt
  refine (nonempty_generator (p := fun m => od (emb k F (corner k ⌈C * μ m⌉₊))) (z := (x <| z ·)) (fun _ => (IsIdempotentElem.map corner_spec.1 _).map od) (fun _ => x_mem x _)
    (fun m => by simpa [same] using map_dvd x (dvd_of_span (mem m))) (fun S ε e => ?_) c0 fun m ⟨_, _, Z, low, l⟩ => ?_).elim (·.nonempty_point)
  · refine Eventually.mono (Nat.hyperfilter_le_atTop ((cofinal S _ (half_pos e)).and (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const (half_pos e)))) fun m l => ?_
    obtain ⟨o, N, thin, l⟩ := ((red m).under same (l.1.tens (under_of_span subset_span))).mono le_rfl (δ' := ε) (by linarith) (Nat.le_ceil _) le_rfl
    obtain ⟨g, assoc⟩ := exists_assoc
    have eq (v : Q) : move (TestsBoundedBy.even.trans g.toEmbedding) v = g • ev v := (smul_move (fun _ => rfl) v).symm
    have := (slight thin).near l e.le o (J := TestsBoundedBy.even.trans g.toEmbedding) (p := g • od (emb k F (corner k ⌈C * μ m⌉₊)))
      (by rw [← smul_mul', ← map_mul, ← map_mul, corner_spec.1]) (((lies_move TestsBoundedBy.odd (Nominal.lies _)).image g).mono (by
        rintro _ ⟨_, ⟨s, -, rfl⟩, rfl⟩ ⟨t, e⟩; exact disjoint_halves.ne_of_mem ⟨t, rfl⟩ ⟨s, rfl⟩ (g.injective e)))
    simp only [assoc, eq] at this
    rw [norm_hom od] at this
    refine (this.mono le_rfl (by rw [norm_hom, OpHom.rank_map, mul_comm, rank_corner (pos m)])).subset ((tens_subset_span subset_span (singleton_subset_iff.2
      (map_mem_span (emb k F).toRingHom x.toRingHom.toAddMonoidHom (by simp [same]) (mem m)))).trans (Submodule.span_mono (tens_subset.2 ?_)))
    rintro _ ⟨s, i, rfl⟩ _ ⟨_, j, rfl⟩
    obtain ⟨a, o, _, rfl, rfl⟩ := mem_tens.1 j
    exact ⟨_, ⟨_, mul_mem_tens i o, rfl⟩, by simp [assoc, same, mul_assoc]⟩
  rw [Submodule.span_empty, bot_sup_eq] at l
  obtain ⟨a, small, i⟩ := exists_of_Rk_lt (l.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (c0.trans c2)).2 c2))
  obtain ⟨g, e⟩ := exists_move_eq TestsBoundedBy.odd (z m)
  have n0 : (0 : ℝ) < ⌈C * μ m⌉₊ := mod_cast pos m
  have := (sharp m).corner (D.zero _) (fun a b => D.add _ a.2 b.2) (fun a g b => (D.right _ (a * g).2 b.2).trans (D.left _ a.2 g.2)) same (f m) (pos m) (mem m) (a := 1 - a) <| by
    have big : _ ≤ ‖x (g • z m) * emb F Q (1 - a)‖ := Fills.copy pair.const (pair.le (μ0 m) (rich m _ (μ0 m))) g (1 - a)
    have := μ0 m
    grw [e, ← big, mul_sub, mul_div_cancel₀ _ n0.ne', ← many, show 1 - ‖1 - a‖ ≤ η / (2 * C) by linarith [norm_sub_norm_le 1 a, norm_one (α := F)],
      Nat.ceil_le_two_mul (by linarith [large m])]
    exact le_of_eq (by field_simp; ring)
  obtain ⟨i, low⟩ := low _ i
  rw [show (px x (move TestsBoundedBy.odd (z m)) * py x (1 - a)).1 = od (x (z m)) - MulOpposite.op a • od (x (z m)) by simp [mul_sub, hom_move]; rfl] at this
  grw [D.mono i (show 2⁻¹ ≤ 1 - c by linarith), low, abs_norm, norm_hom, OpHom.rank_map, mul_left_comm, rank_corner (pos m)] at this
  linarith

theorem IsSharp.isThick [Serves F Q] {R : Type} [OpField R] {φ : poly x →+* R} (h : IsSharp (‖φ ·‖) (3 * η) δ (ev '' A)) (pair : IsPair k x.toRingHom (emb F Q).toRingHom)
    (f : A.Finite) (q : 0 < η) (nonneg : 0 ≤ δ) (μ0 : 0 < μ) {C} (large : 1 ≤ C * μ) (many : 1 - η ≤ excess k μ A ∅) (few : Close k η (C * μ) A ∅) :
    IsThick k (φ.comp (px x)) (φ.comp (py x)) δ (2 * C / η) (η * μ) A := by
  have pos : 0 < ⌈C * μ⌉₊ := Nat.ceil_pos.2 (one_pos.trans_le large)
  obtain ⟨z, m, -, rich⟩ := exists_vector f pos (few.weaken le_rfl (Nat.le_ceil _))
  refine ⟨_, _, corner_spec.1, rank_corner pos, (Nat.ceil_le_two_mul (by linarith)).trans_eq (by field_simp), z, m, fun a => ?_⟩
  have n0 : (0 : ℝ) < ⌈C * μ⌉₊ := mod_cast pos
  rw [corner_spec.2, inv_mul_eq_div]
  obtain l | l := le_total (1 / (⌈C * μ⌉₊ : ℝ)) ((1 - ‖a‖) / (η * μ))
  · grw [← l, ← nonneg]; simp
  have e (s : F) : move (.refl _) s = s := move_eq_self _ (Nominal.lies s) fun _ _ => rfl
  refine (sub_le_self _ (div_nonneg (sub_nonneg.2 (rank_le_one a)) (by positivity))).trans ((div_le_iff₀' n0).2 ?_)
  simpa [e] using IsSharp.corner (r := (‖φ ·‖)) (η := 3 * η) (J := .refl _) (by simpa only [e, image_id'] using h) (by simp) (by simp [norm_add_le])
    (by simp [rank_mul_le_mid]) pair.const f pos m (a := a) (by
      have : _ ≤ ‖x z * emb F Q a‖ := pair.le μ0 (rich μ μ0) a
      rw [mul_comm η, ← div_div, div_le_iff₀ q] at l
      grw [e, ← this, l, ← many]; exact le_of_eq (by field_simp; ring))

end FormsAsCovers.Summit.Diagonal.True
