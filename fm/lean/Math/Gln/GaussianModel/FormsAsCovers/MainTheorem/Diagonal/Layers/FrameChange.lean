import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Layers.RelativeRanks
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Layers.Basic
import Gln.GaussianModel.FormsAsCovers.HallTheorem.RankRings

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.Layers

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Set MulOpposite Filter Topology
open FormsAsCovers.Blur.True (Close)
open Seeds (Under HasFewFunctions)
open Submodule (span subset_span span_le)
open scoped Pointwise ENNReal

variable {K F G ι : Type} [OpField K] [OpField F] [OpField G] [Consts K F] [Consts F G] (x : F →ₒ G)

def words : Subring G := .closure (range x ∪ range (emb F G))

def nulls (N : Set G) : Set G := ev '' N * words x

def Spans (N X Z : Set G) (δ r : ℝ) (M : Set F) : Prop := Close F δ r (tens X (x '' M)) (tens Z (x '' M) ∪ nulls x N)

def FrameBoundedByCost (P : Set G) (c : ℝ) (M M' : Set F) : Prop := M'.Finite ∧ ∀ ⦃N X Z δ r⦄, N ∪ X ∪ Z ⊆ P → Spans x N X Z δ r M → Spans x N X Z δ (c * r) M'

variable {x} {P N X Z : Set G} {A B M M' M'' : Set F} {c c' δ ε η r : ℝ}

theorem x_words (a) : x a ∈ words x := Subring.subset_closure (.inl ⟨a, rfl⟩)
theorem emb_words (a) : emb F G a ∈ words x := Subring.subset_closure (.inr ⟨a, rfl⟩)

theorem map_words (φ : G →+* G) (h : ∀ a, φ (x a) ∈ words x ∧ φ (emb F G a) ∈ words x) : words x ≤ (words x).comap φ :=
  Subring.closure_le.2 (by rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩) <;> simp [h])

theorem copy_words (γ : 𝔖) {g} (m : g ∈ words x) : γ • g ∈ words x := map_words (MulSemiringAction.toRingHom 𝔖 G γ) (by simp [← map_smul, x_words, emb_words]) m

theorem FrameBoundedByCost.trans (h : FrameBoundedByCost x P c M M') (k : FrameBoundedByCost x P c' M' M'') : FrameBoundedByCost x P (c' * c) M M'' := ⟨k.1, fun _ _ _ _ _ p s => mul_assoc c' c _ ▸ k.2 p (h.2 p s)⟩

theorem spans_of_image {f : G → G} {g : F → F} (e : ∀ z ∈ X ∪ Z, ∀ m, f (ev z * od (x m)) = ev z * od (x (g m))) (null : MapsTo f (nulls x N) (nulls x N))
    (h : Close F δ r (f '' tens X (x '' M)) (f '' (tens Z (x '' M) ∪ nulls x N))) : Spans x N X Z δ r (g '' M) := by
  have (Y) (l : Y ⊆ X ∪ Z) : f '' tens Y (x '' M) = tens Y (x '' (g '' M)) := by
    simp only [tens_eq, image_image2, image2_image_right]; exact image2_congr fun z m a _ => e z (l m) a
  rw [image_union, this X (by simp), this Z (by simp)] at h
  exact close_mono le_rfl (union_subset_union_right _ null.image_subset) h

theorem cost_frame_change_translate (f : M.Finite) (l : F) (γ : 𝔖) : FrameBoundedByCost x P 1 M ((l * γ • ·) '' M) := ⟨f.image _, fun N X Z δ r _ h => by
  obtain ⟨g, e⟩ := Seeds.exists_halves (F := G) 1 γ
  refine spans_of_image (f := (od (x l) * g • ·)) (fun z _ m => by simp [smul_mul', e, (commute_evenEmbedding_oddEmbedding z (x l)).left_comm]) ?_ ?_
  · rintro _ ⟨_, ⟨z, m, rfl⟩, w, k, rfl⟩
    exact ⟨_, ⟨z, m, rfl⟩, _, mul_mem (x_words (od l)) (copy_words g k), by simp [smul_mul', e, (commute_evenEmbedding_oddEmbedding z (x l)).left_comm]⟩
  obtain ⟨p, y, n, k⟩ := Close.copy g h
  refine ⟨by simpa, od (x l) * y, (rank_mul_le_right ..).trans n, ?_⟩
  simpa only [Submodule.map_sup, ← Seeds.span_lmul, Seeds.map_ideal, image_image, one_mul] using (Rk.map_le (lmul F (od (x l))) ..).trans k⟩

theorem cost_exists_frame_change_approx_span (f : M.Finite) : Under K ε A M → ∃ M', FrameBoundedByCost x P 1 M M' ∧ ∃ y, ‖y‖ ≤ ε ∧ ∀ a ∈ A, ∃ b ∈ span Kᵐᵒᵖ M', y ∣ a - b
  | ⟨l, y, γ, n, h⟩ => ⟨_, cost_frame_change_translate f l γ, y, n, fun a m => let ⟨_, k, d⟩ := h a m
    ⟨_, map_mem_span (MulSemiringAction.toRingHom 𝔖 K γ) ((AddMonoidHom.mulLeft l).comp (DistribSMul.toAddMonoidHom F γ)) (by simp [smul_mul', mul_assoc]) k, d⟩⟩

variable (same : ∀ a, x (emb K F a) = emb F G (emb K F a))

include same

theorem cost_frame_change_tens (f : M.Finite) (b : B.Finite) (few : HasFewFunctions K 0 c B) : FrameBoundedByCost x P c M (tens M B) := ⟨finite_tens f b, fun N X Z δ r _ ⟨p, y, n, h⟩ => by
  obtain ⟨q, w, z, few⟩ := few.map (emb K F).toRingHom x.toRingHom same
  obtain rfl := norm_le_zero_iff.1 z
  obtain ⟨γ, e⟩ := exists_assoc
  have assoc (X) : (γ • ·) '' tens (tens X (x '' M)) (x '' B) = tens X (x '' tens M B) := by
    simp [tens_eq, image_image2, image2_image_right]; exact image2_assoc (by simp [smul_mul', e, mul_assoc])
  refine close_mono (assoc X).ge (B := (γ • ·) '' tens (tens Z (x '' M) ∪ nulls x N) (x '' B)) ?_ (Close.copy γ ⟨by positivity, ev y, by simpa,
    (Rk_tens_le (fun g m v k => ?_) (fun _ _ m => by simp [zero_dvd_iff.1 m]) few).trans ((mul_le_mul_right h _).trans (ENNReal.ofReal_mul q).ge)⟩)
  · rw [tens_eq _ (x '' B), image2_union_left, image_union, ← tens_eq, assoc]
    refine union_subset_union_right _ ?_
    rintro _ ⟨_, ⟨_, ⟨_, ⟨z, m, rfl⟩, w, k, rfl⟩, _, ⟨a, -, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨z, m, rfl⟩, γ • (ev w * od (x a)), copy_words _ (mul_mem (copy_words _ k) (copy_words _ (x_words a))), by simp [smul_mul', e, mul_assoc]⟩
  obtain ⟨b, i, d⟩ := Seeds.mem_share.1 m
  exact Seeds.mem_share.2 ⟨ev b * od v, ev_mul_mem (fun _ m => subset_span (mul_mem_tens m k)) i, by simpa [sub_mul] using (map_dvd ev d).mul_right (od v)⟩⟩

theorem cost_frame_change_ruzsa_covering [Algebra ℚ K] [Serves K F] {Λ} (f : M.Finite) (b : B.Finite) (sub : A ⊆ M) (p : 0 < Λ) (q : 0 < ε) (pr : 0 < r)
    (rich : 3 / 4 ≤ excess K Λ A ∅) : HasFewFunctions K ε r (tens A B) → ∃ l M', FrameBoundedByCost x P (5 * r / Λ) (M ∪ (l * ·) '' M) M' ∧ Under K (4 * ε) B M'
  | ⟨z, y, n, h⟩ => by
    obtain ⟨t, fin, -, few, σ, -, big, w, small, cover⟩ := Seeds.exists_denominator (s := 5 * r / Λ) (δ := 1 / 4) (f.subset sub) b finite_empty z
      ((Rk.anti_right le_sup_right).trans h) p (by positivity) (by rw [← mul_assoc, div_mul_cancel₀ _ p.ne']; linarith) q
    obtain ⟨u, v, unit⟩ := Seeds.exists_double K (σ := σ) (by linarith)
    obtain ⟨τ, inv⟩ := unit.exists_left_inv
    obtain ⟨y', i, j, le⟩ := exists_ideal_sup K y w
    obtain ⟨y'', i', j', le'⟩ := exists_ideal_sup K y' (ev (emb K F u) * y')
    refine ⟨emb K F u, _, cost_frame_change_tens same (f.union (f.image _)) fin few, (Under.under_move_image TestsBoundedBy.odd b).left
      ⟨ev τ, ev τ * y'', 1, by linarith [rank_mul_le_right (ev τ) y'', rank_mul_le_right (ev (emb K F u)) y'], forall_mem_image.2 fun s m => ?_⟩⟩
    obtain ⟨c, k, d⟩ := (Seeds.mem_share (Y := span Kᵐᵒᵖ (tens M t))).1 (sup_le (sup_le_sup (by rw [union_empty]; gcongr) i) (le_sup_of_le_right j) (cover s m))
    refine ⟨c + op (ev v) • (ev (emb K F u) * c), add_mem (Submodule.span_mono (by gcongr; simp) k)
      (Submodule.smul_mem _ _ (Submodule.span_mono (image_subset_iff.2 (tens_subset.2 fun a x s y => ?_)) (Seeds.mul_mem_span _ k))), ?_⟩
    · exact mem_tens.2 ⟨_, .inr ⟨a, x, rfl⟩, s, y, by simp [mul_assoc]⟩
    convert mul_dvd_mul_left (ev τ) (dvd_add (i' d) (j' ((mul_dvd_mul_left _ d).mul_right (ev (emb K F v))))) using 1
    replace inv := congrArg (ev · * od s) inv
    simp only [map_mul, map_add, map_one] at inv
    change od s - ev τ * (1 : 𝔖) • (c + _ * emb K F (ev v)) = _
    rw [one_smul, map_ev]
    linear_combination (norm := noncomm_ring) ev τ * ev (emb K F u) * ev σ * (commute_evenEmbedding_oddEmbedding (emb K F v) s).eq - inv

omit same in
theorem Spans.double (f : M.Finite) (l : F) (h : Spans x N X Z δ r M) : Spans x N X Z (δ + δ) (r + r) (M ∪ (l * ·) '' M) := by
  have k := (cost_frame_change_translate (P := univ) f l 1).2 (subset_univ _) h
  simp only [one_smul, one_mul] at k
  exact close_mono (by simp [tens_eq, image_union, image2_union_right]) le_rfl
    (close_union (close_mono le_rfl (by gcongr; simp) h) (close_mono le_rfl (by gcongr; simp) k))

omit same in
theorem rank_units [Fintype ι] [DecidableEq ι] {E : ι → ι → F} (h : Hall.IsUnits E) (i) : ‖E i i‖ = (Fintype.card ι : ℝ)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by simpa using h.norm_corner (fun _ _ => .one_right _) i)

open Hall (IsUnits)

omit same in
def column [Fintype ι] (φ : ι → F →ₒ F) (e : ι → F) : F →+ F := .mk' (fun g => ∑ j, ev (φ j g) * od (e j)) (by simp [add_mul, Finset.sum_add_distrib])

omit same in
theorem column_mul [Fintype ι] {φ : ι → F →ₒ F} {e a} (h : ∀ j, φ j a = a) (g) : column φ e (g * a) = column φ e g * ev a ∧ column φ e (a * g) = ev a * column φ e g := by
  simp [column, h, Finset.sum_mul, Finset.mul_sum, mul_assoc, (commute_evenEmbedding_oddEmbedding a _).eq]

omit same in
theorem exists_dvd_column [Fintype ι] [DecidableEq ι] (φ : ι → F →ₒ F) {E : ι → ι → F} (h : IsUnits E) (o y) : ∃ w, ‖w‖ ≤ ‖y‖ ∧ ∀ g, y ∣ g → w ∣ column φ (E · o) g := by
  have := Nonempty.intro o
  refine ⟨column φ (fun j => E j j) y, (norm_sum_le ..).trans (by simp [(evenEmbedding_apart_oddEmbedding ..).rank_mul, rank_units h, mul_left_comm _ ‖y‖]), ?_⟩
  rintro _ ⟨g, rfl⟩
  exact ⟨column φ (E · o) g, by simp only [column, AddMonoidHom.mk'_apply, Finset.sum_mul_sum, halves_mul, h.mul]; simp [apply_ite od]⟩

theorem cost_frame_change_column [Fintype ι] [DecidableEq ι] (f : M.Finite) {φ : ι → G →ₒ G} {ψ : ι → F →ₒ F} (left : ∀ j a, φ j (x a) = x (ψ j a)) (right : ∀ j a, φ j (emb F G a) = emb F G a)
    (fix : ∀ g ∈ P, ∀ j, φ j g = g) {E : ι → ι → K} (h : IsUnits E) (o) : FrameBoundedByCost x P (Fintype.card ι : ℝ)⁻¹ M (column ψ (emb K F <| E · o) '' M) := by
  refine ⟨f.image _, fun N X Z δ r sub ⟨p, y, n, l⟩ => ?_⟩
  obtain ⟨γ, e⟩ := exists_assoc
  let Φ := column φ fun j => emb F G (emb K F (E j o))
  have lin (a : F) (g) : Φ (op a • g) = op (ev a) • Φ g := (column_mul (right · a) g).1.trans (congrArg _ (map_ev ..).symm)
  refine spans_of_image (f := (γ • Φ ·)) (fun z m a => ?_) ?_ (by
    rw [← image_image (γ • ·) Φ, ← image_image (γ • ·) Φ]
    obtain ⟨w, small, dvd⟩ := exists_dvd_column φ (h.map ((emb F G).comp (emb K F)).toRingHom) o y
    refine .copy γ ⟨by positivity, w, small.trans n, le_trans (Rk_span_le_mul ev (fun _ : Unit => Φ) (fun _ => map_add Φ) (fun _ => lin) _ (fun _ m => ⟨(), m⟩)
      (fun _ m _ => let ⟨_, b, d⟩ := Seeds.mem_share.1 m; Seeds.mem_share.2 ⟨_, map_mem_span ev Φ lin b, map_sub Φ .. ▸ dvd _ d⟩) fun g _ a => ?_)
        ((mul_le_mul_right l _).trans (ENNReal.ofReal_mul (by positivity)).ge)⟩
    obtain ⟨c, idem, -, le⟩ := exists_gcd_left a 0
    rw [range_const, ← ENNReal.ofReal_mul (by positivity)]
    refine (Rk_span_le_norm (a := ev c * od (emb K F (E o o))) (mem_of_eq_of_mem (sub_eq_zero.2 ?_) (zero_mem _))).trans (ENNReal.ofReal_le_ofReal ?_)
    · rw [op_mul, mul_smul, ← lin, ← mul_smul, ← op_mul, idem]
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (Finset.sum_mul ..).symm
      change _ = _ * emb F G (od (emb K F (E o o)))
      rw [mul_assoc, map_oddEmbedding, ← map_mul od, ← map_mul, ← map_mul, h.mul, ite_eq_left rfl]
    · grw [(evenEmbedding_apart_oddEmbedding ..).rank_mul, norm_hom, le]; simp [rank_units h, mul_comm])
  · simp only [Φ, (column_mul (fix z (sub (by grind))|> fun k j => (map_ev (φ j) z).trans (congrArg ev (k j))) _).2]
    simp [column, smul_mul', Finset.smul_sum, left, same, e]
  rintro _ ⟨_, ⟨z, m, rfl⟩, w, k, rfl⟩
  refine ⟨_, ⟨z, m, rfl⟩, γ • Φ w, copy_words _ (sum_mem fun j _ => mul_mem (copy_words _ (map_words (φ j).toRingHom (by simp [left, right, x_words, emb_words]) k))
    (copy_words _ (emb_words _))), ?_⟩
  simp only [Φ, (column_mul (fun j => (map_ev (φ j) z).trans (congrArg ev (fix z (sub (by grind)) j))) _).2, smul_mul', e]

omit same in
theorem under_column [Fintype ι] [DecidableEq ι] {ψ : ι → F →ₒ F} {E : ι → ι → K} (h : IsUnits E) (o) {s u : ι → F} {c : ι → ι → F} {y} (const : ∀ j a, ψ j (emb K F a) = emb K F a)
    (inv : ∀ k l, ∑ j, c k j * ψ j (s l) = if k = l then 1 else 0) (unit : ∀ k, IsUnit (u k)) (fin : A.Finite) (fix : ∀ a ∈ A, ∀ k j, ψ j (u k * a) = u k * a)
    (sub : ∀ a ∈ A, ∀ k, ∃ b ∈ span Kᵐᵒᵖ M, y ∣ s k * (u k * a) - b) : Under K ‖y‖ A (column ψ (emb K F <| E · o) '' M) := by
  have H : IsUnits fun i j => emb K F (E i j) := h.map (emb K F).toRingHom
  obtain ⟨w, small, dvd⟩ := exists_dvd_column ψ H o y
  choose v one using fun k => (unit k).exists_left_inv
  let L := ∑ k, ∑ j, ev (v k * c k j) * od (emb K F (E k j))
  refine (Under.under_move_image TestsBoundedBy.even fin).left ⟨L, L * w, 1, (rank_mul_le_right ..).trans small, forall_mem_image.2 fun a m => ?_⟩
  choose b mem near using sub a m
  have key (l) : L * column ψ (emb K F <| E · o) (s l * (u l * a)) = ev a * od (emb K F (E l o)) := by
    calc _ = ∑ k, ev (v k * (∑ j, c k j * ψ j (s l)) * (u l * a)) * od (emb K F (E k o)) := by
          simp only [L, column, AddMonoidHom.mk'_apply, Finset.sum_mul, map_mul _ (s l), fix a m]
          simp only [Finset.mul_sum, halves_mul, H.mul]
          simp [apply_ite od, Finset.sum_mul, mul_assoc]
      _ = _ := by simp [-map_mul, inv, apply_ite ev, ← mul_assoc, one]
  refine ⟨∑ l, op (od (E o l)) • column ψ (emb K F <| E · o) (b l), sum_mem fun l _ => Submodule.smul_mem _ _ ?_, ?_⟩
  · exact map_mem_span ev _ (fun a g => (column_mul (const · a) g).1.trans (congrArg _ (map_ev ..).symm)) (mem l)
  convert Finset.dvd_sum (s := .univ) fun l _ => (mul_dvd_mul_left L (dvd _ (near l))).mul_right (od (emb K F (E o l))) using 1
  simp only [map_sub, mul_sub, key, sub_mul, mul_assoc, ← map_mul od, H.mul, ite_true, Finset.sum_sub_distrib, ← Finset.mul_sum, ← map_sum, H.sum]
  simp; rfl

omit same

variable {I : Type} [Countable I] {U : Ultrafilter I}

theorem eventually_close {A : Set (I → G)} (f : A.Finite) {B : I → Set G} (p : 0 < η)
    (h : Rk (span (UltraPower F U)ᵐᵒᵖ (UltraPower.mk U '' A)) (span _ (UltraPower.mk U '' univ.pi B)) < .ofReal r) : ∀ᶠ i in U, Close F η r ((· i) '' A) (B i) := by
  induction A, f using Finite.induction_on generalizing B η r with
  | empty => exact .of_forall fun _ => ⟨(ENNReal.ofReal_pos.1 h.pos).le, 0, by simpa using p.le, by simp⟩
  | @insert a A _ _ ih =>
    rw [image_insert_eq, Submodule.span_insert, Rk.sup_left] at h
    have top := ENNReal.add_ne_top.1 h.ne_top
    rw [ENNReal.lt_ofReal_iff_toReal_lt h.ne_top, ENNReal.toReal_add top.1 top.2] at h
    obtain ⟨s, l, k⟩ := exists_between (lt_sub_iff_add_lt.2 h)
    obtain ⟨c, small, m⟩ := (UltraPower.mk_surjective U).exists.1 (exists_of_Rk_lt ((ENNReal.lt_ofReal_iff_toReal_lt top.1).2 l))
    obtain ⟨_, d, v, e⟩ := Submodule.mem_span_set'.1 m
    choose b mb eb using fun j => (v j).2
    choose d' ed using fun j => UltraPower.mk_surjective U (d j).unop
    have zero : UltraPower.mk U (a - a * (emb F G <| c ·)) = .mk U (∑ j, b j * (emb F G <| d' j ·)) := by
      simp only [map_sub, map_sum, map_mul, ← emb_mk, eb, ed]; exact e.symm
    filter_upwards [ih (B := fun i => insert (a i) (B i)) (half_pos p) (((ENNReal.lt_ofReal_iff_toReal_lt top.2).2 (lt_sub_comm.1 k)).trans_le' (Rk.anti_right
      (sup_le (Submodule.span_mono (singleton_subset_iff.2 (mem_image_of_mem _ (by simp)))) (by gcongr; simp)))), (UltraPower.tendsto_rank U c).eventually_le_const small,
      ((UltraPower.mk_eq_mk U).1 zero).eventually_le_const (half_pos p)] with i rest x y
    have one : Close F (η / 2) s {a i} (B i) := ⟨(norm_nonneg _).trans x, _, y, (Rk_span_le_norm (Seeds.mem_share.2
      ⟨∑ j, op (d' j i) • b j i, sum_mem fun j _ => Submodule.smul_mem _ _ (subset_span (mb j i trivial)), by simp⟩)).trans (ENNReal.ofReal_le_ofReal x)⟩
    exact (close_mono (by grind) le_rfl (rest.union.trans (close_mono (by simp) le_rfl one.union))).weaken (by simp) (by simp)

theorem close_special {F' G' : Type} [OpField F'] [OpField G'] [Consts F' G'] {A B : Set G'} (ψ : F' →+* UltraPower F U) (φ : G' →+* UltraPower G U)
    (e : ∀ a, φ (emb F' G' a) = emb _ _ (ψ a)) {A' : Set (I → G)} {B' : I → Set G} (f : A'.Finite) (a : UltraPower.mk U '' A' ⊆ φ '' A) (b : φ '' B ⊆ UltraPower.mk U '' univ.pi B')
    (p : 0 < η) (h : Close F' δ r A B) : ∀ᶠ i in U, Close F (δ + η) (r + η) ((· i) '' A') (B' i) := by
  obtain ⟨q, y, n, h⟩ := close_mono a b (close_image ψ φ e h)
  obtain ⟨y, rfl⟩ := UltraPower.mk_surjective U y
  filter_upwards [eventually_close (F := F) f (B := fun i => B' i ∪ {g | y i ∣ g}) (half_pos p) (((Rk.anti_right (sup_le (by gcongr; simp) fun _ ⟨g, e⟩ =>
    let ⟨g, k⟩ := UltraPower.mk_surjective U g; subset_span ⟨y * g, fun i _ => .inr (dvd_mul_right ..), by simp [e, k]⟩)).trans h).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg q).2 (lt_add_of_pos_right r p))),
    (UltraPower.tendsto_rank U y).eventually_le_const (lt_add_of_le_of_pos n (half_pos p))] with i h l
  exact (h.trans (close_of_dvd (y := y i) fun g m => m.elim (fun m => ⟨g, subset_span m, by simp⟩) fun m => ⟨0, by simpa⟩)).weaken (by linarith) (by simp)

end FormsAsCovers.Summit.Diagonal.Layers
