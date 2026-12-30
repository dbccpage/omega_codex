import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.LatticeLimit

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.Fibration.Square

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Filter Topology Seeds Model
open MulOpposite (op)
open Submodule (span subset_span span_le)
open scoped Pointwise ENNReal

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Model P d} {B : Fibration X} (S : B.Square) {V : Set X.F} {ε δ θ η Λ : ℝ}

local notation "𝔽" => X.self.Fn

theorem exists_descent (f : V.Finite) (p : 0 < Λ) (h : excess B.L Λ V ∅ < θ) (z : 0 < η) : ∃ w : X.F, ‖w‖ < θ ∧
    ∀ y : S.G, Rk (span X.Fᵐᵒᵖ (S.x '' V) ⊓ ideal X.F y) (ideal X.F (S.x w)) ≤ .ofReal (Λ * (‖y‖ + η)) := by
  obtain ⟨w, s, s0, rank, lt⟩ := exists_of_excess_lt (lt_min h (lt_add_of_pos_right _ z))
  rw [lt_min_iff] at lt
  rw [Submodule.span_empty, bot_sup_eq] at rank
  replace rank : Rk (span X.Fᵐᵒᵖ (S.x '' V)) (ideal X.F (S.x w)) ≤ _ := (Rk_hom (emb B.L X.F).toRingHom S.x.toRingHom S.agree V w).trans rank
  have best : cost X.F Λ (S.x '' V) (S.x w) ≤ excess X.F Λ (S.x '' V) ∅ + η := by
    grw [cost, (div_le_iff₀' p).2 (ENNReal.toReal_le_of_le_ofReal (by positivity) rank), OpHom.rank_map, lt.2, S.le f p]
  refine ⟨w, by linarith, fun y => Rk.le_of_fg ?_⟩
  rintro _ sub ⟨u, rfl⟩
  have same : span X.Fᵐᵒᵖ (u ∪ S.x '' V) = span _ (S.x '' V) := (Submodule.span_union ..).trans (sup_eq_right.2 (sub.trans inf_le_left))
  have few : HasFewFunctions X.F ‖y‖ 0 (u : Set S.G) := ⟨le_rfl, y, le_rfl, (Rk.eq_zero (sub.trans inf_le_right)).trans_le bot_le⟩
  exact (cost_Rk_span_ideal_le_of_few (y := S.x w) (η := η) p (u.finite_toSet.union (f.image S.x)) subset_union_left (by simpa only [cost, excess, same] using best) few).trans_eq (by rw [zero_add])

abbrev E : Type := UltraPower (UltraPower S.G late) late

abbrev embed : S.G →ₒ S.E := (UltraPower.diag late).comp (UltraPower.diag late)

theorem embed_x (a) : S.embed (S.x a) = twice S.x (X.self.embed a) := (twice_mk S.x fun _ => a).symm

theorem embed_y (a) : S.embed (S.y a) = twice S.y (X.self.embed a) := (twice_mk S.y fun _ => a).symm

def IsShort (z : ℕ × ℕ → S.G) : Prop := ∃ k, ∀ q, ∃ V : Finset X.F, V.card ≤ k ∧ z q ∈ span X.Fᵐᵒᵖ (S.x '' V)

namespace IsShort

variable {S} {z w : ℕ × ℕ → S.G}

theorem x (a : ℕ × ℕ → X.F) : S.IsShort (S.x <| a ·) := ⟨1, fun q => ⟨{a q}, le_rfl, subset_span (by simp)⟩⟩

theorem zero : S.IsShort 0 := ⟨0, fun _ => ⟨∅, le_rfl, zero_mem _⟩⟩

theorem add : S.IsShort z → S.IsShort w → S.IsShort (z + w) := fun ⟨k, a⟩ ⟨l, b⟩ => ⟨k + l, fun q => by
  classical
  obtain ⟨⟨U, i, m⟩, V, j, n⟩ := And.intro (a q) (b q)
  exact ⟨U ∪ V, by grw [Finset.card_union_le, i, j], add_mem (Submodule.span_mono (by gcongr; simp) m) (Submodule.span_mono (by gcongr; simp) n)⟩⟩

theorem sum {s : Finset ι} {z : ι → _} (h : ∀ i ∈ s, S.IsShort (z i)) : S.IsShort (∑ i ∈ s, z i) := Finset.sum_induction _ _ (fun _ _ => add) zero h

theorem mul_y (h : S.IsShort z) (b : ℕ × ℕ → X.F) : S.IsShort fun q => z q * S.y (b q) := h.imp fun _ h q => (h q).imp fun _ h => ⟨h.1, Submodule.smul_mem _ (op (b q)) h.2⟩

theorem map (h : S.IsShort z) (a : ℕ × ℕ → X.F) (γ : 𝔖) : S.IsShort fun q => S.x (a q) * γ • z q := h.imp fun _ h q => by
  classical
  obtain ⟨V, l, m⟩ := h q
  exact ⟨V.image (a q * γ • ·), Finset.card_image_le.trans l, by simpa only [Finset.coe_image, image_image, map_mul, map_smul] using mul_mem_span (S.x (a q)) (copy_mem_span γ m)⟩

theorem const {f} (m : f ∈ span X.Fᵐᵒᵖ (range S.x)) : S.IsShort fun _ => f := by
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 m
  exact ⟨_, fun _ => ⟨c.support, le_rfl, Submodule.sum_mem _ fun a m => Submodule.smul_mem _ _ (subset_span ⟨a, m, rfl⟩)⟩⟩

end IsShort

namespace Slight

variable {S} (C : S.Slight) {N N' : Set S.E}

theorem empty : C.Is 0 ∅ := by simpa using C.left 0 finite_empty

theorem biUnion (s : Finset ι) {A : ι → Set S.G} {δ : ι → ℝ} (h : ∀ i ∈ s, C.Is (δ i) (A i)) : C.Is (∑ i ∈ s, δ i) (⋃ i ∈ s, A i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using C.empty
  | cons i s _ ih => simpa using C.union (h i (by simp)) (ih fun j m => h j (by simp [m]))

theorem exists_small (k : ℕ) (p : 0 < ε) : ∃ δ > 0, ∀ (V : Finset X.F) f, V.card ≤ k → f ∈ span X.Fᵐᵒᵖ (S.x '' V) → ‖f‖ ≤ δ → C.Is ε {f} := by
  obtain ⟨Λ, Λ0, price⟩ := ((eventually_gt_atTop (0 : ℝ)).and (((tendsto_const_nhds (x := (k : ℝ))).div_atTop tendsto_id).eventually_lt_const (half_pos p))).exists
  obtain ⟨δ, z, small⟩ := exists_pos_mul_lt (half_pos p) (2 * Λ)
  refine ⟨δ, z, fun V f l m n => ?_⟩
  have few := HasFewFunctions.biUnion (K := B.L) (δ := 0) (r := 1) (A := fun a : X.F => {a}) V fun a _ => ⟨zero_le_one, 0, norm_zero.le, by simpa using Rk_smul_le (1 : B.L) a ⊥⟩
  obtain ⟨w, nw, h⟩ := S.exists_descent V.finite_toSet Λ0 (((few.of (.of_subset fun a m => by simpa)).excess_le Λ0).trans_lt (price.trans_le' (by simp; gcongr))) z
  obtain ⟨a, na, x, e⟩ := exists_of_Rk_lt (r := ε / 2) (((Rk.mono_left (span_le.2 (singleton_subset_iff.2 (Submodule.mem_inf.2 ⟨m, dvd_rfl⟩)))).trans (h f)).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (half_pos p)).2 (by nlinarith)))
  obtain ⟨v, r⟩ := OpField.regular w
  refine C.mono (by linarith) le_rfl (C.of_span (finite_singleton f) (singleton_subset_iff.2 (mem_of_eq_of_mem ?_ (add_mem (Submodule.span_mono ?_
    (mul_mem_span (S.x (w * v)) (sub_mem m (Submodule.smul_mem _ (op a) m)))) (subset_span (.inr (mem_singleton _))))))
    (C.union (C.left w (V.finite_toSet.image (v * ·))) (C.right a (Submodule.span_mono (image_subset_range ..) m))))
  · rw [e, ← mul_assoc, ← map_mul, r, ← e]; simp
  · simp only [image_image, map_mul, mul_assoc]; exact subset_union_left

theorem eventually_null {z} (h : S.IsShort z) (e : mk₂ z = 0) (p : 0 < ε) : ∀ᶠ q in iteratedPairUltrafilter, C.Is ε {z q} := by
  obtain ⟨k, h⟩ := h
  obtain ⟨δ, pos, small⟩ := C.exists_small k p
  exact ((tendsto_mk₂ z).eventually_le_const (by simpa [e] using pos)).mono fun q => let ⟨V, l, m⟩ := h q; small V _ l m

def Exact (ε : ℝ) (N : Set S.E) : Prop := ∃ Z : Set (ℕ × ℕ → S.G), Z.Finite ∧ (∀ z ∈ Z, S.IsShort z) ∧ N ⊆ mk₂ '' Z ∧ ∀ δ > ε, ∀ᶠ q in iteratedPairUltrafilter, C.Is δ ((· q) '' Z)

namespace Exact

variable {C}

theorem finite : C.Exact ε N → N.Finite := fun ⟨_, f, _, l, _⟩ => (f.image _).subset l

theorem mono (h : C.Exact ε N) (l : ε ≤ δ) (k : N' ⊆ N := by exact le_rfl) : C.Exact δ N' := let ⟨Z, f, s, m, h⟩ := h; ⟨Z, f, s, k.trans m, fun _ p => h _ (l.trans_lt p)⟩

theorem embed {N} (h : C.Is ε N) (f : N.Finite) : C.Exact ε (S.embed '' N) := ⟨(fun f _ => f) '' N, f.image _, forall_mem_image.2 fun _ m => .const (C.poly h m),
  (image_image mk₂ (fun f _ => f) N).ge, fun _ l => .of_forall fun _ => C.mono l.le (by simp [image_image]) h⟩

theorem empty : C.Exact 0 ∅ := by simpa using embed C.empty finite_empty

theorem union : C.Exact ε N → C.Exact δ N' → C.Exact (ε + δ) (N ∪ N') := fun ⟨Z, f, s, m, h⟩ ⟨Z', f', s', m', k⟩ =>
  ⟨Z ∪ Z', f.union f', fun z m => m.elim (s z) (s' z), by rw [image_union]; gcongr, fun θ l =>
    ((h (ε + (θ - (ε + δ)) / 2) (by linarith)).and (k (δ + (θ - (ε + δ)) / 2) (by linarith))).mono fun _ h => C.mono (by linarith) (image_union ..).le (C.union h.1 h.2)⟩

theorem biUnion (s : Finset ι) {A : ι → Set S.E} {δ : ι → ℝ} (h : ∀ i ∈ s, C.Exact (δ i) (A i)) : C.Exact (∑ i ∈ s, δ i) (⋃ i ∈ s, A i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using empty
  | cons i s _ ih => simpa using (h i (by simp)).union (ih fun j m => h j (by simp [m]))

theorem map (h : C.Exact ε N) (a : 𝔽) (γ : 𝔖) : C.Exact ε ((twice S.x a * γ • ·) '' N) := by
  obtain ⟨⟨Z, f, s, m, h⟩, a, rfl⟩ := And.intro h (mk₂_surjective a)
  exact ⟨_, f.image fun z q => S.x (a q) * γ • z q, forall_mem_image.2 fun z m => (s z m).map a γ,
    (image_mono m).trans (by simp only [image_image, twice_mk, smul_mk₂, ← map_mul]; rfl),
    fun δ l => (h δ l).mono fun q h => by simpa only [image_image] using C.mul (a q) (C.copy γ h)⟩

theorem copy (h : C.Exact ε N) (γ : 𝔖) : C.Exact ε ((γ • ·) '' N) := by simpa only [map_one, one_mul] using h.map 1 γ

theorem mul (h : C.Exact ε N) (a : 𝔽) : C.Exact ε ((twice S.x a * ·) '' N) := by simpa only [one_smul] using h.map a 1

theorem of_span (h : C.Exact ε N) (f' : N'.Finite) (l : N' ⊆ span 𝔽ᵐᵒᵖ N) : C.Exact ε N' := by
  obtain ⟨Z, -, s, m, h⟩ := h
  have this (a) (i : a ∈ N') : ∃ z, S.IsShort z ∧ mk₂ z = a ∧ ∀ q, z q ∈ span X.Fᵐᵒᵖ ((· q) '' Z) := by
    refine Submodule.span_induction (fun _ i => let ⟨z, i, e⟩ := m i; ⟨z, s z i, e, fun _ => subset_span ⟨z, i, rfl⟩⟩) ⟨0, .zero, map_zero _, fun _ => zero_mem _⟩
      (fun _ _ _ _ ⟨z, a, b, c⟩ ⟨w, a', b', c'⟩ => ⟨_, a.add a', by simp [b, b'], fun q => add_mem (c q) (c' q)⟩) (fun t _ _ ⟨z, a, b, c⟩ => ?_) (l i)
    obtain ⟨y, e⟩ := mk₂_surjective t.unop
    exact ⟨_, a.mul_y y, by rw [smul_eq, ← e, ← b, emb_mk₂, ← map_mul]; rfl, fun q => Submodule.smul_mem _ (op (y q)) (c q)⟩
  choose! z a b c using this
  exact ⟨_, f'.image z, forall_mem_image.2 a, fun x i => ⟨_, ⟨x, i, rfl⟩, b x i⟩, fun δ l => (h δ l).mono fun q =>
    C.of_span ((f'.image _).image _) (image_subset_iff.2 (image_subset_iff.2 (c · · q)))⟩

theorem times (h : C.Exact ε N) {M : Set 𝔽} (g : M.Finite) : C.Exact ε (tens N (twice S.x '' M)) := by
  obtain ⟨Z, f, s, m, h⟩ := h
  choose a e using mk₂_surjective (R := X.F)
  refine ⟨_, f.image2 (fun z b q => S.x (od (a b q)) * ev (z q)) g, forall_mem_image2.2 fun z i b _ => ?_, (tens_mono m le_rfl).trans (tens_subset.2 ?_),
    fun δ l => (h δ l).mono fun q h => C.mono le_rfl ?_ (C.times (f.image _) (g.image (a · q)) h)⟩
  · obtain ⟨γ, k⟩ := exists_move_on TestsBoundedBy.even (countable_range z)
    simpa only [← k _ (mem_range_self _)] using! (s z i).map (od <| a b ·) γ
  · rintro _ ⟨z, i, rfl⟩ _ ⟨b, j, rfl⟩
    exact ⟨_, ⟨z, i, b, j, rfl⟩, by conv_rhs => rw [(commute_evenEmbedding_oddEmbedding ..).eq, ← e b, twice_mk, show od (mk₂ _) = _ from move_mk₂ .., show ev (mk₂ _) = _ from move_mk₂ .., ← map_mul]
                                    simp only [map_oddEmbedding]; rfl⟩
  · rintro _ ⟨_, ⟨z, i, b, j, rfl⟩, rfl⟩
    exact mem_tens.2 ⟨_, ⟨z, i, rfl⟩, _, ⟨_, ⟨b, j, rfl⟩, rfl⟩, by simp only [map_oddEmbedding]; exact commute_evenEmbedding_oddEmbedding ..⟩

variable (C) in
theorem left {M : Set 𝔽} (f : M.Finite) {w : 𝔽} (h : ∀ a ∈ M, w ∣ a) : C.Exact ‖w‖ (twice S.x '' M) := by
  obtain ⟨w, rfl⟩ := mk₂_surjective w
  choose! z e using fun a m => mk₂_surjective.exists.1 (h a m)
  exact ⟨_, f.image fun a q => S.x (w q * z a q), forall_mem_image.2 fun _ _ => .x _, image_subset_iff.2 fun a m =>
    ⟨_, ⟨a, m, rfl⟩, ((congrArg _ ((e a m).trans (map_mul ..).symm)).trans (twice_mk ..)).symm⟩,
    fun δ l => ((tendsto_mk₂ w).eventually_le_const l).mono fun q l => C.mono l (by simp only [image_image]; rfl) (C.left (w q) (f.image (z · q)))⟩

variable (C) in
theorem right {z} (h : S.IsShort z) (w : 𝔽) : C.Exact ‖w‖ {mk₂ z * twice S.y w} := by
  obtain ⟨w, rfl⟩ := mk₂_surjective w
  refine ⟨{_}, finite_singleton _, forall_eq.2 (h.mul_y w), singleton_subset_iff.2 ⟨_, rfl, by rw [twice_mk, ← map_mul]; rfl⟩,
    fun δ l => ((tendsto_mk₂ w).eventually_le_const l).mono fun q l => C.mono l (image_singleton ..).le (C.right _ ?_)⟩
  exact Submodule.span_mono (image_subset_range ..) (h.choose_spec q).choose_spec.2

theorem eventually {Z : Set (ℕ × ℕ → S.G)} (ex : C.Exact ε (mk₂ '' Z)) (f : Z.Finite) (short : ∀ z ∈ Z, S.IsShort z) (l : ε < δ) : ∀ᶠ q in iteratedPairUltrafilter, C.Is δ ((· q) '' Z) := by
  obtain ⟨⟨Z', -, s, m, h⟩, θ, a, b⟩ := And.intro ex (exists_between l)
  lift Z to Finset (ℕ × ℕ → S.G) using f
  obtain ⟨η, p, small⟩ := exists_pos_mul_lt (sub_pos.2 b) Z.card
  choose! w i e using fun z (i : z ∈ Z) => m ⟨z, i, rfl⟩
  filter_upwards [h θ a, Z.eventually_all.2 fun z m => C.eventually_null ((short z m).add ((s _ (i z m)).mul_y (-1))) (by
    simpa [← Pi.neg_def, ← sub_eq_add_neg] using sub_eq_zero.2 (e z m).symm) p] with q h k
  refine C.mono (by simp; linarith) le_rfl (C.of_span (toFinite _) (image_subset_iff.2 fun z m => ?_) (C.union h (C.biUnion Z k)))
  rw [mem_preimage, ← add_neg_cancel_comm_assoc (w z q) (z q)]
  exact add_mem (subset_span (.inl ⟨_, i z m, rfl⟩)) (subset_span (.inr (mem_iUnion₂.2 ⟨z, m, by simp⟩)))

end Exact

end Slight

end FormsAsCovers.Summit.Diagonal.Fibration.Square
