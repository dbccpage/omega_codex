import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Layers.RelativeRanks

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.Layers

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Set Filter Topology
open Submodule (span subset_span span_le span_mono)
open scoped Pointwise

variable {K G Ω : Type} [OpField K] [OpField G] [Consts K G] (x : K →ₒ G)

def IsRow (A : Set G) : Prop := A.Finite ∧ A ⊆ span Kᵐᵒᵖ (range x)

structure GradedSmallSetSystem where
  Is : ℝ → Set G → Prop
  empty : Is 0 ∅
  mono {ε δ : ℝ} {N : Set G} : ε ≤ δ → Is ε N → Is δ N
  union {ε δ : ℝ} {N N' : Set G} : Is ε N → Is δ N' → Is (ε + δ) (N ∪ N')
  copy (γ : 𝔖) {ε : ℝ} {N : Set G} : Is ε N → Is ε ((γ • ·) '' N)
  mul (a : K) {ε : ℝ} {N : Set G} : Is ε N → Is ε ((x a * ·) '' N)
  small (a : K) : Is ‖a‖ {x a}
  times {ε : ℝ} {N A : Set G} : N.Finite → IsRow x A → Is ε N → Is ε (tens N A)

def block (E g : Set G) (M : Set K) : Set G := tens E (tens g (x '' M))

def diffs (s : Set (K × K)) : Set G := (fun a => x a.1 - emb K G a.2) '' s

variable {x} {A A' B B' N : Set G} {δ δ' r r' : ℝ}

namespace IsRow

theorem empty : IsRow x ∅ := ⟨finite_empty, empty_subset _⟩
theorem one : IsRow x 1 := ⟨finite_one, one_subset.2 (subset_span ⟨1, map_one x⟩)⟩
theorem union (h : IsRow x A) (k : IsRow x B) : IsRow x (A ∪ B) := ⟨h.1.union k.1, union_subset h.2 k.2⟩
theorem image {M : Set K} (f : M.Finite) : IsRow x (x '' M) := ⟨f.image _, (image_subset_range ..).trans subset_span⟩
theorem iUnion {g : ℕ → Set G} {s : Set ℕ} (h : ∀ a, IsRow x (g a)) (f : s.Finite) : IsRow x (⋃ a ∈ s, g a) := ⟨f.biUnion fun a _ => (h a).1, iUnion₂_subset fun a _ => (h a).2⟩

theorem copy (h : IsRow x A) (γ : 𝔖) : IsRow x ((γ • ·) '' A) :=
  ⟨h.1.image _, image_subset_iff.2 fun _ m => span_mono (by rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨_, map_smul ..⟩) (copy_mem_span γ (h.2 m))⟩

protected theorem tens (h : IsRow x A) (k : IsRow x B) : IsRow x (tens A B) :=
  ⟨finite_tens h.1 k.1, (tens_subset_span h.2 k.2).trans (span_mono (by rw [← image_univ, ← image_tens]; exact image_mono (subset_univ _)))⟩

theorem diffs {s : Set (K × K)} (f : s.Finite) : IsRow x (diffs x s) := ⟨f.image _, image_subset_iff.2 fun a _ =>
  sub_mem (subset_span (mem_range_self _)) (one_mul (emb K G a.2) ▸ Submodule.smul_mem _ (.op a.2) (one.2 rfl))⟩

end IsRow

namespace GradedSmallSetSystem

variable (S : GradedSmallSetSystem x)

def RankLeModuloRow (δ r : ℝ) (A B : Set G) : Prop := 0 ≤ r ∧ ∃ N, IsRow x N ∧ S.Is δ N ∧ Rk (span Kᵐᵒᵖ A) (span Kᵐᵒᵖ (N ∪ B)) ≤ .ofReal r

variable {S}

omit [OpField K] [Consts K G] in
theorem _root_.FormsAsCovers.Summit.Diagonal.Layers.exists_comm (f : N.Finite) (a : A.Finite) : ∃ γ : 𝔖, (γ • ·) '' tens N A = tens A N := by
  obtain ⟨⟨u, e⟩, v, k⟩ := And.intro (exists_move_on TestsBoundedBy.odd a.countable) (exists_move_on TestsBoundedBy.even f.countable)
  obtain ⟨γ, i, j⟩ := Seeds.exists_standard (a.image od) (f.image ev) (by rintro _ ⟨_, -, rfl⟩ _ ⟨_, -, rfl⟩; exact (evenEmbedding_apart_oddEmbedding _ _).symm)
  obtain ⟨w, half⟩ := Seeds.exists_halves (F := G) u⁻¹ v⁻¹
  use w * γ
  rw [tens_eq, tens_eq, image_image2, image2_swap]
  refine image2_congr fun c n b m => ?_
  rw [mul_smul, smul_mul', i _ ⟨c, n, rfl⟩, j _ ⟨b, m, rfl⟩, smul_mul', (half _).1, (half _).2, inv_smul_eq_iff.2 (show od c = _ from e c n),
    inv_smul_eq_iff.2 (show ev b = _ from k b m), commute_evenEmbedding_oddEmbedding]

theorem times' (f : N.Finite) (a : IsRow x A) (h : S.Is δ N) : S.Is δ (tens A N) := let ⟨γ, e⟩ := exists_comm f a.1; e ▸ S.copy γ (S.times f a h)

namespace RankLeModuloRow

theorem of_span (h : A ⊆ span Kᵐᵒᵖ B) : S.RankLeModuloRow 0 0 A B := ⟨le_rfl, ∅, .empty, S.empty, (Rk.eq_zero (by simpa [span_le])).trans_le bot_le⟩

theorem of_slight (a : IsRow x A) (h : S.Is δ A) : S.RankLeModuloRow δ 0 A B := ⟨le_rfl, A, a, h, (Rk.eq_zero (span_mono (by simp))).trans_le bot_le⟩

theorem weaken (h : S.RankLeModuloRow δ r A B) (l : δ ≤ δ') (k : r ≤ r') : S.RankLeModuloRow δ' r' A B := let ⟨p, N, a, b, c⟩ := h; ⟨p.trans k, N, a, S.mono l b, by grw [c, k]⟩

theorem mono (h : S.RankLeModuloRow δ r A B) (l : A' ⊆ A) (k : B ⊆ B') : S.RankLeModuloRow δ r A' B' := let ⟨p, N, a, b, c⟩ := h; ⟨p, N, a, b, c.trans' (by gcongr)⟩

theorem union : S.RankLeModuloRow δ r A (A' ∪ B) → S.RankLeModuloRow δ' r' A' B → S.RankLeModuloRow (δ + δ') (r + r') (A ∪ A') B
  | ⟨p, _, a, b, c⟩, ⟨q, _, d, e, f⟩ => ⟨add_nonneg p q, _, a.union d, S.union b e, by
    rw [ENNReal.ofReal_add p q, Submodule.span_union A, sup_comm, Rk.sup_left, add_comm, ← Submodule.span_union]
    exact add_le_add (c.trans' (Rk.anti_right (span_mono (by grind)))) (f.trans' (by gcongr; simp))⟩

theorem trans (h : S.RankLeModuloRow δ r A A') (k : S.RankLeModuloRow δ' r' A' B) : S.RankLeModuloRow (δ + δ') (r + r') A B := ((h.mono le_rfl (by simp)).union k).mono (by simp) le_rfl

theorem copy (γ : 𝔖) : S.RankLeModuloRow δ r A B → S.RankLeModuloRow δ r ((γ • ·) '' A) ((γ • ·) '' B)
  | ⟨p, N, a, b, c⟩ => ⟨p, _, a.copy γ, S.copy γ b, c.trans' (Rk_image_le (MulSemiringAction.toRingHom 𝔖 K γ) (DistribSMul.toAddMonoidHom G γ) (by simp [smul_mul']) A
    fun _ m => image_union .. ▸ copy_mem_span γ m)⟩

protected theorem tens (a : IsRow x A) (a' : IsRow x A') : S.RankLeModuloRow δ r A B → S.RankLeModuloRow δ' r' A' B' → S.RankLeModuloRow (δ + δ') (r' * r) (tens A A') (tens B A' ∪ tens A B')
  | ⟨p, N, n, b, c⟩, ⟨q, N', n', e, f⟩ => by
    refine ⟨mul_nonneg q p, _, (n.tens a').union (a.tens n'), S.union (S.times n.1 a' b) (times' n'.1 a e), (Rk_tens_le_of_span
      (fun _ m v k => ev_mul_mem (fun _ m => subset_span ?_) m) (fun _ m _ k => ev_mul_mem (fun s m => mul_oddEmbedding_mem_of_mem_span (fun _ k => subset_span ?_) k) m) f).trans
        ((mul_le_mul_right c _).trans (ENNReal.ofReal_mul q).ge)⟩
    exacts [m.imp (.inl <| mul_mem_tens · k) (.inl <| mul_mem_tens · k), k.imp (.inr <| mul_mem_tens m ·) (.inr <| mul_mem_tens m ·)]

theorem steps {A : ℕ → Set G} {n} : S.RankLeModuloRow δ r (⋃ a < n, A a) ∅ → ∃ m : ℕ → ℝ, ∑ a ∈ .range n, m a ≤ r ∧ ∀ a < n, S.RankLeModuloRow δ (m a) (A a) (⋃ b ∈ Ioo a n, A b)
  | ⟨p, N, row, h, l⟩ => by
    let X (a) := span Kᵐᵒᵖ (N ∪ ⋃ b ∈ Ico a n, A b)
    have sum := (Rk.sum_chain (X := X) (fun _ _ l => span_mono (union_subset_union_right _ (biUnion_subset_biUnion_left (Ico_subset_Ico_left l)))) n).trans_le
      (l.trans' (by simp [X, Submodule.span_union]))
    have top := ENNReal.sum_ne_top.1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top sum)
    exact ⟨_, (ENNReal.toReal_sum top).ge.trans (ENNReal.toReal_le_of_le_ofReal p sum), fun a m => ⟨ENNReal.toReal_nonneg, N, row, h,
      (Rk.mono_left (span_mono fun _ k => .inr (mem_iUnion₂.2 ⟨a, ⟨le_rfl, m⟩, k⟩))).trans (ENNReal.ofReal_toReal (top a (by simpa))).ge⟩⟩

end RankLeModuloRow

variable (S) (l : Ultrafilter Ω)

def Lim (κ : Ω → ℝ) (r : ℝ) (A B : Ω → Set G) : Prop := ∀ δ > 0, ∀ᶠ ω in l, S.RankLeModuloRow δ ((r + δ) * κ ω) (A ω) (B ω)

structure IsFlag (ε C : ℝ) (n : ℕ) (T : Set K) (s : ℕ → Set (K × K)) (g : Ω → ℕ → Set G) (M : Ω → Set K) (κ : Ω → ℝ) : Prop where
  pairs (a) : (s a).Finite ∧ ∀ p ∈ s a, p.1 ∈ T
  row (ω a) : IsRow x (g ω a)
  frame (ω) : (M ω).Finite
  pos (ω) : 0 < κ ω
  total : S.Lim l κ C (fun ω => block x 1 (⋃ a < n, g ω a) (M ω)) fun _ => ∅
  kept {a t} : a < n → t ∈ T → S.Lim l κ 0 (fun ω => block x {x t} (g ω a) (M ω)) fun ω => block x 1 (g ω a) (M ω)
  steps : ∃ r m : ℕ → ℝ, ∑ a ∈ .range n, r a ∈ Icc 0 ε ∧ ∑ a ∈ .range n, m a ∈ Icc 0 C ∧ ∀ a < n,
    (S.Lim l κ (r a) (fun ω => block x (diffs x (s a)) (g ω a) (M ω)) fun ω => block x 1 (⋃ b ∈ Ioo a n, g ω b) (M ω)) ∧
    S.Lim l κ (m a) (fun ω => block x 1 (g ω a) (M ω)) fun ω => block x 1 (⋃ b ∈ Ioo a n, g ω b) (M ω)

variable {S l} {κ κ' : Ω → ℝ} {A A' B B' : Ω → Set G}

namespace Lim

theorem mono (h : S.Lim l κ r A B) (a : ∀ ω, A' ω ⊆ A ω) (b : ∀ ω, B ω ⊆ B' ω) : S.Lim l κ r A' B' := fun δ p => (h δ p).mono fun ω h => h.mono (a ω) (b ω)

theorem map (h : S.Lim l κ r A B) (γ : 𝔖) (a : ∀ ω, A' ω ⊆ span Kᵐᵒᵖ ((γ • ·) '' A ω)) (b : ∀ ω, (γ • ·) '' B ω ⊆ B' ω) : S.Lim l κ r A' B' := fun δ p =>
  (h δ p).mono fun ω h => by simpa using (RankLeModuloRow.of_span (a ω)).trans ((h.copy γ).mono le_rfl (b ω))

theorem join (h : S.Lim l κ r A fun ω => A' ω ∪ B ω) (k : S.Lim l κ r' A' B) : S.Lim l κ (r + r') (fun ω => A ω ∪ A' ω) B := fun _ p =>
  ((h _ (half_pos p)).and (k _ (half_pos p))).mono fun _ h => (h.1.union h.2).weaken (by simp) (by linarith)

theorem union (h : S.Lim l κ r A B) (k : S.Lim l κ r' A' B) : S.Lim l κ (r + r') (fun ω => A ω ∪ A' ω) B := (h.mono (by simp) (by simp)).join k

theorem of_span (pos : ∀ ω, 0 < κ ω) (h : ∀ ω, A ω ⊆ span Kᵐᵒᵖ (B ω)) : S.Lim l κ 0 A B := fun _ p =>
  .of_forall fun ω => (RankLeModuloRow.of_span (h ω)).weaken p.le (by have := pos ω; positivity)

theorem trans (h : S.Lim l κ r A A') (k : S.Lim l κ r' A' B) : S.Lim l κ (r + r') A B := ((h.mono (fun _ => le_rfl) fun _ => subset_union_left).join k).mono (by simp) fun _ => le_rfl

theorem nonneg (h : S.Lim l κ r A B) (pos : ∀ ω, 0 < κ ω) : 0 ≤ r := le_of_forall_pos_le_add fun δ p => (h δ p).exists.elim fun ω h => nonneg_of_mul_nonneg_left h.1 (pos ω)

theorem left (h : S.Lim l κ 0 A A') (k : S.Lim l κ r A' B) : S.Lim l κ r A B := zero_add r ▸ h.trans k

theorem biUnion {ι : Type} {s : Set ι} {A : ι → Ω → Set G} (pos : ∀ ω, 0 < κ ω) (f : s.Finite) (h : ∀ a ∈ s, S.Lim l κ 0 (A a) B) : S.Lim l κ 0 (fun ω => ⋃ a ∈ s, A a ω) B := by
  induction s, f using Finite.induction_on with
  | empty => exact of_span pos (by simp)
  | insert _ _ ih => rw [forall_mem_insert] at h; simpa only [biUnion_insert, add_zero] using h.1.union (ih h.2)

theorem of_singles {E : Set G} (pos : ∀ ω, 0 < κ ω) (f : E.Finite) (h : ∀ a ∈ E, S.Lim l κ 0 (tens {a} <| A ·) B) : S.Lim l κ 0 (tens E <| A ·) B :=
  (biUnion pos f h).mono (fun _ => tens_subset.2 fun a m _ k => mem_biUnion m (mul_mem_tens (mem_singleton a) k)) fun _ => le_rfl

theorem right (h : S.Lim l κ r A fun ω => B ω ∪ A' ω) (k : S.Lim l κ r' A' B') : S.Lim l κ (r + r') A fun ω => B ω ∪ B' ω :=
  ((h.mono (fun _ => le_rfl) (by grind)).join (k.mono (fun _ => le_rfl) fun _ => subset_union_right)).mono (by simp) fun _ => le_rfl

protected theorem tens (h : S.Lim l κ r A B) (k : S.Lim l κ' r' A' B') (a : ∀ ω, IsRow x (A ω)) (a' : ∀ ω, IsRow x (A' ω)) (pos : ∀ ω, 0 < κ ω * κ' ω) :
    S.Lim l (κ * κ') (r * r') (fun ω => tens (A ω) (A' ω)) fun ω => tens (B ω) (A' ω) ∪ tens (A ω) (B' ω) := fun δ p => by
  obtain ⟨η, q, half, small⟩ := ((eventually_lt_nhds (half_pos p)).and
    ((Continuous.tendsto (f := fun η => (r + η) * (r' + η)) (by fun_prop) 0).eventually_le_const (u := r * r' + δ) (by simpa))).exists_gt
  exact ((h η q).and (k η q)).mono fun ω h => (h.1.tens (a ω) (a' ω) h.2).weaken (by linarith) (by rw [Pi.mul_apply]; nlinarith [pos ω])

theorem exists_rates {n ε} {A B : Ω → ℕ → Set G} {δ : Ω → ℝ} (lim : Tendsto δ l (𝓝 0)) (pos : ∀ ω, 0 < κ ω)
    (h : ∀ᶠ ω in l, ∃ r : ℕ → ℝ, ∑ a ∈ .range n, r a ≤ ε * κ ω ∧ ∀ a < n, S.RankLeModuloRow (δ ω) (r a) (A ω a) (B ω a)) :
    ∃ r : ℕ → ℝ, ∑ a ∈ .range n, r a ∈ Icc 0 ε ∧ ∀ a < n, S.Lim l κ (r a) (A · a) (B · a) := by
  obtain ⟨r, h⟩ := h.choice
  have (a) (m : a < n) : ∃ c ∈ Icc 0 ε, Tendsto (fun ω => r ω a / κ ω) l (𝓝 c) := isCompact_Icc.ultrafilter_le_nhds' (l.map _) <| h.mono fun ω h =>
    ⟨div_nonneg (h.2 a m).1 (pos ω).le, (div_le_iff₀ (pos ω)).2 (h.1.trans' (Finset.single_le_sum (fun a m => (h.2 a (by simpa using m)).1) (by simpa)))⟩
  choose! c mem tend using this
  refine ⟨c, ⟨Finset.sum_nonneg fun a m => (mem a (by simpa using m)).1, le_of_tendsto (tendsto_finsetSum _ fun a m => tend a (by simpa using m))
    (h.mono fun ω h => by rw [← Finset.sum_div, div_le_iff₀ (pos ω)]; exact h.1)⟩, fun a m η p => ?_⟩
  filter_upwards [h, lim.eventually_le_const p, (tend a m).eventually_le_const (lt_add_of_pos_right _ p)] with ω h x y using (h.2 a m).weaken x ((div_le_iff₀ (pos ω)).1 y)

end Lim

variable (x) in
theorem exists_blocks : ∃ γ : 𝔖, ∀ E g E' g' M M', (γ • ·) '' tens (block x E g M) (block x E' g' M') = block x (tens E E') (tens g g') (tens M M') := by
  obtain ⟨u, e⟩ := exists_middle (F := G)
  obtain ⟨v, k⟩ := Seeds.exists_halves (F := G) 1 u
  have middle (A B C D : Set G) : (u • ·) '' tens (tens A B) (tens C D) = tens (tens A C) (tens B D) := by
    simp only [tens_eq, image_image2]; exact image2_image2_image2_comm e
  refine ⟨v * u, fun E g E' g' M M' => ?_⟩
  simp only [mul_smul, block, image_tens]
  rw [← image_image (v • ·), middle, ← middle g _ g', tens_eq (tens E E'), tens_eq (tens E E'), image_image2, image2_image_right]
  simp only [smul_mul', k, one_smul]

def pairs (s t : Set (K × K)) : Set (K × K) := image2 (fun a b => (ev a.1 * od b.1, ev a.2 * od b.2)) s t

theorem block_pairs (s t : Set (K × K)) (g M) : block x (diffs x (pairs s t)) g M ⊆
    span Kᵐᵒᵖ (block x (tens (diffs x s) (diffs x t)) g M ∪ (block x (tens 1 (diffs x t)) g M ∪ block x (tens (diffs x s) 1) g M)) := by
  refine tens_subset.2 ?_
  rintro _ ⟨_, ⟨a, i, b, j, rfl⟩, rfl⟩ z m
  refine mem_of_eq_of_mem ?_ (add_mem (subset_span (.inl (mul_mem_tens (mul_mem_tens ⟨a, i, rfl⟩ ⟨b, j, rfl⟩) m)))
    (add_mem (Submodule.smul_mem _ (MulOpposite.op (ev (ev a.2))) (subset_span (.inr (.inl (mul_mem_tens (mul_mem_tens (mem_singleton 1) ⟨b, j, rfl⟩) m)))))
      (Submodule.smul_mem _ (MulOpposite.op (ev (od b.2))) (subset_span (.inr (.inr (mul_mem_tens (mul_mem_tens ⟨a, i, rfl⟩ (mem_singleton 1)) m)))))))
  have out (u : G) (c : K) : MulOpposite.op (ev c) • (ev u * od z) = ev (u * emb K G c) * od z := by simp [(commute_evenEmbedding_oddEmbedding _ z).right_comm]
  rw [out, out, ← add_mul, ← add_mul, ← map_add, ← map_add]
  congr 2
  simp only [map_mul, map_sub, map_one, map_ev, map_oddEmbedding, mul_sub, sub_mul, one_mul, mul_one, (commute_evenEmbedding_oddEmbedding (emb K G a.2) _).eq]; abel

theorem IsFlag.keeps {ε C n T s g M a} (h : S.IsFlag l ε C n T s g M κ) (m : a < n) : S.Lim l κ 0 (fun ω => block x (diffs x (s a)) (g ω a) (M ω)) fun ω => block x 1 (g ω a) (M ω) :=
  .of_singles h.pos ((h.1 a).1.image _) <| forall_mem_image.2 fun p k => by
    refine .left (.of_span h.pos fun ω => ?_) (add_zero (0 : ℝ) ▸ (h.kept m ((h.1 a).2 p k)).union (.of_span h.pos fun _ => subset_span) :)
    rw [block, block, tens_eq {x p.1}, tens_eq 1, ← image2_union_left, ← tens_eq]
    exact tens_subset_span (singleton_subset_iff.2 (sub_mem (subset_span (.inl rfl)) (one_mul (emb K G p.2) ▸ Submodule.smul_mem _ (MulOpposite.op p.2) (subset_span (.inr rfl))))) subset_span

attribute [local irreducible] Grand.Variety.tens

theorem IsFlag.of_last {ε C n T} {s : ℕ → Set (K × K)} {g : Ω → ℕ → Set G} {M : Ω → Set K} {δ : Ω → ℝ} (pairs : ∀ a, (s a).Finite ∧ ∀ p ∈ s a, p.1 ∈ T) (row : ∀ ω a, IsRow x (g ω a))
    (frame : ∀ ω, (M ω).Finite) (pos : ∀ ω, 0 < κ ω) (lim : Tendsto δ l (𝓝 0))
    (h : ∀ᶠ ω in l, S.Is (δ ω) (g ω n) ∧ S.RankLeModuloRow (δ ω) (C * κ ω) (block x 1 (⋃ a ≤ n, g ω a) (M ω)) ∅ ∧ ∃ r : ℕ → ℝ, ∑ a ∈ .range n, r a ≤ ε * κ ω ∧
      ∀ a < n, S.RankLeModuloRow (δ ω) (r a) (block x (diffs x (s a)) (g ω a) (M ω)) (block x 1 (⋃ b ∈ Ioc a n, g ω b) (M ω)))
    (k : ∀ t ∈ T, ∀ᶠ ω in l, ∀ a < n, S.RankLeModuloRow (δ ω) (δ ω * κ ω) (block x {x t} (g ω a) (M ω)) (block x 1 (g ω a) (M ω))) : S.IsFlag l ε C (n + 1) T s g M κ := by
  have last {E ω B} (e : IsRow x E) (h : S.Is (δ ω) (g ω n)) : S.RankLeModuloRow (δ ω) 0 (block x E (g ω n) (M ω)) B :=
    have r := (row ω n).tens (.image (frame ω)); .of_slight (e.tens r) (times' r.1 e (S.times (row ω n).1 (.image (frame ω)) h))
  obtain ⟨r, sr, first⟩ := Lim.exists_rates (S := S) (n := n + 1) (ε := ε) (A := fun ω a => block x (diffs x (s a)) (g ω a) (M ω)) (B := fun ω a => block x 1 (⋃ b ∈ Ioc a n, g ω b) (M ω))
    lim pos <| h.mono fun ω ⟨thin, _, r, sum, h⟩ => ⟨Function.update r n 0, by simpa [Finset.sum_range_succ, Finset.sum_update_of_notMem],
      Nat.forall_lt_succ_right.2 ⟨fun a m => by simpa only [Function.update_of_ne m.ne] using h a m, by simpa using last (.diffs (pairs n).1) thin⟩⟩
  have union (J : Set ℕ) (ω) : block x 1 (⋃ b ∈ J, g ω b) (M ω) = ⋃ b ∈ J, block x 1 (g ω b) (M ω) := by simp only [block, tens_eq, image2_iUnion_left, image2_iUnion_right]
  simp only [← Nat.lt_succ_iff] at h
  obtain ⟨m, sm, second⟩ := Lim.exists_rates lim pos (h.mono fun ω h => RankLeModuloRow.steps (h.2.1.mono (union (Iio (n + 1)) ω).ge le_rfl))
  refine ⟨pairs, row, frame, pos, fun η p => (h.and (lim.eventually_le_const p)).mono fun ω h => h.1.2.1.weaken h.2 (by nlinarith [pos ω]), fun {a t} lt mem η p => ?_,
    r, m, sr, sm, fun a lt => ⟨(first a lt).mono (fun _ => le_rfl) (by simp [Nat.lt_succ_iff]), (second a lt).mono (fun _ => le_rfl) (union _ · |>.ge)⟩⟩
  filter_upwards [h, k t mem, lim.eventually_le_const p] with ω h k small
  obtain lt | rfl := Nat.lt_succ_iff_lt_or_eq.1 lt
  exacts [(k a lt).weaken small (by nlinarith [pos ω]), (last (image_singleton ▸ .image (finite_singleton t)) h.1).weaken small (by nlinarith [pos ω])]

set_option maxHeartbeats 800000 in
theorem IsFlag.mul {ε C ε' C' n n' P P' s s' g g' M M'} (h : S.IsFlag l ε C n P s g M κ) (k : S.IsFlag l ε' C' n' P' s' g' M' κ') : S.IsFlag l (C * ε' + ε * C') (C * C') (n * n') (tens P P')
    (fun a => GradedSmallSetSystem.pairs (s (a / n')) (s' (a % n'))) (fun ω a => tens (g ω (a / n')) (g' ω (a % n'))) (fun ω => tens (M ω) (M' ω)) (κ * κ') := by
  obtain ⟨γ, e⟩ := exists_blocks x
  have pos (ω) := mul_pos (h.pos ω) (k.pos ω)
  have ones : tens (1 : Set G) 1 = 1 := by simp [tens_one, singleton_one]
  have rows {ε C n P s g M κ} (h : S.IsFlag l ε C n P s g M κ) : (∀ a ω, IsRow x (block x (diffs x (s a)) (g ω a) (M ω))) ∧ (∀ a ω, IsRow x (block x 1 (g ω a) (M ω))) ∧
      ∀ J : Set ℕ, J.Finite → ∀ ω, IsRow x (block x 1 (⋃ a ∈ J, g ω a) (M ω)) := ⟨fun a ω => (IsRow.diffs (h.1 a).1).tens ((h.2 ω a).tens (.image (h.3 ω))),
    fun a ω => IsRow.one.tens ((h.2 ω a).tens (.image (h.3 ω))), fun _ f ω => IsRow.one.tens ((IsRow.iUnion (h.2 ω) f).tens (.image (h.3 ω)))⟩
  obtain ⟨⟨E, U, T⟩, E', U', T'⟩ := And.intro (rows h) (rows k)
  have part {ε C n P s g M κ} (h : S.IsFlag l ε C n P s g M κ) {Z : Ω → Set G} (z : ∀ ω, Z ω ⊆ ⋃ a < n, g ω a) : S.Lim l κ C (fun ω => block x 1 (Z ω) (M ω)) fun _ => ∅ :=
    h.total.mono (fun ω => tens_mono le_rfl (tens_mono (z ω) le_rfl)) fun _ => le_rfl
  have index {a b} (i : a < n) (j : b < n') : b + a * n' < n * n' ∧ (b + a * n') / n' = a ∧ (b + a * n') % n' = b :=
    ⟨by nlinarith, by rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt j, zero_add], by simp [Nat.mod_eq_of_lt j]⟩
  have split {c} (m : c < n * n') : c / n' < n ∧ c % n' < n' := ⟨(Fin.divNat ⟨c, m⟩).2, (Fin.modNat ⟨c, m⟩).2⟩
  have all {a b r r'} {Z Z' : Ω → Set G} (i : a < n) (j : b < n') (z : ∀ ω, (γ • ·) '' Z ω ⊆ Z' ω)
      (u : S.Lim l (κ * κ') r (fun ω => tens (block x 1 (g ω a) (M ω)) (block x (diffs x (s' b)) (g' ω b) (M' ω))) Z)
      (v : S.Lim l (κ * κ') r' (fun ω => tens (block x (diffs x (s a)) (g ω a) (M ω)) (block x 1 (g' ω b) (M' ω))) Z) :
      S.Lim l (κ * κ') (r + r') (fun ω => block x (diffs x (GradedSmallSetSystem.pairs (s a) (s' b))) (tens (g ω a) (g' ω b)) (tens (M ω) (M' ω))) Z' := by
    rw [← zero_add (r + r'), ← mul_zero 0]
    exact (((h.keeps i).tens (k.keeps j) (E a) (E' b) pos).mono (fun _ => le_rfl) (fun ω => subset_union_left (t := Z ω)) |>.join (u.union v)).map γ
      (fun _ => by simpa only [image_union, e] using block_pairs _ _ _ _) z
  obtain ⟨⟨r, m, sr, sm, step⟩, r', m', sr', sm', step'⟩ := And.intro h.steps k.steps
  have sum (u v : ℕ → ℝ) : ∑ c ∈ .range (n * n'), u (c / n') * v (c % n') = (∑ a ∈ .range n, u a) * ∑ b ∈ .range n', v b := by
    simp only [Finset.sum_range, Finset.sum_mul_sum, ← Fintype.sum_prod_type']; exact finProdFinEquiv.symm.sum_comp fun c => u c.1 * v c.2
  refine ⟨fun _ => ⟨(h.1 _).1.image2 _ (k.1 _).1, forall_mem_image2.2 fun p i q j => mul_mem_tens ((h.1 _).2 p i) ((k.1 _).2 q j)⟩,
    fun _ _ => (h.2 ..).tens (k.2 ..), fun _ => finite_tens (h.3 _) (k.3 _), pos,
    (h.total.tens k.total (T _ (finite_lt_nat _)) (T' _ (finite_lt_nat _)) pos).map γ (fun ω => ?_) (by simp), fun {c t} lt mem => ?_,
    fun c => m (c / n') * r' (c % n') + r (c / n') * m' (c % n'), fun c => m (c / n') * m' (c % n'), ?_, ?_, fun c lt => ?_⟩
  · rw [e, ones]
    exact subset_span.trans' (tens_mono le_rfl (tens_mono (iUnion₂_subset fun c m => tens_mono (subset_iUnion₂_of_subset _ (split m).1 le_rfl)
      (subset_iUnion₂_of_subset _ (split m).2 le_rfl)) le_rfl))
  · obtain ⟨i, j⟩ := split lt
    obtain ⟨p, mp, q, mq, rfl⟩ := mem_tens.1 mem
    have R (ω) : IsRow x (block x {x p} (g ω (c / n')) (M ω)) := image_singleton ▸ (IsRow.image (finite_singleton p)).tens ((h.2 ..).tens (.image (h.3 ω)))
    have R' (ω) : IsRow x (block x {x q} (g' ω (c % n')) (M' ω)) := image_singleton ▸ (IsRow.image (finite_singleton q)).tens ((k.2 ..).tens (.image (k.3 ω)))
    have u := (part h fun ω => subset_iUnion₂_of_subset _ i le_rfl).tens (k.kept j mq) (U _) R' pos
    have v := (h.kept i mp).tens (part k fun ω => subset_iUnion₂_of_subset _ j le_rfl) R (U' _) pos
    simp only [empty_tens, tens_empty, empty_union, union_empty] at u v
    simpa only [mul_zero, zero_mul, add_zero, ones] using (((h.kept i mp).tens (k.kept j mq) R R' pos).trans (u.union v)).map γ
      (A' := fun ω => block x {x (ev p * od q)} (tens (g ω (c / n')) (g' ω (c % n'))) (tens (M ω) (M' ω)))
      (fun _ => subset_span.trans' (by rw [e, tens_eq {x p}, image2_singleton, map_mul, map_ev, map_oddEmbedding])) fun _ => (e _ _ _ _ _ _).le
  · rw [Finset.sum_add_distrib, sum, sum]; simp only [mem_Icc] at sr sm sr' sm'; constructor <;> nlinarith
  · rw [sum]; simp only [mem_Icc] at sm sm'; constructor <;> nlinarith
  obtain ⟨i, j⟩ := split lt
  have eq := Nat.mod_add_div' c n'
  dsimp only
  generalize c / n' = a, c % n' = b at i j eq
  have later (ω) : (γ • ·) '' (tens (block x 1 (⋃ a' ∈ Ioo a n, g ω a') (M ω)) (block x 1 (g' ω b) (M' ω)) ∪ tens (block x 1 (g ω a) (M ω)) (block x 1 (⋃ b' ∈ Ioo b n', g' ω b') (M' ω))) ⊆
      block x 1 (⋃ c' ∈ Ioo c (n * n'), tens (g ω (c' / n')) (g' ω (c' % n'))) (tens (M ω) (M' ω)) := by
    rw [image_union, e, e, ones]
    refine union_subset (tens_mono le_rfl (tens_mono (tens_subset.2 fun u p v q => ?_) le_rfl)) (tens_mono le_rfl (tens_mono (tens_subset.2 fun u p v q => ?_) le_rfl))
    · obtain ⟨a', m, p⟩ := mem_iUnion₂.1 p
      exact mem_iUnion₂.2 ⟨_, ⟨by nlinarith [m.1], (index m.2 j).1⟩, by simpa only [index m.2 j] using mul_mem_tens p q⟩
    · obtain ⟨b', m, q⟩ := mem_iUnion₂.1 q
      exact mem_iUnion₂.2 ⟨_, ⟨by linarith [m.1], (index i m.2).1⟩, by simpa only [index i m.2] using mul_mem_tens p q⟩
  refine ⟨?_, ((step a i).2.tens (step' b j).2 (U a) (U' b) pos).map γ (fun _ => by rw [e, ones]; exact subset_span) later⟩
  have u := ((step a i).1.tens (step' b j).2 (E a) (U' b) pos).right
    ((h.keeps i).tens (part k fun _ => biUnion_subset_biUnion_left Ioo_subset_Iio_self) (E a) (T' _ (finite_Ioo ..)) pos)
  have v := (((step a i).2.tens (step' b j).1 (U a) (E' b) pos).mono (fun _ => le_rfl) fun _ => (union_comm ..).le).right
    ((part h fun _ => biUnion_subset_biUnion_left Ioo_subset_Iio_self).tens (k.keeps j) (T _ (finite_Ioo ..)) (E' b) pos)
  simp only [mul_zero, zero_mul, add_zero, tens_empty, empty_tens, union_empty, empty_union] at u v
  exact all i j later (v.mono (fun _ => le_rfl) fun _ => (union_comm ..).le) u

end GradedSmallSetSystem

end FormsAsCovers.Summit.Diagonal.Layers
