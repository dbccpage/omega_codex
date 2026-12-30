import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.LatticeWords
import Gln.GaussianModel.Ramanujan.Field.Spaces.Rank

noncomputable section

namespace FormsAsCovers.Summit.Far

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Set Filter Topology Function
open GaussianFoundations.TestsBoundedBy (even odd)
open scoped ENNReal

variable {K Ψ R N : Type} [OpField K] [OpField Ψ] [Consts K Ψ] [Ring R] [AddCommGroup N] [Module R N] {φ : Ψ →+* Module.End R N} {G : Gauge R}
  {Y Y' Z Z' : Submodule R N} {A : Subring Ψ} {x : Ψ} {S : Set Site} {B : Degrees K Ψ}

namespace IsFull

variable (h : IsFull K φ ∅ Z) (fin : G Z ⊥ ≠ ∞)
include h

theorem mem (a : K) {v} : v ∈ Z → φ (emb K Ψ a) v ∈ Z := h a (by simpa using Nominal.lies a) v

include fin

theorem rank_const (a : K) : G.real (Z.map (φ (emb K Ψ a))) ⊥ = G.real Z ⊥ * ‖a‖ := by
  have le (a) : Z.map (φ (emb K Ψ a)) ≤ Z := Submodule.map_le_iff_le_comap.2 fun _ => h.mem a
  have ne (a) : G (Z.map (φ (emb K Ψ a))) ⊥ ≠ ∞ := ne_top_of_le_ne_top fin (G.mono_left (le a))
  have mul (a b : K) : Z.map (φ (emb K Ψ (a * b))) = (Z.map (φ (emb K Ψ b))).map (φ (emb K Ψ a)) := by rw [map_mul, map_mul, ← Submodule.map_comp]; rfl
  have app {a b c : K} (e : a * b = c) (v) : φ (emb K Ψ a) (φ (emb K Ψ b) v) = φ (emb K Ψ c) v := by simp [← e]
  refine (RamanujanBound.rank_unique (r := fun a => G.real (Z.map (φ (emb K Ψ a))) ⊥) (fun a b => ENNReal.toReal_mono (ne _) ?_)
    (fun a b => ENNReal.toReal_mono (ne _) ?_) (fun {e f} a b c d => ?_) a).trans (by simp [Module.End.one_eq_id])
  · grw [mul, le b]
  · rw [mul, G.map_left]; exact G.anti_right bot_le
  have sup : Z.map (φ (emb K Ψ (e + f))) = Z.map (φ (emb K Ψ e)) ⊔ Z.map (φ (emb K Ψ f)) := by
    refine le_antisymm (by simpa using Submodule.map_add_le Z _ _) (sup_le ?_ ?_) <;> rintro _ ⟨v, m, rfl⟩
    exacts [⟨_, h.mem e m, app (by rw [add_mul, a, d, add_zero]) v⟩, ⟨_, h.mem f m, app (by rw [add_mul, b, c, zero_add]) v⟩]
  have inf : Z.map (φ (emb K Ψ e)) ⊓ Z.map (φ (emb K Ψ f)) = ⊥ := eq_bot_iff.2 <| by rintro _ ⟨⟨v, -, rfl⟩, w, -, k⟩; rw [← app a, ← k, app c]; simp
  rw [Gauge.real, Gauge.real, Gauge.real, ← ENNReal.toReal_add (ne _) (ne _), ← G.sup_add_inf bot_le, inf, sup, G.self, add_zero]

variable [Serves K Ψ]

theorem ker_le (x : Ψ) : G.real (Z ⊓ (φ x).ker) ⊥ ≤ G.real Z ⊥ * (1 - ‖x‖) := by
  obtain ⟨c, l, u⟩ := exists_isUnit_add K x
  grw [← l, ← h.rank_const fin]
  · refine ENNReal.toReal_mono (ne_top_of_le_ne_top fin (by rw [G.map_left]; exact G.anti_right bot_le)) ?_
    rw [← G.map_eq ((Module.End.isUnit_iff _).1 (u.map φ)).1, Submodule.map_bot]
    exact G.mono_left (Submodule.map_le_iff_le_comap.2 fun v m => ⟨v, m.1, by simp [show φ x v = 0 from m.2]⟩)
  · simp

theorem between {U} (l : Z ≤ Y) (k : G Y ⊥ ≠ ∞) (a : Z.map (φ x) ≤ U) (b : U ≤ Y ⊓ (φ x).range) :
    G.real U ⊥ - ‖x‖ * G.real Z ⊥ ∈ Icc 0 (G.real Y Z) := by
  have ne {V} (l : V ≤ Y) (W) : G V W ≠ ∞ := ne_top_of_le_ne_top k (G.mono l bot_le)
  have u := b.trans inf_le_left
  obtain ⟨q, n⟩ := Diagonal.Seeds.exists_ann x
  have lo := ENNReal.toReal_le_add ((G.map_add_ker (φ x) Z).ge.trans (add_le_add_left (G.mono_left a) _)) (ne u _) (ne (inf_le_left.trans l) _)
  have hi : G U ⊥ ≤ G Y Z + G (Z ⊓ (φ q).ker) ⊥ := by
    rw [← G.add_of_le (inf_le_left (b := Z)) bot_le, G.self_inf]
    refine add_le_add (G.mono_left u) (G.mono_left fun v m => ⟨m.2, ?_⟩)
    obtain ⟨w, rfl⟩ := (b m.1).2
    simpa using congr(φ $n.zero w)
  replace hi := ENNReal.toReal_le_add hi (ne le_rfl _) (ne (inf_le_left.trans l) _)
  have i := h.ker_le fin x
  have j := h.ker_le fin q
  rw [← n.norm, add_sub_cancel_left] at j
  simp only [Gauge.real] at *
  constructor <;> linarith

theorem abs_rank_le (k : IsFull K φ ∅ Z') (le : Z' ≤ Z) (a : Z ≤ Y) (b : Z' ≤ Y') (sub : Y' ≤ Y) (ne : G Y ⊥ ≠ ∞) (m : x ∈ subspaceStabilizer₂ φ Y) (n : x ∈ subspaceStabilizer₂ φ Y') :
    |G.real (Y.map (φ x)) Y' - ‖x‖ * G.real Z Z'| ≤ G.real Y Z + G.real Y' Z' := by
  have into : Y.map (φ x) ≤ Y := Submodule.map_le_iff_le_comap.2 m
  have i := h.between fin a ne (Submodule.map_mono a) (le_inf into LinearMap.map_le_range)
  have j := k.between (ne_top_of_le_ne_top fin (G.mono_left le)) (U := Y.map (φ x) ⊓ Y') (x := x) b (ne_top_of_le_ne_top ne (G.mono_left sub))
    (le_inf (Submodule.map_mono (le.trans a)) (Submodule.map_le_iff_le_comap.2 (b.trans n))) (le_inf inf_le_right (inf_le_left.trans LinearMap.map_le_range))
  have e := G.real_add_of_le (inf_le_left (b := Y')) bot_le (ne_top_of_le_ne_top ne (G.mono_left into))
  rw [G.real_self_inf] at e
  rw [← G.real_add_of_le le bot_le fin] at i
  exact abs_le.2 ⟨by linarith [i.1, i.2, j.2], by linarith [i.2, j.1, j.2]⟩

end IsFull

namespace Degrees

abbrev moved (g : 𝔖) (A : Subring Ψ) : Subring Ψ := A.map (MulSemiringAction.toRingHom 𝔖 Ψ g)

theorem even_or_odd (t : Site) : t ∈ range even ∨ t ∈ range odd := by
  obtain ⟨s | s, rfl⟩ := TestsBoundedBy.halves.surjective t
  exacts [.inl ⟨s, rfl⟩, .inr ⟨s, rfl⟩]

theorem IsRing.moved (h : B.IsRing S A) {g : 𝔖} (fix : ∀ t, g (even t) = even t) : B.IsRing (g '' S) (moved g A) := by
  have keep (t) : g (odd t) ∈ range odd := (even_or_odd _).resolve_left fun ⟨s, e⟩ =>
    disjoint_left.1 disjoint_halves ⟨s, g.injective ((fix s).trans e)⟩ ⟨t, rfl⟩
  refine ⟨h.countable.image _, image_subset_iff.2 (h.subset.trans (range_subset_iff.2 keep)), ?_, ?_, fun e p => (h.tame e p).imp fun c k R N _ _ _ G φ Z => ?_⟩
  · rintro _ ⟨x, m, rfl⟩
    exact lies_smul_iff.2 ((h.lies m).mono (union_subset_union (subset_preimage_image ..) (range_subset_iff.2 fun t => ⟨t, (fix t).symm⟩)))
  · rintro k _ ⟨x, m, rfl⟩
    refine ⟨_, h.copy k m, (smul_smul g ..).trans (.trans (congrArg (· • x) (Equiv.ext fun t => ?_)) (mul_smul _ g x))⟩
    obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := even_or_odd t
    · simp [fix]
    · obtain ⟨s, e⟩ := keep t; simp [← e]
  · let ψ := φ.comp (MulSemiringAction.toRingHom 𝔖 Ψ g)
    refine (G.mono_left (times_le.2 ?_)).trans ((k G ψ Z).trans ?_)
    · rintro _ ⟨x, m, rfl⟩ v; exact mem_times (φ := ψ) m
    · gcongr e * G ?_ ⊥
      exact times_le.2 fun x m v => mem_times (φ := φ) (B.copy g m)

theorem exists_copies (c : S.Countable) (sub : S ⊆ range odd) : ∃ g : ℕ → 𝔖, (∀ n t, g n (even t) = even t) ∧ Pairwise (Disjoint on (g · '' S)) := by
  obtain ⟨j, -⟩ := exists_sites_embedding (T := ∅) countable_empty
  choose g _ into using fun n => Grand.Transport.exists_perm_into (O := range fun t => j (n, t)) countable_empty (c.preimage odd.injective)
    fun k => sites_large (by simpa using k.preimage (f := fun t => j (n, t)) fun _ _ e => by simpa using e)
  refine ⟨fun n => TestsBoundedBy.halves.permCongr (.sumCongr 1 (g n)), by simp [even], fun a b ne => disjoint_left.2 ?_⟩
  rintro _ ⟨_, m, rfl⟩ ⟨_, k, e⟩
  obtain ⟨⟨s, rfl⟩, t, rfl⟩ := And.intro (sub m) (sub k)
  obtain ⟨⟨u, x⟩, v, y⟩ := And.intro (into a ⟨s, ⟨m, id⟩, rfl⟩).1 (into b ⟨t, ⟨k, id⟩, rfl⟩).1
  simp [odd, ← x, ← y, ne.symm] at e

theorem IsRing.copies [Serves K Ψ] (h : B.IsRing S A) {g : ℕ → 𝔖} (fix : ∀ n t, g n (even t) = even t) (d : Pairwise (Disjoint on (g · '' S))) (n : ℕ) :
    B.IsRing (⋃ j ≤ n, g j '' S) (⨆ j ≤ n, Degrees.moved (g j) A) := by
  induction n with
  | zero => simpa using h.moved (fix 0)
  | succ n k =>
    rw [Nat.iSup_le_succ, biUnion_le_succ]
    exact k.sup (h.moved (fix _)) (disjoint_iUnion₂_left.2 fun j l => d (by omega))

variable {I : Type*} {R N : I → Type} [∀ i, Ring (R i)] [∀ i, AddCommGroup (N i)] [∀ i, Module (R i) (N i)] {l : Filter I} {G : ∀ i, Gauge (R i)}
  {φ : ∀ i, Ψ →+* Module.End (R i) (N i)} {Z Z' : ∀ i, Submodule (R i) (N i)}

variable (B l G φ Z) in
structure IsDeep : Prop where
  full (i) : IsFull K (φ i) ∅ (Z i)
  bounded : ∃ m : NNReal, ∀ᶠ i in l, G i (Z i) ⊥ ≤ m
  narrow (c) : Tendsto (fun i => G i (times (φ i) (B.sec c) (Z i)) (Z i)) l (𝓝 0)

theorem IsDeep.tendsto (h : B.IsDeep l G φ Z) (t : B.IsTame A) : Tendsto (fun i => G i (word (G i) (φ i) A (Z i)) (Z i)) l (𝓝 0) := by
  obtain ⟨m, bound⟩ := h.bounded
  refine ENNReal.tendsto_nhds_zero.2 fun ε p => ?_
  obtain ⟨δ, z, lt⟩ := ENNReal.exists_nnreal_pos_mul_lt (ENNReal.coe_ne_top (r := m)) p.ne'
  obtain ⟨c, k⟩ := t (1 + δ) (ENNReal.lt_add_right (by simp) (mod_cast z.ne'))
  have lim := (ENNReal.Tendsto.const_mul (a := 1 + δ) (h.narrow c) (.inr (by simp))).add_const (δ * m : ℝ≥0∞)
  filter_upwards [bound, lim.eventually_le_const (by simpa using lt)] with i b small
  refine ENNReal.le_of_add_le_add_right (ne_top_of_le_ne_top (by simp) b) ?_
  grw [(G i).add_of_le le_word bot_le, word, Gauge.closure_left, k, ← small, ← b, ← (G i).add_of_le (le_times (by simpa using B.const c 1)) bot_le]
  exact le_of_eq (by ring)

theorem IsDeep.tendsto_rank [Serves K Ψ] (h : B.IsDeep l G φ Z) (k : B.IsDeep l G φ Z') (le : Z' ≤ Z) (t : B.IsTame A) (m : x ∈ A) :
    Tendsto (fun i => (G i).real ((word (G i) (φ i) A (Z i)).map (φ i x)) (word (G i) (φ i) A (Z' i)) - ‖x‖ * (G i).real (Z i) (Z' i)) l (𝓝 0) := by
  have real := ENNReal.tendsto_toReal ENNReal.zero_ne_top
  obtain ⟨_, bound⟩ := h.bounded
  refine squeeze_zero_norm' ?_ (by simpa using (real.comp (h.tendsto t)).add (real.comp (k.tendsto t)))
  filter_upwards [bound, (h.tendsto t).eventually_ne ENNReal.zero_ne_top] with i b ne
  have fin := ne_top_of_le_ne_top (by simp) b
  refine (h.full i).abs_rank_le fin (k.full i) (le i) le_word le_word (word_mono le_rfl (le i)) ?_ (fun _ => mem_word m) fun _ => mem_word m
  rw [← (G i).add_of_le le_word bot_le]
  finiteness

end Degrees

end FormsAsCovers.Summit.Far
