import Gln.GaussianModel.AllRanks.Volume.FiniteOperatorSets
import Gln.GaussianModel.AllRanks.Volume.SystemIntersection

noncomputable section

namespace Grand.Volume

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Variety MulOpposite _root_.Grand.Count Filter Topology
open QuaternionForms
open Submodule (span subset_span)
open scoped Pointwise

variable {Ω : Lin}

def ofMap : Ω.Map Unit Unit →+* Op Ω where
  toFun f := ⟨AddMonoidHom.mk' (fun a => f (fun _ => a) ()) fun a b => congrFun (map_add f (fun _ => a) fun _ => b) (), f.graph, fun _ _ => Lin.Map.rel_graph⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem ofMap_apply (f : Ω.Map Unit Unit) (a) : ofMap f a = f (fun _ => a) () := rfl

@[simp] theorem graph_ofMap (f : Ω.Map Unit Unit) : (ofMap f).graph = f.graph :=
  Lin.Sub.rel_ext fun _ _ => by rw [Op.rel_graph, Lin.Map.rel_graph, unit_fun_eq]; rfl

theorem ofMap_surjective : Function.Surjective (ofMap (Ω := Ω)) := fun x =>
  ⟨_, Op.graph_inj.1 ((graph_ofMap _).trans (Lin.Map.graph_ofGraph x.graph Op.graph_fst Op.graph_inr))⟩

variable [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] {X : Sys Ω} {S T : Finset (Op Ω)} {ε Λ : ℝ}

local notation "K" => Op k.lin
local notation "ι" => emb (Op k.lin) (Op Ω)

theorem Rep.of_spans {β : Type} [Fintype β] {g : β → Ω.Map Unit Unit} (h : Lower.Spans k X g) : Rep k X (.image (fun b => ofMap (g b)) .univ) := by
  obtain ⟨f, p, e, e', c, n, rfl, sum, h⟩ := h
  have const {f : Ω.Map Unit Unit} (h : k f.graph) : ∃ a, ι a = ofMap f := (const_iff k).1 (by simpa)
  obtain ⟨q, r⟩ := const c
  refine ⟨ofMap f, q, fun z => n (top_unique fun v _ => ?_), by convert realises_ker k (ofMap f); ext; simp [unit_fun_eq],
    by simpa [Sep, r, Op.apart_iff] using fun b => (h b).1, le_antisymm (finsetSpan_le.2 ?_) (finsetSpan_le.2 ?_)⟩
  · simpa [z, unit_fun_eq] using congrArg (· (v ())) r.symm
  · simp only [Finset.mem_singleton, forall_eq, sum, map_sum, map_mul]
    refine sum_mem fun b _ => ?_
    obtain ⟨a, s⟩ := const (h b).2.1
    exact s ▸ Submodule.smul_mem _ (op a) (subset_span (Finset.mul_mem_mul (by simp) (by simp [r])))
  · refine Finset.forall_mem_image₂.2 (Finset.forall_mem_image.2 fun b _ _ m => (mem_finsetSpan_singleton k).2 ((const (h b).2.2.1).imp fun a s => ?_))
    rw [Finset.mem_singleton.1 m, r, s, ← map_mul, ← map_mul, (h b).2.2.2]

variable (k) in
theorem exists_sys (S : Finset (Op Ω)) : ∃ X, Rep k X S := by
  choose g e using ofMap_surjective (Ω := Ω)
  have := (Finset.insert_nonempty 0 S).to_subtype
  exact (Lower.exists_spans (Exact.rich k) fun s : ↥(insert 0 S) => g s).imp fun X h => (Rep.of_spans h).congr (by simp [e, sp, -Finset.coe_image, -Finset.attach_insert])

theorem corank_mul_const {p : K} (a : Sep (S ∪ T) {ι p}) : corank K (S * {ι p}) (sp K (T * {ι p})) ≤ ‖p‖ * corank K S (sp K T) := by
  obtain ⟨g, u, v⟩ := a.exists_halves
  have e U (l : U ⊆ S ∪ T) : (↑(U * {ι p}) : Set (Op Ω)) = DistribSMul.toAddMonoidHom _ g⁻¹ '' tens U {ι p} := by
    rw [tens_eq, Set.image_image2, Finset.coe_mul, Finset.coe_singleton]
    exact Set.image2_congr fun s m t n => by simp [← u s (l m), ← v t (by simpa)]
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg (norm_nonneg p) corank_nonneg) ?_
  rw [sp, sp, e S (by simp), e T (by simp), ENNReal.ofReal_mul (by simp), corank, ENNReal.ofReal_toReal Rk_finsetSpan_ne_top]
  refine (Rk_image_le (MulSemiringAction.toRingHom 𝔖 K g⁻¹) _ (by simp) _ fun _ => map_mem_span (MulSemiringAction.toRingHom 𝔖 K g⁻¹) _ (by simp)).trans
    (Rk_tens_le (Z := ⊥) (fun x m v n => ev_mul_mem (fun s m => subset_span (mul_mem_tens m n)) m) (by simp) ?_)
  obtain ⟨w, r⟩ := OpField.regular p
  rw [← rank_quasi_mul r]
  exact Rk_span_le_norm (by simp [← map_mul, ← mul_assoc, r])

theorem Rep.exists_part (h : Rep k X S) (o : tail K 1 S = 1) (V) (e : 0 < ε) : ∃ Y T, Rep k Y T ∧ Y.IsSub k X ∧ sp K T ≤ sp K S ⊓ V ∧
    Y.rank / X.rank = tail K 1 T ∧ (X.size - Y.size) / X.rank ≤ corank K S V + 2 * ε := by
  obtain ⟨_, le, ⟨T, rfl⟩, near⟩ := Rk.exists_fg_near (X := sp K S ⊓ V) (Y := ⊥) (ne_top_of_le_ne_top Rk_finsetSpan_ne_top (Rk.mono_left inf_le_left))
    (ENNReal.ofReal_pos.2 e).ne'
  replace near : corank K S (sp K T) ≤ corank K S V + ε := ENNReal.toReal_le_of_le_ofReal (add_nonneg corank_nonneg e.le) <| by
    grw [ENNReal.ofReal_add corank_nonneg e.le, ← near, Rk.triangle _ (sp K S ⊓ V)]; simp [corank]
  obtain ⟨z, p, ⟨n, r, a, span⟩, b⟩ := h.fresh T
  rw [← norm_pos_iff] at n
  obtain ⟨c, small, m⟩ := Variety.exists_of_Rk_lt (x := z) (Y := sp K (T * {ι p})) (r := ‖p‖ * (corank K S V + 2 * ε)) <| by
    rw [← Finset.coe_singleton, ← sp, span, ENNReal.lt_ofReal_iff_toReal_lt Rk_finsetSpan_ne_top]
    exact (corank_mul_const (sep_union.2 ⟨a, b⟩)).trans_lt (by gcongr; linarith)
  obtain ⟨d, dvd, mem, gen⟩ : ∃ d, d ∣ 1 - c ∧ z * ι d ∈ sp K (T * {ι p}) ∧ sp K (T * {ι p}) ≤ sp K {z * ι d} := by
    choose f e using fun t : ↥(T * {ι p}) => (mem_finsetSpan_singleton k).1 (span.ge (hull_mul_le_of_sep (le.trans inf_le_left) b a (subset_span t.2)))
    obtain ⟨d, i⟩ := exists_eq_img (Submodule.fg_span (R := (K)ᵐᵒᵖ) ((Set.finite_range f).insert (1 - c)))
    refine ⟨d, mem_img.1 (i ▸ subset_span (by simp)), ?_, finsetSpan_le.2 fun t m => ?_⟩
    · exact Submodule.span_induction (p := fun d _ => z * ι d ∈ _) (by rintro _ (rfl | ⟨t, rfl⟩); exacts [by simpa [mul_sub] using m, e t ▸ subset_span t.2])
        (by simp) (fun _ _ _ _ h k => by simpa [mul_add] using add_mem h k) (fun a _ _ h => by simpa [mul_assoc] using Submodule.smul_mem _ a h) (i.ge (self_mem_img d))
    · obtain ⟨a, v⟩ := mem_img.1 (i.le (subset_span (.inr ⟨⟨t, m⟩, rfl⟩)))
      exact (mem_finsetSpan_singleton k).2 ⟨a, by rw [mul_assoc, ← map_mul, ← v, e]⟩
  have eq := gen.antisymm' (finsetSpan_le.2 (by simpa using mem))
  have rank {X z S} (r : Realises k X z) (a : Sep S {ι p}) (e : sp K {z} = sp K (S * {ι p})) : X.rank = ‖p‖ * tail K 1 S := by
    rw [r.rank, ← tail_mul_const one_pos a, ← (tail_mono e.le).antisymm (tail_mono e.ge), tail_one_eq (z := z) (subset_span (by simp)) (by simp)]
  have big := rank r a span
  rw [o, mul_one] at big
  obtain ⟨x, s, rfl, ker⟩ := r
  have real : Realises k (sys (ι (s * d)).range x.ker) (z * ι d) := ⟨x, _, rfl, by ext v; simpa using SetLike.ext_iff.1 ker fun _ => ι d (v ())⟩
  refine ⟨_, T, ⟨_, p, norm_pos_iff.1 n, real, b, eq⟩, Sys.isSub_sys (const_range k _) (by simp [Op.range_mul_le]) _, le, by rw [big, rank real b eq, mul_div_cancel_left₀ _ n.ne'], ?_⟩
  obtain ⟨w, v⟩ := dvd
  simp only [big, div_le_iff₀' n, Sys.size_sys, Op.rk_range, OpHom.rank_map]
  linarith [rank_sylvester s d, v ▸ rank_mul_le_left d w, norm_sub_norm_le 1 c, norm_one (α := K)]

variable {I : Type} {φ : Scaling k} {H : Count.Sizes k} {𝒰 : Ultrafilter I} {d : ℕ} (𝓢 : Stable φ H 𝒰 d) {X Y : I → Sys Ω} {M Z : I → Finset (Op Ω)} {κ : I → ℝ}

variable (k 𝒰) in
def share (M : I → Finset (Op Ω)) : ℝ := limUnder (𝒰 : Filter I) fun n => tail K 1 (M n)

variable (k 𝒰) in
theorem tendsto_share (M : I → Finset (Op Ω)) : Tendsto (fun n => tail K 1 (M n)) 𝒰 (𝓝 (share k 𝒰 M)) :=
  tendsto_limUnder_of_mem (.of_forall fun _ => ⟨tail_nonneg, tail_le_one⟩)

theorem share_eq_one (o : ∀ n, tail K 1 (M n) = 1) : share k 𝒰 M = 1 := tendsto_nhds_unique (tendsto_share k 𝒰 M) (by simp [o])

theorem tail_one_mul (o : 1 ∈ T) (S : Finset (Op Ω)) : tail K 1 (S * T) = tail K 1 S :=
  have ⟨_, m, d⟩ := exists_sample («K» := K) S.finite_toSet
  (tail_one_eq (finsetSpan_mono (S.subset_mul_left o) m) (Finset.forall_mem_image₂.2 fun s m _ _ => (d s m).mul_right _)).trans (tail_one_eq m d).symm

theorem systems_of_share (h : ∀ n, Rep k (X n) (M n)) (z : share k 𝒰 M ≠ 0) : Systems k 𝒰 X := ((tendsto_share k 𝒰 M).eventually_ne z).mono fun n e => by
  by_contra o
  exact e (tail_nonneg.antisymm' ((tail_le_norm (y := 0) fun s m => zero_dvd_iff.2 (by_contra fun z => o ((h n).over m z))).trans norm_zero.le))

theorem tendsto_tail_mul (h : ∀ n, Rep k (X n) (M n)) (r : ∀ n, Rep k (Y n) (Z n)) (o : ∀ n, 1 ∈ Z n) (a : Apt M Z) (z : ∀ n, 0 < κ n)
    (b : Systems k 𝒰 X → 𝓢.IsBase Y κ X) (p : 0 < Λ) : Tendsto (fun n => tail K (Λ * κ n) (M n * Z n)) 𝒰 (𝓝 (share k 𝒰 M * (𝓢.hull X Λ / Λ))) := by
  by_cases e : share k 𝒰 M = 0
  · rw [e, zero_mul]
    refine squeeze_zero (by simp) (fun n => ?_) (e ▸ tendsto_share k 𝒰 M)
    obtain ⟨_, m, d⟩ := exists_sample («K» := K) (M n * Z n).finite_toSet
    rw [← tail_one_mul (o n) (M n), tail_one_eq m d]; exact tail_le_norm d
  refine ((tendsto_share k 𝒰 M).mul (((b (systems_of_share h e)).tendsto p.le).div_const Λ)).congr fun n => ?_
  rw [((h n).mul (r n) (a.1 n)).tail_eq (mul_pos p (z n)), tail_one_mul (o n), mul_comm (X n), div_div, mul_comm Λ]

theorem exists_base_rep {α : Type} [Countable α] (X : α → I → Sys Ω) (M : α → I → Finset (Op Ω)) : ∃ (Y : I → Sys Ω) (κ : I → ℝ) (Z : I → Finset (Op Ω)),
    (∀ n, Rep k (Y n) (Z n)) ∧ (∀ n, 1 ∈ Z n) ∧ (∀ a, Apt (M a) Z) ∧ (∀ n, 0 < κ n) ∧ H.Negligible 𝒰 Y ∧ ∀ a, Systems k 𝒰 (X a) → 𝓢.IsBase Y κ (X a) := by
  obtain ⟨Y, κ, b, rank⟩ := 𝓢.exists_base_inv (N := fun a : Option {a // Systems k 𝒰 (X a)} => a.elim 1 (X ·)) (Option.rec .one (·.2))
  have key n : ∃ Z, Rep k (Y n) Z ∧ 1 ∈ Z ∧ ∀ a, Sep (M a n) Z := by
    obtain ⟨Z, r, o⟩ := exists_rep_of_rank (rank n).1 (rank n).2.choose_spec
    obtain ⟨g, h⟩ := exists_apart_copy ((↑) : Z → Op Ω) fun s : Σ a, M a n => s.2.1
    exact ⟨_, r.copy g, Finset.mem_smul_finset.2 ⟨1, o, smul_one g⟩, fun a s m => Finset.forall_mem_image.2 fun t n => (h.apply ⟨t, n⟩).symm.apply ⟨a, s, m⟩⟩
  choose Z r o a using key
  exact ⟨Y, κ, Z, r, o, fun _ => ⟨(a · _)⟩, (b none).pos, (b none).negligible, fun a s => b (some ⟨a, s⟩)⟩

@[irreducible] def stableTail (M : I → Finset (Op Ω)) (Λ : ℝ) : ℝ := share k 𝒰 M * (𝓢.hull (fun n => (exists_sys k (M n)).choose) Λ / Λ)

theorem stableTail_eq (h : ∀ n, Rep k (X n) (M n)) (p : 0 < Λ) : stableTail 𝓢 M Λ = share k 𝒰 M * (𝓢.hull X Λ / Λ) := by
  obtain ⟨Y, κ, Z, r, o, a, z, -, b⟩ := exists_base_rep 𝓢 ![X, fun n => (exists_sys k (M n)).choose] fun _ => M
  unfold stableTail
  exact tendsto_nhds_unique (tendsto_tail_mul 𝓢 (fun n => (exists_sys k (M n)).choose_spec) r o (a 0) z (b 1) p) (tendsto_tail_mul 𝓢 h r o (a 0) z (b 0) p)

theorem stableTail_small (M) (p : 0 < Λ) (e : 0 < ε) : ∃ δ > 0, ∀ Y Z, (∀ n, Rep k (Y n) (Z n)) → 1 ≤ Z → H.Within 𝒰 Y 1 δ →
    ∀ g : I → 𝔖, Apt M (g • Z) → stableTail 𝓢 (M * g • Z) Λ ≤ stableTail 𝓢 M Λ + ε := by
  choose X h using fun n => exists_sys k (M n)
  suffices ∃ δ > 0, ∀ Y, H.Within 𝒰 Y 1 δ → share k 𝒰 M * (𝓢.hull (Y * X) Λ / Λ) ≤ share k 𝒰 M * (𝓢.hull X Λ / Λ) + ε from
    this.imp fun δ => .imp_right fun l Y Z r o w g a => by
      rw [stableTail_eq 𝓢 h p, stableTail_eq 𝓢 (X := X * Y) (M := M * g • Z) (fun n => (h n).mul ((r n).copy _) (a.1 n)) p, mul_comm X]
      simpa only [share, Pi.mul_apply, tail_one_mul (Finset.one_subset.1 (one_le_copy o g _))] using l Y w
  by_cases z : share k 𝒰 M = 0
  · exact ⟨1, by simp [z, e.le]⟩
  refine (𝓢.small (systems_of_share h z) p.le (mul_pos e p)).imp fun δ => .imp_right fun l Y w => ?_
  have := ge_of_tendsto' (tendsto_share k 𝒰 M) fun _ => tail_nonneg
  grw [l Y w, add_div, mul_add, mul_div_cancel_right₀ _ p.ne', mul_le_of_le_one_left e.le (le_of_tendsto' (tendsto_share k 𝒰 M) fun _ => tail_le_one)]

variable [Unbounded (𝒰 : Filter I)]

def counter : Counter K (Op Ω) 𝒰 where
  tail := stableTail 𝓢
  Bounded M := (∀ n, tail K 1 (M n) = 1) ∧ ∃ X, H.Bounded 𝒰 X ∧ ∀ n, Rep k (X n) (M n)
  tight := fun {M} ⟨o, X, ⟨s, w⟩, h⟩ => by
    obtain ⟨C, c, l⟩ := 𝓢.tail
    have := (w 1 one_pos).nonneg zero_le_one
    have t : 0 < 2 * C * s + 1 := by positivity
    have p : 0 < 3 * C * (2 * C * s + 1) ^ d := by positivity
    refine ⟨_, p, ?_⟩
    rw [stableTail_eq 𝓢 h p, share_eq_one o, one_mul, div_lt_one p]
    grw [l _ _ _ _ t p.le (w _ t)]
    field_simp; nlinarith
  bases {s} c := by
    have := c.to_subtype
    have (M : s) : ∃ X : I → Sys Ω, (∀ n, Rep k (X n) (M.1 n)) ∧ ((∃ X, H.Bounded 𝒰 X ∧ ∀ n, Rep k (X n) (M.1 n)) → H.Bounded 𝒰 X) := by
      choose X h using fun n => exists_sys k (M.1 n)
      by_cases e : ∃ X, H.Bounded 𝒰 X ∧ ∀ n, Rep k (X n) (M.1 n)
      exacts [e.imp fun _ h => ⟨h.2, fun _ => h.1⟩, ⟨X, h, (absurd · e)⟩]
    choose X h bounded using this
    obtain ⟨Y, κ, Z, r, o, a, z, neg, b⟩ := exists_base_rep 𝓢 X (↑)
    have one : 1 ≤ Z := fun n => Finset.one_subset.2 (o n)
    refine ⟨Z, κ, one, fun g M a Λ p => le_of_forall_pos_le_add fun ε e => let ⟨δ, q, l⟩ := stableTail_small 𝓢 M p e; l Y Z r one (neg δ q) g a,
      Subtype.forall'.2 fun M => ⟨⟨z, a M, fun p => stableTail_eq 𝓢 (h M) p ▸ tendsto_tail_mul 𝓢 (h M) r o (a M) z (b M) p⟩, ?_⟩⟩
    rintro ⟨u, w⟩ V c t
    replace w := bounded M w
    obtain ⟨η, e, null⟩ := exists_null 𝒰
    have rep n := mul_comm (X M n) _ ▸ (h M n).mul (r n) ((a M).1 n)
    have mem n := (tail_one_mul (o n) _).trans (u n)
    choose X' T rep' sub le rank size using fun n => (rep n).exists_part (mem n) (V n) (mul_pos (e n) (z n))
    replace t := t.add (null.const_mul 2)
    replace size n : ((Y n * X M n).size - (X' n).size) / (Y n * X M n).rank / κ n ≤ corank K (M.1 n * Z n) (V n) / κ n + 2 * η n := by
      have := z n; grw [size n]; field_simp; rfl
    have lim := tendsto_limUnder_of_mem ((t.eventually_le_const (lt_add_one _)).mono fun n l => ⟨div_nonneg (div_nonneg
      ((sub_nonneg.2 (sub n).rank_le).trans (sub n).rank_sub_le) (Sys.rank_nonneg _)) (z n).le, (size n).trans l⟩)
    refine ⟨T, le, fun Λ p => ?_⟩
    rw [stableTail_eq 𝓢 (h M) p, stableTail_eq 𝓢 rep' p, share_eq_one u]
    grw [(b M w.systems).le w (.of_forall sub) (by simpa only [rank] using tendsto_share k 𝒰 T) lim p.le, le_of_tendsto_of_tendsto' lim t size]
    exact le_of_eq (by ring)

theorem tail_eq (h : ∀ n, Rep k (X n) (M n)) (o : 1 ≤ M) (p : 0 < Λ) : Λ * (counter 𝓢).tail M Λ = 𝓢.hull X Λ := by
  simp [counter, stableTail_eq 𝓢 h p, share_eq_one (k := k) fun n => tail_one (Finset.one_subset.1 (o n)), mul_div_cancel₀ _ p.ne']

theorem exists_base {α : Type} [Countable α] (M : α → I → Finset (Op Ω)) : ∃ (Y : I → Sys Ω) (κ : I → ℝ) (Z : I → Finset (Op Ω)),
    (∀ n, Rep k (Y n) (Z n)) ∧ 1 ≤ Z ∧ H.Negligible 𝒰 Y ∧ ∀ a, Reads K 𝒰 (counter 𝓢).tail Z κ (M a) := by
  choose X h using fun a n => exists_sys k (M a n)
  obtain ⟨Y, κ, Z, r, o, a, z, neg, b⟩ := exists_base_rep 𝓢 X M
  exact ⟨Y, κ, Z, r, fun n => Finset.one_subset.2 (o n), neg, fun i =>
    ⟨z, a i, fun p => by simpa only [counter, stableTail_eq 𝓢 (h i) p] using tendsto_tail_mul 𝓢 (h i) r o (a i) z (b i) p⟩⟩

theorem tendsto_small {J : Type*} {l : Filter J} {Y : J → I → Sys Ω} {Z : J → I → Finset (Op Ω)} (r : ∀ j n, Rep k (Y j n) (Z j n)) (o : ∀ j, 1 ≤ Z j)
    (w : ∀ δ > 0, ∀ᶠ j in l, H.Within 𝒰 (Y j) 1 δ) : Tendsto Z l (counter 𝓢).small :=
  (Counter.tendsto_small _).2 ⟨.of_forall o, fun M _ p _ e => let ⟨δ, q, h⟩ := stableTail_small 𝓢 M p e; (w δ q).mono fun j => h _ _ (r j) (o j)⟩

end Grand.Volume
