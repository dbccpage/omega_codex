import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.CyclicThickPoint

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.True.Depths

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Set
open Submodule (span subset_span span_le)

variable {F Q I : Type} [OpField F] [OpField Q] [Consts F Q] [Countable I] {x : F →ₒ Q} {D : Depths x} {U : Ultrafilter I} {δ : ℝ}

variable (D U) in
structure Point where
  J : Site ↪ Site
  φ : poly x →+* UltraPower F U
  y (t : F) : φ ⟨_, y_mem x t⟩ = .diag U (move J t)
  slight : ∀ δ > 0, ∃ γ > 0, ∀ N : Set Q, N.Finite → D.IsSlight γ N → ∃ w, ‖w‖ ≤ δ ∧ ∀ h : poly x, h.1 ∈ N → w ∣ φ h
  sharp : ∀ δ > 0, ∃ γ > 0, ∀ g : poly x, 1 - γ ≤ D.ν γ g → 1 - δ ≤ ‖φ g‖

namespace Generator

variable (G : D.Generator U) {a b : I → Q} {g h : Q} {c : I → F} {Φ Ψ : UltraPower F U}

def Null (w : I → Q) : Prop := ∀ ε > 0, ∀ᶠ i in U, D.Near ‖G.p i‖ ε ε {w i} ∅

def Acts (h : Q) (Φ : UltraPower F U) : Prop := .mk U G.π * Φ = Φ ∧ ∃ c, .mk U c = Φ ∧ G.Null fun i => h * G.v i - G.v i * emb F Q (c i)

theorem exists_dvd (q : 0 < δ) : ∃ ε > 0, ∀ {ι : Type} [Finite ι] (c : ι → I → F),
    (∀ᶠ i in U, D.Near ‖G.p i‖ ε ε (range fun j => G.v i * emb F Q (c j i)) ∅) → ∃ w, ‖w‖ ≤ δ ∧ ∀ j, w ∣ UltraPower.mk U G.π * .mk U (c j) := by
  have q := div_pos q three_pos
  obtain ⟨ε, e, ge⟩ := G.ge _ q
  refine ⟨_, lt_min e q, fun c h => ?_⟩
  let _ : Consts F F := ⟨.id F⟩
  have : Serves F F := ⟨OpField.swaps⟩
  choose w m d using fun i => exists_sample F (finite_range fun j => G.π i * c j i)
  refine ⟨.mk U w, le_of_tendsto (UltraPower.tendsto_rank ..) ?_, fun j => map_mul (UltraPower.mk U) G.π _ ▸ map_dvd _ (pi_dvd_iff.2 fun i => d i _ ⟨j, rfl⟩)⟩
  filter_upwards [h, ge, G.le _ q] with i h ge le
  obtain ⟨⟨u, e⟩, k⟩ : G.π i ∣ w i ∧ G.v i * emb F Q (w i) ∈ span Fᵐᵒᵖ (range fun j => G.v i * emb F Q (c j i)) :=
    @Submodule.span_induction _ _ _ _ Consts.module _ (fun w _ => G.π i ∣ w ∧ G.v i * emb F Q w ∈ span Fᵐᵒᵖ (range fun j => G.v i * emb F Q (c j i)))
      (forall_mem_range.2 fun j => ⟨by simp, subset_span ⟨j, by simp [← mul_assoc, G.right]⟩⟩) (by simp)
      (fun _ _ _ _ a b => ⟨a.1.add b.1, by simpa [mul_add] using add_mem a.2 b.2⟩)
      (fun t _ _ a => ⟨a.1.mul_right _, mem_of_eq_of_mem ((congrArg _ (map_mul ..)).trans (mul_assoc ..).symm) (Submodule.smul_mem _ t a.2)⟩) _ (m i)
  exact le_of_not_gt fun l => ge (((h.subset (singleton_subset_iff.2 k)).source (G.right i) (by rw [e, ← mul_assoc, (G.idem i).2])).mono (min_le_left ..)
    (by linarith [min_le_right ε (δ / 3)]))

variable {G}

omit [Countable I] in
theorem Null.comb (h : G.Null a) (k : G.Null b) {w : I → Q} (m : g ∈ poly x) (c : I → F) (e : ∀ i, w i = g * a i + b i * emb F Q (c i)) : G.Null w := fun ε q =>
  ((h _ (half_pos q)).and (k _ (half_pos q))).mono fun i l => add_halves ε ▸ ((l.1.left m).union l.2).subset
    (singleton_subset_iff.2 (mem_of_eq_of_mem (e i) (Submodule.add_mem _ (subset_span (Or.inl ⟨_, rfl, rfl⟩))
      (Submodule.smul_mem _ (MulOpposite.op (c i)) (subset_span (mem_union_right _ (mem_singleton _)))))))

theorem acts_of (k : G.Null fun i => h * G.v i - G.v i * emb F Q (c i)) : G.Acts h (.mk U G.π * .mk U c) :=
  ⟨by rw [← mul_assoc, ← map_mul, show G.π * G.π = G.π from funext (G.idem · |>.2)], _, map_mul .., by simpa [← mul_assoc, G.right]⟩

theorem acts_y {t : F} (h : ∀ i, Commute (emb F Q t) (G.v i)) : G.Acts (emb F Q t) (.mk U G.π * .diag U t) :=
  acts_of fun _ q => .of_forall fun i => (near_of_rank q.le (by simp [(h i).eq])).mono q.le le_rfl

theorem Acts.add : G.Acts g Φ → G.Acts h Ψ → G.Acts (g + h) (Φ + Ψ)
  | ⟨p, c, e, a⟩, ⟨q, d, f, b⟩ => ⟨by rw [mul_add, p, q], c + d, by simp [e, f], a.comb b (one_mem _) 1 fun i => by simp; noncomm_ring⟩

theorem Acts.mul (m : g ∈ poly x) : G.Acts g Φ → G.Acts h Ψ → G.Acts (g * h) (Φ * Ψ)
  | ⟨p, c, e, a⟩, ⟨_, d, f, b⟩ => ⟨by rw [← mul_assoc, p], c * d, by rw [map_mul, e, f], b.comb a m d fun i => by simp; noncomm_ring⟩

theorem Acts.unique : G.Acts h Φ → G.Acts h Ψ → Φ = Ψ := fun ⟨p, c, e, a⟩ ⟨q, d, f, b⟩ => eq_of_forall_dist_le fun δ z => by
  obtain ⟨ε, z, h⟩ := G.exists_dvd z
  obtain ⟨w, l, h⟩ := h (fun _ : Unit => c - d) (by simpa using b.comb a (w := fun i => G.v i * emb F Q (c i - d i)) (one_mem _) (-1) (fun i => by simp; noncomm_ring) ε z)
  obtain ⟨u, h⟩ := h ()
  rw [map_sub, mul_sub, e, f, p, q] at h
  grw [dist_eq_norm, h, rank_mul_le_left, l]

variable (G)

theorem rank_pos : 0 < ‖UltraPower.mk U G.π‖ := by
  obtain ⟨ε, q, h⟩ := G.ge _ (half_pos G.pos)
  exact (half_pos G.pos).trans_le (ge_of_tendsto (UltraPower.tendsto_rank ..) (h.mono fun i h => le_of_not_ge fun l =>
    h ((near_of_rank (norm_nonneg _) (Rk_span_le_norm (a := G.π i) (by simp [G.right]))).mono q.le (by linarith))))

theorem exists_slight (q : 0 < δ) : ∃ γ > 0, ∀ (J : Site ↪ Site) (N : Set Q), N.Finite → D.IsSlight γ N → Lies (range J)ᶜ G.p →
    ∃ w, ‖w‖ ≤ δ ∧ ∀ h ∈ N, ∀ Φ, G.Acts (move J h) Φ → w ∣ Φ := by
  obtain ⟨ε, q, h⟩ := G.exists_dvd q
  refine ⟨_, half_pos q, fun J N f ⟨sub, s⟩ off => ?_⟩
  let M := {h ∈ N | ∃ Φ, G.Acts (move J h) Φ}
  have : Finite M := f.sep _
  choose Φ p c e null using fun j : M => j.2.2
  refine (h c ?_).imp fun w => .imp_right fun d h m Ψ a =>
    let j : M := ⟨h, m, _, a⟩; (d j).trans (by rw [e j, p j, Acts.unique (h := move J h) (G := G) (Φ := Φ j) ⟨p j, c j, e j, null j⟩ a])
  have all (s : Finset M) : ∀ ε > 0, ∀ᶠ i in U, D.Near ‖G.p i‖ ε ε ((fun j : M => move J j.1 * G.v i - G.v i * emb F Q (c j i)) '' s) ∅ := by
    classical
    refine s.induction (fun ε q => .of_forall fun _ => (near_of_rank q.le (by simp)).mono q.le le_rfl) fun j s _ h ε q => ?_
    exact ((null j _ (half_pos q)).and (h _ (half_pos q))).mono fun i l => by simpa [image_insert_eq] using l.1.union l.2
  refine (all (finite_univ.toFinset) _ (half_pos q)).mono fun i l => add_halves ε ▸ (l.union (A' := (move J · * G.v i) '' N)
    ⟨(half_pos q).le, (half_pos q).le, span _ ((move J · * G.v i) '' N), fun g m =>
      ⟨span_le_poly x (image_subset_iff.2 fun _ k => mul_mem (move_mem x J (sub k)) (G.mem i)) m, ?_⟩, by simp⟩).subset (range_subset_iff.2 fun j =>
      sub_sub_cancel (move J j.1 * G.v i) (G.v i * _) ▸ Submodule.sub_mem _ (subset_span (.inr ⟨j, j.2.1, rfl⟩)) (subset_span (.inl ⟨j, by simp, rfl⟩)))
  grw [D.mono (span_le_poly x (image_subset_iff.2 fun _ k => mul_mem (move_mem x J (sub k)) (G.mem i)) m) (sub_le_self 1 (half_pos q).le), abs_norm]
  obtain ⟨n, t, a, rfl⟩ := Submodule.mem_span_set'.1 m
  refine s J _ (G.idem i).1 (off.apply i) _ (sum_mem fun j _ => ?_)
  obtain ⟨h, m, e⟩ := (a j).2
  exact mem_of_eq_of_mem (by simp [← e, mul_assoc (move J h), ← mul_assoc (emb F Q _), G.left]) (mul_mem_multiples ⟨h, m, rfl⟩ (mul_mem (G.mem i) (y_mem x (t j).unop)))

theorem exists_sharp (q : 0 < δ) : ∃ γ > 0, ∀ {g Φ κ}, g ∈ poly x → 1 - γ ≤ D.ν γ g → G.p ⫫ g → G.Acts g Φ → Φ * κ = 0 → ‖UltraPower.mk U G.π * κ‖ ≤ δ := by
  obtain ⟨ε, q, h⟩ := G.exists_dvd q
  refine ⟨_, half_pos q, fun {g Φ κ} mem big off a e => ?_⟩
  obtain ⟨⟨-, c, rfl, null⟩, κ, rfl⟩ := And.intro a (UltraPower.mk_surjective U κ)
  have small : G.Null fun i => G.v i * emb F Q (c i * κ i) := fun ε q =>
    ((UltraPower.tendsto_rank U (c * κ)).eventually_le_const (u := ε) (by rwa [map_mul, e, norm_zero])).mono fun i l => by
      obtain ⟨w, reg⟩ := OpField.regular (c i * κ i)
      refine (near_of_rank (norm_nonneg _) (Rk_span_le_norm (a := w * (c i * κ i)) ?_)).mono q.le ((rank_quasi_mul reg).trans_le l)
      simp only [smul_eq, MulOpposite.unop_op, mul_assoc (G.v i), ← map_mul, ← mul_assoc _ w, reg, sub_self, zero_mem]
  let P : Submodule Fᵐᵒᵖ Q := ⟨(poly x).toAddSubmonoid, fun _ _ m => mul_mem m (y_mem x _)⟩
  obtain ⟨w, l, d⟩ := h (fun _ : Unit => κ) <| (small.comb null (w := fun i => g * (G.v i * emb F Q (κ i))) (one_mem _) κ
      (fun i => by simp; noncomm_ring) _ (half_pos q)).mono fun i ⟨_, _, Z, a, b⟩ => ⟨q.le, q.le, P ⊓ ideal F (emb F Q (G.p i)) ⊓ Z.comap (lmul F g), fun u m => .intro m.1.1 <| by
    grw [D.cancel _ (ε / 2) (half_pos q).le mem m.1.1 (G.idem i).1 (off.apply i) m.1.2, show 1 - ε + ε / 2 = 1 - ε / 2 by ring, (a (g * u) m.2).2, ← big, abs_norm]; linarith, by
    simp only [Submodule.span_empty, bot_sup_eq, range_const] at b ⊢
    grw [Rk.inf_le_add, Rk.eq_zero ((Submodule.span_singleton_le_iff_mem ..).2 (by exact ⟨(poly x).mul_mem (G.mem i) (y_mem x _), Dvd.dvd.mul_right ⟨_, (G.left i).symm⟩ _⟩)),
      zero_add, ← Rk.map_left,
      Submodule.map_span, image_singleton, ← half_le_self q.le]; exact b⟩
  obtain ⟨u, e⟩ := d ()
  grw [e, rank_mul_le_left, l]

variable [Unbounded (U : Filter I)]

omit [Countable I] in
theorem exists_choice_forall_eventually_of_mono {p : I → F → ℝ → Prop} (mono : ∀ i c ε δ, ε ≤ δ → p i c ε → p i c δ) (h : ∀ ε > 0, ∀ᶠ i in U, ∃ c, p i c ε) :
    ∃ c : I → F, ∀ ε > 0, ∀ᶠ i in U, p i (c i) ε := by
  classical
  obtain ⟨f, top⟩ := Unbounded.out (l := (U : Filter I))
  have (i : I) : ∃ c, ∀ n ≤ f i, (∃ c, p i c (1 / (n + 1))) → p i c (1 / (n + 1)) := by
    by_cases! h : ∀ n ≤ f i, ∀ c, ¬p i c (1 / (n + 1))
    · exact ⟨0, by grind⟩
    obtain ⟨n, l, h⟩ := h
    exact (Nat.findGreatest_spec (P := fun n => ∃ c, p i c (1 / (n + 1))) l h).imp fun c k m l h => mono _ _ _ _ (Nat.one_div_le_one_div (Nat.le_findGreatest l h)) k
  choose c k using this
  exact ⟨c, fun ε q => let ⟨n, l⟩ := exists_nat_one_div_lt q
    ((top.eventually_ge_atTop n).and (h _ (Nat.one_div_pos_of_nat (n := n)))).mono fun i o => mono _ _ _ _ l.le (k i n o.1 o.2)⟩

theorem exists_acts : ∃ J : Site ↪ Site, Lies (range J)ᶜ (G.p, G.π, G.v) ∧ ∀ h ∈ poly x, ∃ Φ, G.Acts (move J h) Φ := by
  obtain ⟨T, -, n, l⟩ := (lies_prod.2 ⟨lies_pi.2 (Nominal.lies <| G.p ·), lies_prod.2 ⟨lies_pi.2 (Nominal.lies <| G.π ·), lies_pi.2 (Nominal.lies <| G.v ·)⟩⟩).exists_countable
  obtain ⟨j, off⟩ := exists_sites_embedding (n.preimage TestsBoundedBy.even.injective)
  let J := (Function.Embedding.sectR 0 Site).trans j
  replace l : Lies (range (J.trans TestsBoundedBy.even))ᶜ _ := l.mono (subset_compl_comm.1 (range_subset_iff.2 fun _ => off _))
  have y (t) : ∃ Φ, G.Acts (moveHom (J.trans TestsBoundedBy.even) (emb F Q t)) Φ := by
    rw [moveHom_apply, ← hom_move]
    exact ⟨_, acts_y fun i => ((emb F Q).apart ((lies_move _ (Nominal.lies t)).apart ((lies_prod.1 (lies_prod.1 l).2).2.apply i) (disjoint_compl_right.mono_left (image_subset_range ..)))).commute⟩
  have mul {g h} (m : g ∈ poly x) : (∃ Φ, G.Acts (moveHom (J.trans TestsBoundedBy.even) g) Φ) → (∃ Φ, G.Acts (moveHom (J.trans TestsBoundedBy.even) h) Φ) →
      ∃ Φ, G.Acts (moveHom (J.trans TestsBoundedBy.even) (g * h)) Φ := fun ⟨_, a⟩ ⟨_, b⟩ => by rw [map_mul]; exact ⟨_, a.mul (move_mem x _ m) b⟩
  refine ⟨_, l, fun h => Subring.closure_induction (p := fun h _ => ∃ Φ, G.Acts (moveHom (J.trans TestsBoundedBy.even) h) Φ) ?_ (by simpa only [map_zero] using y 0)
    (by simpa only [map_one] using y 1) (fun _ _ _ _ ⟨_, a⟩ ⟨_, b⟩ => by rw [map_add]; exact ⟨_, a.add b⟩)
    (fun h _ k => by simpa only [map_neg (emb F Q), map_one, neg_one_mul] using mul (y_mem x _) (y (-1)) k) fun _ _ m _ => mul m⟩
  rintro _ (⟨s, rfl⟩ | ⟨t, rfl⟩); swap; exact y t
  rw [moveHom_apply, ← hom_move, ← move_move']
  obtain ⟨c, h⟩ := exists_choice_forall_eventually_of_mono (U := U) (p := fun i c ε => D.Near ‖G.p i‖ ε ε {x (ev (move J s)) * G.v i - G.v i * emb F Q c} ∅) (fun _ _ _ _ l h => h.mono l l)
    fun ε q => (G.keeps _ _ (half_pos q)).mono fun i h => (h.mono (half_le_self q.le) le_rfl).exists_sub (half_lt_self q)
  exact ⟨_, acts_of h⟩

include G in
theorem nonempty_point : Nonempty (D.Point U) := by
  obtain ⟨J, off, h⟩ := G.exists_acts
  simp only [lies_prod] at off
  choose Φ acts using fun g : poly x => h _ (move_mem x TestsBoundedBy.even g.2)
  let y := (UltraPower.diag U).toRingHom.comp (moveHom J (A := F))
  set π := UltraPower.mk U G.π
  have vis {α : Type} [MulAction 𝔖 α] [Nominal α] (J : Site ↪ Site) (t : α) : Lies (range J) (move J t) := image_univ ▸ lies_move J (Nominal.lies t)
  have ys (t) : G.Acts (move J (emb F Q t)) (π * y t) :=
    hom_move (emb F Q) J t ▸ acts_y fun i => ((emb F Q).apart ((vis J t).apart (off.2.2.apply i) disjoint_compl_right)).commute
  have lπ : Lies (range J)ᶜ π := UltraPower.lies_mk U off.2.1.apply
  obtain ⟨n, big⟩ := exists_nat_gt ‖π‖⁻¹
  have pos : 0 < ‖π‖ := G.rank_pos
  have n0 : (0 : ℝ) < n := (inv_pos.2 pos).trans big
  obtain ⟨q, idem, rank⟩ := exists_idempotent (R := F) (r := (n * ‖π‖)⁻¹) (by positivity) (inv_le_one_of_one_le₀ ((inv_lt_iff_one_lt_mul₀ pos).1 big).le)
  set e := π * y (od q)
  have mul {g h Φ Ψ} (m : g ∈ poly x) (a : G.Acts (move J g) Φ) (b : G.Acts (move J h) Ψ) : G.Acts (move J (g * h)) (Φ * Ψ) :=
    (map_mul (moveHom J) g h).symm.subst (motive := (G.Acts · _)) (a.mul (move_mem x J m) b)
  have comm (g) : Φ g * e = e * Φ g := (mul (move_mem x _ g.2) (acts g) (ys _)).unique <| by
    convert mul (y_mem x _) (ys (od q)) (acts g) using 2; rw [show emb F Q (od q) = od _ from hom_move ..]; exact commute_evenEmbedding_oddEmbedding ..
  replace rank : Fintype.card (Fin n) * ‖e‖ = 1 := by
    rw [(lπ.apart (y := y (od q)) ((UltraPower.diag U).lies_iff.2 (vis J _)) disjoint_compl_left).rank_mul, norm_hom y, norm_hom od, rank, Fintype.card_fin]; field_simp
  obtain ⟨P, full⟩ := Mx.exists_packing (e := e) (Fin n) ((mul (y_mem x _) (ys _) (ys _)).unique (by rw [← map_mul, ← map_mul, idem]; exact ys _)) rank.le
  let J' := TestsBoundedBy.even.trans J
  have sub : (range J)ᶜ ⊆ (range J')ᶜ := compl_subset_compl.2 (range_comp_subset_range _ J)
  have odd : range (TestsBoundedBy.odd.trans J) ⊆ (range J')ᶜ := by
    rintro _ ⟨s, rfl⟩ ⟨t, e⟩; exact disjoint_halves.ne_of_mem ⟨t, rfl⟩ ⟨s, rfl⟩ (J.injective e)
  obtain ⟨g, fix, l⟩ := Companion.Blocks.exists_move (x := e) ((lying _ _).mul_mem (lπ.mono sub) ((UltraPower.diag U).lies_iff.2
    (by simpa only [← move_move'] using! (vis _ q).mono odd))) (fun h => not_countable_univ (preimage_range (TestsBoundedBy.odd.trans J) ▸ (h.mono odd).preimage
      (TestsBoundedBy.odd.trans J).injective)) (P.inj, P.proj)
  obtain ⟨u, w, ⟨lu, lw⟩, orth, ue, ew, full⟩ : ∃ u w : Fin n → UltraPower F U, (Lies (range J')ᶜ u ∧ Lies (range J')ᶜ w) ∧ (∀ i j, w i * u j = if i = j then e else 0) ∧
      (∀ i, u i * e = u i) ∧ (∀ i, e * w i = w i) ∧ ∑ i, u i * w i = 1 := by
    refine ⟨g • P.inj, g • P.proj, lies_prod.1 l, ?_⟩
    simp only [Pi.smul_apply, ← smul_mul', ← Finset.smul_sum, show ∑ i, P.inj i * P.proj i = 1 from full rank, smul_one, and_true]
    refine ⟨fun i j => by split_ifs with h; simp [h, P.proj_inj, fix]; simp [P.proj_inj_of_ne h], fun i => ?_, fun i => ?_⟩
    · simpa only [smul_mul', fix] using congrArg (g • ·) (P.inj_mul i)
    · simpa only [smul_mul', fix] using congrArg (g • ·) (P.mul_proj i)
  have πe : π * e = e := (ys _).1
  have eπ : e * π = e := by simpa using (mul (y_mem x _) (ys (od q)) (ys 1)).unique (by rw [map_one, mul_one]; exact ys _)
  have const (t) : ∑ i, u i * Φ ⟨_, y_mem x t⟩ * w i = .diag U (move J' t) := by
    rw [(acts _).unique (hom_move (emb F Q) _ t ▸ ys _), show y (move TestsBoundedBy.even t) = .diag U (move J' t) from congrArg (UltraPower.diag U) (move_move' TestsBoundedBy.even J t)]
    conv_rhs => rw [← one_mul (UltraPower.diag U _), ← full, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, ← ue, mul_assoc _ e, eπ, ((UltraPower.diag U).apart ((vis J' t).apart (lw.apply i) disjoint_compl_right)).commute.right_comm]
  have row (g j) : w j * ∑ i, u i * Φ g * w i = Φ g * w j := by
    simp only [Finset.mul_sum, ← mul_assoc, orth, ite_mul, zero_mul, Fintype.sum_ite_eq]; rw [← comm, mul_assoc, ew]
  refine ⟨J', .mk' ⟨⟨fun g => ∑ i, u i * Φ g * w i, by simpa [← moveHom_apply] using! const 1⟩, fun g h => ?_⟩ fun g h => ?_, const, fun δ z => ?_, fun δ z => ?_⟩
  · simp only [Finset.sum_mul, mul_assoc _ (w _), row]
    simp only [← (mul (move_mem x _ g.2) (acts g) (acts h)).unique (by simpa only [← moveHom_apply, ← map_mul] using! acts (g * h)), mul_assoc]
  · simp [← ((acts g).add (acts h)).unique (by simpa only [← moveHom_apply, ← map_add] using! acts (g + h)), mul_add, add_mul, Finset.sum_add_distrib]
  · refine (G.exists_slight (div_pos z n0)).imp fun γ => .imp_right fun h N f s => ?_
    obtain ⟨a, l, d⟩ := h J' N f s (off.1.mono sub)
    obtain ⟨b, all, k⟩ := exists_dvd_all .univ (u · * a)
    refine ⟨b, k.trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => (rank_mul_le_right ..).trans l).trans (by simp [mul_div_cancel₀ _ n0.ne'])), fun g m => ?_⟩
    exact Finset.dvd_sum fun i o => ((all i o).trans (mul_dvd_mul_left _ (d g m _ (move_move' _ J g.1 ▸ acts g)))).mul_right _
  refine (G.exists_sharp (div_pos z n0)).imp fun γ => .imp_right fun h g big => ?_
  obtain ⟨κ, zero, rank⟩ := exists_ker (∑ i, u i * Φ g * w i)
  refine sub_le_comm.1 (rank.ge.trans ?_)
  grw [← one_mul κ, ← full, Finset.sum_mul, norm_sum_le]
  refine (Finset.sum_le_card_nsmul _ _ (δ / n) fun i _ => ?_).trans (by simp [mul_div_cancel₀ _ n0.ne'])
  grw [mul_assoc, rank_mul_le_right, ← ew, ← πe, mul_assoc π, ew, mul_assoc]
  exact h (move_mem x _ (move_mem x _ g.2)) ((big.trans (D.copy _ _ g.2)).trans (D.copy _ _ (move_mem x _ g.2)))
    (off.1.apart (vis J _) disjoint_compl_left) (acts g) (by rw [← mul_assoc, ← row, mul_assoc, zero, mul_zero])

end Generator
end FormsAsCovers.Summit.Diagonal.True.Depths
