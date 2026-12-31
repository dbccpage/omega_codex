import Gln.GaussianModel.Arakelov.Places.PascalLineStrips

noncomputable section
namespace Arakelov.Places
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Lin.Sub Filter Topology GaussianVarieties GaussianVarieties.Pascal Function RankTwoForms.Planes Real
open GaussianFoundations.Sheaf (box)

section
variable {L : Lin} [World L] {α ι : Type} [Finite ι] {ε δ h h' : ℝ}

theorem rk_link (D A B : L.Sub ι) : rk (D.comap (.fst - .snd) ⊓ A.prod B) = rk A + rk B - exc (A ⊔ B) D := by
  have e : (A.prod B).map (.fst - .snd) = A ⊔ B := by
    ext x; rw [Lin.Sub.mem_sup, Lin.Sub.mem_map]
    exact ⟨fun ⟨y, m, e⟩ => ⟨_, (mem_prod.1 m).1, _, neg_mem (mem_prod.1 m).2, by simpa [sub_eq_add_neg] using e⟩,
      fun ⟨a, m, b, n, e⟩ => ⟨Sum.elim a (-b), mem_prod.2 ⟨m, neg_mem n⟩, by ext; simp [← e]⟩⟩
  have a := rk_exact (.fst - .snd) (A.prod B ⊓ D.comap (.fst - .snd)); have b := rk_exact (.fst - .snd) (A.prod B)
  rw [Lin.Sub.map_inf_comap, inf_assoc, ← Lin.Sub.comap_inf, inf_bot_eq] at a; rw [e] at a b
  rw [inf_comm, excess_eq_rank_sub_rank_inf₂]; linarith [rk_prod A B]

theorem image_packing {w : L.Map Unit ι} {Q X : L.Sub Unit} (i : Injective w) (r : w.range = Q.pow ι) (k : Indep w.graph X) : w.image X = (X ⊓ Q).pow ι := by
  have p : Packs w.graph.relSymm Q := by
    have e {x y} : Sum.elim x y ∈ w.graph.relSymm ↔ w y = x := rel_relSymm.trans Lin.Map.rel_graph
    exact ⟨by simp [e, ← r], by simp [e], fun m => e.1 m ▸ map_eq_zero_iff w i⟩
  have := p.unpack_inf_pow (R := X) (.of_apart (Class.relSymm _ k.apart)) ⊤
  rw [p.unpack_top] at this
  convert this using 1 <;> ext <;> [rw [mem_unpack]; simp [forall_and, and_comm]]
  exact Lin.Map.mem_image.trans (exists_congr fun _ => and_congr (by simp) (rel_relSymm.trans Lin.Map.rel_graph).symm)

variable [HasCopies L]

theorem exists_packing {k : SubField L} (l : constants L ≤ k) {Q : L.Sub Unit} (q : k Q) {c : ℕ} (pos : 0 < c) (r : rk Q = (c : ℝ)⁻¹) :
    ∃ w : L.Map Unit (Fin c), k.HasMap w ∧ w.ker = ⊥ ∧ w.range = Q.pow _ := (rich l).exists_map (Class.bot _) (Class.pow _ q) (by simp [r, pos.ne'])

theorem exists_rank {k : SubField L} (l : constants L ≤ k) {Q : L.Sub Unit} (q : k Q) (m : δ ∈ Set.Icc 0 1) : ∃ Q', k Q' ∧ rk Q' = δ ∧ dist Q' Q = |rk Q - δ| := by
  obtain h | h := le_total (rk Q) δ
  · obtain ⟨C, c, a, -, r⟩ := (rich l).exists_between q (Class.top _) le_top h (by simpa using m.2)
    exact ⟨C, c, r, by rw [dist_comm, dist_of_le a]; grind⟩
  obtain ⟨C, c, -, a, r⟩ := (rich l).exists_between (Class.bot _) q bot_le (by simpa using m.1) h
  exact ⟨C, c, r, by rw [dist_of_le a]; grind⟩

theorem Conj.of_link {X Y : α → L.Sub Unit} {w w' : L.Map Unit ι} {D Q Q' : L.Sub Unit} {e₁ e₂ h₁ h₂} (i : w.ker = ⊥) (i' : w'.ker = ⊥) (r : w.range = Q'.pow ι)
    (r' : w'.range = Q.pow ι) (c : IsNearBoundedHeight 0 0 w.graph) (c' : IsNearBoundedHeight e₁ h₁ w'.graph) (d : IsNearBoundedHeight e₂ h₂ D) (x : ∀ a, Indep w.graph (X a)) (y : ∀ a, Indep w'.graph (Y a))
    (link : ∀ a, linkError δ D Q Q' (X a) (Y a) ≤ ε) : Conj (2 * Nat.card ι * ε + 6 * (Nat.card ι * e₂ + (0 + e₁))) (Nat.card ι * h₂ + (0 + h₁)) X Y := by
  rw [← Lin.Map.injective_iff] at i i'
  refine .of_maps i i' c c' ((d.pow ι).comap (.fst - .snd)) fun a => ?_
  have e (A B : L.Sub Unit) : exc (A.pow ι ⊔ B.pow ι) (D.pow ι) ≤ Nat.card ι * exc (A ⊔ B) D := by
    rw [← excess_pow]; exact excess_mono₃ (sup_le (by gcongr; simp) (by gcongr; simp)) le_rfl
  rw [← w.rk_image_eq _ i, ← w'.rk_image_eq (Y a) i', image_packing i r (x a), image_packing i' r' (y a), r, r']
  specialize link a; rw [linkError] at link; generalize X a ⊓ Q' = A, Y a ⊓ Q = B at *
  have : 2 * exc (A ⊔ B) D - rk A - rk B + 2 * (rk Q' - exc Q' D + (rk Q - exc Q D)) ≤ 2 * ε := by
    rw [exc, sup_sup_distrib_right, rk_sup_eq_dist, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]
    linarith [rk_sup_le A D, rk_sup_le B D, abs_nonneg (rk Q - δ), abs_nonneg (rk Q' - δ), dist_nonneg (x := A ⊔ D) (y := B ⊔ D)]
  simp only [rk_link, rk_pow, sup_bot_eq, bot_sup_eq, excess_pow, rk_bot]
  linear_combination (Nat.card ι : ℝ) * this + 2 * e A B

theorem Conj.of_images {X Y : α → L.Sub Unit} {w w' : L.Map Unit ι} (i : Injective w) (i' : Injective w') (c : IsNearBoundedHeight 0 h w.graph) (c' : Neutral w'.graph)
    (d : ∀ a, dist (w.image (X a)) (w'.image (Y a)) ≤ ε) : Conj ε h X Y := by
  simpa using Conj.of_maps (X := X) (Y := Y) (ε := ε) i i' c (.neutral c') (.neutral (Class.HasMap.one (ι := ι))) fun a => by
    simp only [rk_graph_inf, Lin.Map.preimage_one, inf_bot_eq, bot_inf_eq, rk_bot]
    rw [rk_inf_eq_dist, w.rk_image_eq _ i, w'.rk_image_eq _ i']; linarith [d a]
end

open Setting Ground
variable [Ground] {α ι : Type} [Finite α] [Finite ι] {ε : ℝ}

theorem exists_smallHeight_carry_matrices {D : L.Sub ι} (d : formulas (constants L) (lines matrices) D) (pos : 0 < ε) : ∃ C, ∀ t, IsNearBoundedHeight ε (C * exp t) ((carry matrices t 1).all D) := by
  obtain ⟨α, _, l, m, K, k, near⟩ := exists_eval d pos
  choose C h using fun a => (ht_line_le (W := matrices) (m a).2).exists
  obtain ⟨B, le⟩ := Finite.exists_le fun a => C a * exp (m a).1
  refine ⟨Nat.card α * B, fun t => ?_⟩
  have c a : IsNearBoundedHeight 0 (B * exp t) (leg (l a) (shifted matrices t 1 (m a))) := by
    have b := bundle_along (e := part (site ((m a).1 + t))) (bundle_line (W := matrices) ((m a).1 + t) (conj 1 (m a).2))
    refine smallHeight_zero_iff.2 ⟨(bundle_along b.1).1, ((bundle_along b.1).2.trans b.2).trans_le ?_⟩
    grw [conj_one, h, exp_add, ← mul_assoc, le]
  have := smallHeight_zero_iff.1 (((((IsNearBoundedHeight.inter fun a => (c a).comap (.pull fun _ => a)).comap .fst).inf (.neutral ((along_mem (N := constants L) (e := part none)).2 k))).map .snd).mono (by simp) le_rfl)
  refine ⟨_, this.1, near.le.trans_eq' ?_, this.2.trans_eq (by ring)⟩
  rw [dist_comm D, ← (carry matrices t 1).all.dist_eq (formulas_eval l m k) d, Carry.all_eval _ l m k]; rfl

theorem translate_base {X : L.Sub ι} (x : field matrices X) (t σ) : translate matrices t σ (base X) = base (translate matrices t σ X) :=
  map_along (f := (translate matrices t σ ·)) fun g => (translate matrices t σ).map_perm g x

theorem exists_leg (t) : ∃ G : Frame matrices ((levels matrices).width (exp t)), G.sites ⊆ .range (part (some 0)) ∧ ∀ m, step G.toActs m = leg 0 (lines matrices (t, m)) := by
  obtain ⟨G, -, e⟩ := exists_along_frame ((levels matrices).frame (exp t)) (part (site t))
  simpa only [e, lines, line] using exists_along_frame G (part (some 0))

theorem exists_coarse (m : α → Mark) (tri : ∀ a, m a ∈ tripod) (pos : 0 < ε) :
    ∃ (A : α → L.Sub Unit) (C : ℝ), (∀ a, Θ.field (A a)) ∧ ∀ t, Conj ε (C * exp t) (line matrices t <| m ·) (flow t <| A ·) := by
  obtain ⟨ε, rfl⟩ : ∃ e, ε = 16 * e := ⟨ε / 16, by ring⟩
  replace pos : 0 < ε := by linarith
  obtain ⟨X, mem, h⟩ := exists_approaches
  obtain ⟨c, large, thin⟩ := ((eventually_ge_atTop 3).and ((tendsto_const_div_atTop_nhds_zero_nat (24 : ℝ)).eventually_lt_const pos)).exists
  have c0 : 0 < (c : ℝ)⁻¹ := by positivity
  obtain ⟨n, D, d, link⟩ : ∃ n D, formulas (constants L) (lines matrices) D ∧ ∀ a, linkError (c : ℝ)⁻¹ D (base (X n (none, (c : ℝ)⁻¹)))
      (leg 0 (lines matrices (0, none, (c : ℝ)⁻¹))) (base (X n (m a))) (leg 0 (lines matrices (0, m a))) < ε * (c : ℝ)⁻¹ := by
    obtain ⟨𝔉, -, (e : ∀ m, _ = lines matrices (0, m))⟩ := exists_along_frame ((levels matrices).frame (exp 0)) (part (site 0))
    simp only [← e] at h ⊢
    obtain ⟨n, k⟩ := (eventually_all.2 fun a => h.eventually_link (ε := ε * (c : ℝ)⁻¹) (m := m a) le_rfl large (.var (g := (none, m a)) (tri a)) (tri a)
      (by simpa [assign] using mul_lt_mul_of_pos_right thin c0)).exists
    refine ⟨n, _, (poly_link (T := .univ) c (by simp)).mem _ ?_, k⟩
    rintro ⟨_ | j, m⟩ -; exacts [theta_le (mem n m), by simp [assign, e]]
  obtain ⟨Q, q, rank, near⟩ := exists_rank (k := field matrices) le_invariants (theta_le (mem n (none, (c : ℝ)⁻¹))) ⟨c0.le, Nat.cast_inv_le_one c⟩
  replace link a : linkError (c : ℝ)⁻¹ D (base Q) (leg 0 (lines matrices (0, none, (c : ℝ)⁻¹))) (base (X n (m a))) (leg 0 (lines matrices (0, m a))) ≤ 2 * ε * (c : ℝ)⁻¹ := by
    specialize link a
    rw [← base.dist_eq, ← base.rk_eq] at near; rw [← base.rk_eq] at rank
    generalize base Q = Q, base (X n (none, (c : ℝ)⁻¹)) = Q₀, leg 0 (lines matrices (0, none, (c : ℝ)⁻¹)) = Q', base (X n (m a)) = A, leg 0 (lines matrices (0, m a)) = B at link near rank
    have u : rk (Q ⊓ D) ≤ rk (Q₀ ⊓ D) + dist Q Q₀ := by grw [rk_le_rk_add_excess _ (Q₀ ⊓ D), excess_inf_right_le, excess_le_dist₂]
    have v : dist (B ⊓ Q ⊔ D) (B ⊓ Q₀ ⊔ D) ≤ dist Q Q₀ := by grw [dist_sup_sup, dist_inf_inf]; simp
    simp only [linkError, rank, sub_self, abs_zero] at link ⊢
    linarith [dist_triangle_right (A ⊓ Q' ⊔ D) (B ⊓ Q ⊔ D) (B ⊓ Q₀ ⊔ D), abs_nonneg (rk Q' - (c : ℝ)⁻¹), rk_nonneg (Q₀ ⊓ D), rk_nonneg (Q' ⊓ D), dist_nonneg (x := A ⊓ Q' ⊔ D) (y := B ⊓ Q₀ ⊔ D)]
  obtain ⟨w', mw, ker', range'⟩ := exists_packing le_invariants q (by omega) rank
  obtain ⟨C, hC⟩ := exists_bdl_near_translate_ht_le (W := matrices) (X := base w'.graph) (along_mem.2 mw) pos
  obtain ⟨C', hC'⟩ := exists_smallHeight_carry_matrices d (mul_pos pos c0)
  refine ⟨fun a => base (X n (m a)), c * C' + C, by simp [mem], fun t => ?_⟩
  obtain ⟨G, -, e⟩ := exists_leg t
  obtain ⟨w, nw, ker, range⟩ := exists_packing (k := constants L) (Q := lines matrices (t, none, (c : ℝ)⁻¹)) (c := c) le_rfl (along_mem.2 (neutral_step _ rfl _)) (by omega)
    (by simp [lines, line, rk_step, clamp, Nat.cast_inv_le_one])
  have := Conj.of_link (X := fun a => base (translate matrices t 1 (X n (m a)))) (Y := fun a => leg 0 (lines matrices (t, m a))) (w := (leg 0).onMap w)
    (w' := base.onMap ((translate matrices t 1).onMap w')) (Q := base (translate matrices t 1 Q)) (Q' := leg 0 (lines matrices (t, none, (c : ℝ)⁻¹)))
    (δ := (c : ℝ)⁻¹) (ε := 2 * ε * (c : ℝ)⁻¹) (e₁ := ε) (h₁ := C * exp t)
    (by simpa using congrArg (leg 0 ·) ker) (by simpa [mw] using congrArg (base <| translate matrices t 1 ·) ker')
    (by simpa using congrArg (leg 0 ·) range) (by simpa [mw, q] using congrArg (base <| translate matrices t 1 ·) range')
    (.neutral (by rw [← Hom.map_graph]; exact (along_mem (N := constants L)).2 nw))
    (by rw [← Hom.map_graph, PHom.graph_onMap _ mw]; exact translate_base mw t 1 ▸ hC t 1) (hC' t)
    (fun _ => by rw [← Hom.map_graph]; exact On.indep on_along on_along (disjoint_part (by simp)))
    (fun _ => by rw [← Hom.map_graph]; exact On.indep on_along on_along (disjoint_part (by simp)))
    fun a => by simpa [shifted] using ((carry matrices t 1).linkError d q (theta_le (mem n _)) _ _).trans_le (link a)
  simp only [← e, ← translate_base (theta_le (mem n _)), translate_theta _ _ (along_mem.2 (mem n _))] at this
  refine (((conj_frames ((levels matrices).frame (exp t)) G (by simp [Levels.scale_width _ (exp_pos t), exp_pos]) rfl).comp m).trans this.symm).mono (le_of_eq ?_) (le_of_eq ?_) <;>
    rw [Nat.card_fin] <;> field_simp <;> ring

end Arakelov.Places
