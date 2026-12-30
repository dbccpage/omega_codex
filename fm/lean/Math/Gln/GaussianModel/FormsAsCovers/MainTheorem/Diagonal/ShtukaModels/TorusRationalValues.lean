import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.SquareZeroEstimate
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.TotalSpace.Variables
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.RationalValues

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.True

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Set
open Submodule (span subset_span span_le)
open FormsAsCovers.Cover.Model (Independent isFree_iff)

variable {k F₀ K F G E E' ι I : Type} [OpField k] [OpField F₀] [OpField K] [OpField F] [OpField G] [Consts k F₀] [Countable I] {s t : Set F}

theorem exists_countable_field {a : F} (m : a ∈ field s) : ∃ t ⊆ s, t.Countable ∧ a ∈ field t := by
  let _ : Nonempty {t // t ⊆ s ∧ t.Countable} := ⟨∅, by simp⟩
  have mem {a} := Subring.mem_iSup_of_directed (x := a) (S := fun t : {t // t ⊆ s ∧ t.Countable} => field t.1) fun a b =>
    ⟨⟨a ∪ b, union_subset a.2.1 b.2.1, a.2.2.union b.2.2⟩, field_mono subset_union_left, field_mono subset_union_right⟩
  refine (mem.1 (field_le ⟨IsSeqClosed.isClosed fun x a h lim => ?_, fun h => mem.2 ((mem.1 h).imp fun _ => (isSub_field _).2)⟩
    (fun a i => mem.2 ⟨⟨{a}, by simpa⟩, subset_field _ rfl⟩) m)).elim fun t h => ⟨t, t.2.1, t.2.2, h⟩
  choose t h using fun n => mem.1 (h n)
  exact mem.2 ⟨⟨⋃ n, t n, iUnion_subset (t · |>.2.1), countable_iUnion (t · |>.2.2)⟩,
    (isSub_field _).1.mem_of_tendsto lim (.of_forall fun n => field_mono (subset_iUnion (t · |>.1) n) (h n))⟩

theorem map_mem_field (φ : F →ₒ G) {t : Set G} (h : ∀ a ∈ s, φ a ∈ field t) {a} (m : a ∈ field s) : φ a ∈ field t := field_le ((isSub_field t).comap φ.toRingHom) h m

theorem exists_graphs {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] (c : F →ₒ Op Ω) : ∃ S : Galois.SubField Ω, ∀ a, S a.graph ↔ a ∈ range c :=
  ⟨(c.comp (ofOp F)).toSitedFieldEmbedding.range, fun _ => (range_graph_iff _).trans (by rw [OpHom.ofFEmb_toFEmb, ← ofOp_surjective.range_comp c]; rfl)⟩

theorem Variables.mem_field [Consts K F] [AddCommGroup E] [Module ℚ E] (𝒮 : Variables K F E) (a) : a ∈ field (range (emb F 𝒮.G) ∪ range 𝒮.x) := by
  obtain ⟨R, _, c, e⟩ := exists_subfield (s := range (emb F 𝒮.G) ∪ range 𝒮.x) _ (swaps_range K 𝒮.G)
    (range_subset_iff.2 fun a => subset_field _ (.inl ⟨_, 𝒮.adjoins.1 a⟩)) (by rintro g _ (⟨a, rfl⟩ | ⟨a, rfl⟩); exacts [.inl ⟨g • a, by simp⟩, by simp [𝒮.scalar]])
  obtain ⟨S, h⟩ := exists_graphs ((toOp 𝒮.G).comp c)
  replace h (a) : S (toOp 𝒮.G a).graph ↔ a ∈ range c := (h _).trans (exists_congr fun _ => (toOp 𝒮.G).injective.eq_iff)
  exact e.le ((h a).1 (𝒮.generates (toOp 𝒮.G) S (fun i => (h _).2 (e.ge (subset_field _ (by cases i <;> simp)))) a))

section
variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Products Ω] [Tensor Ω'] [Complete Ω'] [Products Ω']

theorem range_le_of_graphs {S : Galois.SubField Ω} {σ : Galois.SitedFieldEmbedding Ω' Ω} (h : ∀ a, S (OpHom.ofFEmb σ a).graph) : σ.range ≤ S :=
  (Galois.SitedFieldEmbedding.range_le _).2 fun _ _ X => (mem_of_graphs (P := (S.preimage σ).toClass) (fun a => show S (σ a.graph) by simpa using h a) X :)

theorem field_eq_top {s : Set (Op Ω)} (i : K →ₒ Op Ω) (h : Swaps (range i)) (le : range i ⊆ field s) (copy : ∀ g : 𝔖, ∀ a ∈ s, g • a ∈ s)
    (top : ∀ S : Galois.SubField Ω, (∀ a ∈ s, S a.graph) → ∀ a : Op Ω, S a.graph) : field s = ⊤ := by
  obtain ⟨R, _, c, e⟩ := exists_subfield i h le copy
  obtain ⟨S, h⟩ := exists_graphs c
  exact top_unique fun a _ => e.le ((h a).1 (top S (fun a m => (h a).2 (e.ge (subset_field _ m))) a))

end

namespace IsApart

variable {a : F₀ →ₒ F}

theorem mono (h : IsApart k a s) (l : t ⊆ s) : IsApart k a t := fun p r x m => h p r x (l m)

theorem map (h : IsApart k a s) (φ : F →ₒ G) : IsApart k (φ.comp a) (φ '' s) := fun p r => forall_mem_image.2 fun x m => by simpa [← map_mul] using h p r x m

theorem lim {c : K →ₒ F} (h : IsApart k a (range c)) {U : Ultrafilter I} {b : F₀ →ₒ G} (φ : G →ₒ UltraPower F U) (e : ∀ z, φ (b z) = .diag U (a z)) {t : Set G}
    (sub : ∀ x ∈ t, φ x ∈ range (UltraPower.map U c)) : IsApart k b (field t) := fun p r x m => by
  obtain ⟨w, (eq : UltraPower.map U c w = φ x)⟩ := field_le ((isSub_range (UltraPower.map U c).toRingHom).comap φ.toRingHom) sub m
  obtain ⟨w, rfl⟩ := UltraPower.mk_surjective U w
  rw [← φ.rank_map, ← φ.rank_map, map_mul, e, ← eq, UltraPower.map_mk, ← UltraPower.mk_const, ← map_mul]
  exact le_of_tendsto_of_tendsto' (((UltraPower.tendsto_rank ..).sub_const _).const_mul _) (UltraPower.tendsto_rank ..) fun i => h p r _ ⟨w i, rfl⟩

end IsApart

theorem Rk_le_of_fibres [Algebra ℚ F] {j : F →ₒ G} {x : E → G} (free : Independent j x) {κ : E → Type} [∀ s, Fintype (κ s)] (S : Finset E) (u : ∀ s, ℕ → κ s → ℚ)
    (ind : ∀ s (A : Submodule ℚ (κ s → ℚ)), (∀ᶠ ω in late, u s ω ∈ A) → A = ⊤) (e : ∀ s, κ s → ι) (onto : ∀ i, ∃ s ∈ S, ∃ a, e s a = i) {r : ℝ}
    (A : ∀ s, Submodule ℚ (κ s → ℚ)) (Z : Submodule Fᵐᵒᵖ (ι → F)) (kill : ∀ v ∈ Z, ∀ s ∈ S, A s ≤ (Fintype.linearCombination ℚ (v <| e s ·)).ker)
    (h : ∀ᶠ ω in late, ∃ y, ‖y‖ ≤ r ∧ ∀ v ∈ Z, y ∣ ∑ s ∈ S, x s * j (∑ a, u s ω a • v (e s a))) :
    Rk Z ⊥ ≤ (∑ s ∈ S, (Fintype.card (κ s) - Module.finrank ℚ (A s)) : ℕ) * .ofReal r := by
  classical
  induction' eq : ∑ s ∈ S, (Fintype.card (κ s) - Module.finrank ℚ (A s)) using Nat.strong_induction_on with n ih generalizing A Z
  let T := S.filter (A · ≠ ⊤)
  obtain no | ne := T.eq_empty_or_nonempty
  · refine (Rk.eq_zero fun v m => funext fun i => ?_).trans_le bot_le
    obtain ⟨s, o, a, rfl⟩ := onto i
    simpa using kill v m s o ((not_not.1 (Finset.filter_eq_empty_iff.1 no o)).ge (Submodule.mem_top (x := Pi.single a 1)))
  obtain ⟨ω, ⟨y, small, dvd⟩, new⟩ := (h.and (T.eventually_all.2 fun s m => Ultrafilter.eventually_not.2 (mt (ind s _) (Finset.mem_filter.1 m).2))).exists
  let f : (ι → F) →ₗ[Fᵐᵒᵖ] T → F := .pi fun s => ∑ a, u s ω a • .proj (e s a)
  have val (v s) : f v s = ∑ a, u s ω a • v (e s a) := by simp [f]
  have zero {v} (m : v ∈ Z) {s} (i : s ∈ S) (o : s ∉ T) : ∑ a, u s ω a • v (e s a) = 0 := kill v m s i ((show A s = ⊤ by simpa [T, i] using o).ge trivial)
  have count : ∑ s ∈ S, (Fintype.card (κ s) - Module.finrank ℚ ↥(A s ⊔ ℚ ∙ u s ω)) + T.card ≤ n := by
    rw [← eq, Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s m => ?_
    have a := Submodule.finrank_mono (le_sup_left (a := A s) (b := ℚ ∙ u s ω))
    have b := (A s ⊔ ℚ ∙ u s ω).finrank_le.trans_eq (Module.finrank_pi ℚ)
    have c := fun o => Submodule.finrank_lt_finrank_of_lt (Submodule.lt_sup_iff_notMem.2 (new s (Finset.mem_filter.2 ⟨m, o⟩)))
    split_ifs with o; have := c o; all_goals omega
  have one := ih _ (by have := ne.card_pos; omega) (fun s => A s ⊔ ℚ ∙ u s ω) (Z ⊓ f.ker) (fun v m s i => sup_le (kill v m.1 s i) ((Submodule.span_singleton_le_iff_mem ..).2
    (if o : s ∈ T then (val v ⟨s, o⟩).symm.trans (congrFun m.2 _) else zero m.1 i o))) (h.mono fun _ => .imp fun _ => .imp_right fun h v m => h v m.1) rfl
  have two := free.Rk_le (y := y) (Z := Z.map f) <| forall_mem_image.2 fun v m => (dvd v m).trans <| dvd_of_eq <| by
    simp only [val]; exact ((Finset.sum_coe_sort T _).trans (Finset.sum_subset (S.filter_subset _) fun s i o => by simp only [zero m i o, map_zero, mul_zero])).symm
  rw [Rk.map_left, Submodule.comap_bot] at two
  grw [Rk.triangle Z (Z ⊓ f.ker), one, Rk.inf_le_add, two, ← count, small]; simp [ENNReal.ofReal_mul, add_mul, add_comm]

variable [Consts K F] [Algebra ℚ K] [AddCommGroup E] [Module ℚ E] [AddCommGroup E'] [Module ℚ E'] [Countable E'] (𝒮 : Variables K F E)

theorem Variables.exists_point (π : E →+ E') (ρ : E →+ E) (inj : ∀ a b, π a = π b → ρ a = ρ b → a = b) : ∃ Δ : 𝒮.G →ₒ UltraPower 𝒮.G late,
    (∀ a, Δ (emb F _ a) = .diag late (emb F _ a)) ∧ ∀ ψ, Δ (𝒮.x ψ) = .mk late fun ω => Line.rat K _ (Line.chi ω (π ψ)) * 𝒮.x (ρ ψ) := by
  classical
  let _ := algebraAlong ℚ (emb K F)
  have R := Line.rational K 𝒮.G E'
  have rat (q : ℚ) (a : F) : emb F 𝒮.G (q • a) = Line.rat K _ q * emb F _ a := by
    rw [Algebra.smul_def, map_mul, Subsingleton.elim (Line.rat K _) ((emb F 𝒮.G).toRingHom.comp (algebraMap ℚ F))]; rfl
  refine 𝒮.lift (j := (UltraPower.diag late).comp (emb F _)) (y := ⟨fun ψ => .mk late fun ω => Line.rat K _ (Line.chi ω (π ψ)) * 𝒮.x (ρ ψ), by simp [← R.lim_x],
    fun a b => .trans (UltraPower.mk_congr _ ((Line.chi_add (π a) (π b)).mono fun _ e => by
      simp [e, 𝒮.x.map_add_eq_mul, (Line.commute_rat _ (𝒮.x (ρ a))).mul_mul_mul_comm])) (map_mul ..)⟩) (fun g ψ => ?_) fun ι _ e one y c dvd => ?_
  · exact (UltraPower.smul_mk ..).trans (congrArg (UltraPower.mk late) (funext fun ω => by
      rw [smul_mul', 𝒮.scalar]; exact congrArg (· * _) (RingHom.congr_fun (Subsingleton.elim ((MulSemiringAction.toRingHom 𝔖 _ g).comp (Line.rat K 𝒮.G)) _) _)))
  refine ge_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi ‖y‖) (tendsto_id.const_mul _)) (eventually_mem_nhdsWithin.mono fun r l => ?_)
  have := Rk_le_of_fibres (isFree_iff.1 𝒮.adjoins.free) (κ := fun s => {a // ρ (e a) = s}) (.image (ρ <| e ·) .univ) (fun _ ω a => Line.chi ω (π (e a)))
    (fun s A h => ?_) (fun _ a => a.1) (fun i => ⟨ρ (e i), by simp, ⟨i, rfl⟩, rfl⟩) (r := r) ⊥ (span Fᵐᵒᵖ (range c.transpose)) (by simp) ?_
  · simp only [Pi.bot_apply, finrank_bot, Nat.sub_zero, Fintype.card_subtype] at this
    refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by simp) ((norm_nonneg y).trans l.le))).1 (le_of_eq_of_le ((Mx.Rk_img c).symm.trans (congrArg (Rk · ⊥) (Mx.img_eq_span c))) (this.trans ?_))
    rw [ENNReal.ofReal_mul (by simp), ENNReal.ofReal_natCast, ← Finset.card_univ, Finset.card_eq_sum_card_image (ρ <| e ·)]; gcongr <;> simp
  · by_contra o
    obtain ⟨f, ne, ker⟩ := A.exists_le_ker_of_lt_top (Ne.lt_top o)
    have li : LinearIndependent ℚ fun φ : E' => ((Line.chi · φ) : Germ (late : Filter ℕ) ℚ) := linearIndependent_iff'.2 fun S c z φ m =>
      congrFun ((Line.exists_chi E').choose_spec.2.2 S (c ·) ((Germ.coe_eq.1 ((map_sum (Germ.coeAddHom _) (fun φ => c φ • (Line.chi · φ)) S).trans z)).mono fun ω e => by
        simpa [← S.sum_attach, mul_comm] using! e)) ⟨φ, m⟩
    refine ne (LinearMap.pi_ext' fun a => LinearMap.ext_ring (Fintype.linearIndependent_iff.1 (li.comp (fun a : {a // ρ (e a) = s} => π (e a))
      fun a b k => Subtype.ext (one (inj _ _ k (a.2.trans b.2.symm)))) (fun a => f (Pi.single a 1)) ?_ a))
    refine (map_sum (Germ.coeAddHom _) (fun a => f (Pi.single a 1) • (Line.chi · (π (e a)))) _).symm.trans (Germ.coe_eq.2 (h.mono fun ω m => .trans ?_ (ker m)))
    rw [pi_eq_sum_univ' (fun a : {a // ρ (e a) = s} => Line.chi ω (π (e a)))]; simp [mul_comm]
  refine (Blur.True.eventually_common (s := fun b ω => ∑ a, Line.rat K _ (Line.chi ω (π (e a))) * 𝒮.x (ρ (e a)) * emb F _ (c a ((Fintype.equivFin ι).symm b)))
    (fun b => by rw [← Finset.sum_fn, map_sum]; exact (dvd _).trans (dvd_of_eq (Finset.sum_congr rfl fun _ _ => (map_mul (UltraPower.mk late) ..).symm))) l).mono
      fun ω ⟨z, l, h⟩ => ⟨z, l.le, fun v m => ?_⟩
  refine .trans (b := ∑ a, Line.rat K _ (Line.chi ω (π (e a))) * 𝒮.x (ρ (e a)) * emb F _ (v a)) (Submodule.span_induction
    (forall_mem_range.2 fun b => by simpa using h (Fintype.equivFin ι b)) (by simp) (fun _ _ _ _ a b => by simpa [mul_add, Finset.sum_add_distrib] using a.add b)
    (fun t _ _ a => by simpa [Finset.sum_mul, mul_assoc] using a.mul_right (emb F _ t.unop)) m) (dvd_of_eq ?_)
  refine (Finset.sum_image' _ fun i _ => ?_).symm
  rw [Finset.sum_subtype (p := fun a => ρ (e a) = ρ (e i)) (Finset.filter ..) (by simp), map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [rat, a.2, mul_assoc, (Line.commute_rat _ (𝒮.x _)).left_comm]

theorem IsApart.scalars {R : Type} [OpField R] {a : F₀ →ₒ F} {c : R →ₒ F} (h : IsApart k a (range c)) (const : range (emb K F) ⊆ range c) :
    IsApart k ((emb F 𝒮.G).comp a) (field (emb F 𝒮.G '' range c ∪ range 𝒮.x)) := fun p r t m => by
  obtain ⟨s, sub, count, m⟩ := exists_countable_field m
  obtain ⟨T, e, inj⟩ := exists_image_eq_injOn_of_subset_range (inter_subset_right (s := s) (t := range 𝒮.x))
  have := (countable_of_injective_of_countable_image inj (e ▸ count.mono inter_subset_left)).to_subtype
  have : Countable (span ℚ T) := by rw [← Subtype.range_coe (s := T)]; infer_instance
  obtain ⟨π, proj⟩ := LinearMap.exists_extend (.id (R := ℚ) (M := span ℚ T))
  obtain ⟨Δ, old, new⟩ := Variables.exists_point 𝒮 π.toAddMonoidHom (.id _ - ((span ℚ T).subtype ∘ₗ π).toAddMonoidHom) (by simp +contextual)
  refine lim (c := (emb F 𝒮.G).comp c) (mono (h.map _) (range_comp ..).le) Δ (fun _ => old _) (fun x i => ?_) p r t m
  obtain ⟨_, ⟨y, rfl⟩, rfl⟩ | o := sub i
  · exact ⟨.diag late y, by simp [old]⟩
  obtain ⟨ψ, mem, rfl⟩ := e.ge ⟨i, o⟩
  choose w k using fun q : ℚ => const ⟨algebraMap ℚ K q, rfl⟩
  exact ⟨.mk late (w <| Line.chi · (π ψ)), by simp [new, k, 𝒮.adjoins.1, Line.rat, show (π ψ).1 = ψ from congr($proj ⟨ψ, subset_span mem⟩)]⟩

end FormsAsCovers.Summit.Diagonal.True
