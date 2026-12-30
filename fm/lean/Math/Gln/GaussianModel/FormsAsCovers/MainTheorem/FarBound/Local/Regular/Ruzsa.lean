import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.SlopeInduction

noncomputable section

namespace FormsAsCovers.Summit.Far.Regular

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Set Diagonal.Seeds
open GaussianFoundations.TestsBoundedBy (even odd)
open FormsAsCovers.Blur.True (Close)
open Submodule (span subset_span span_le span_mono span_union mem_sup_left mem_sup_right)
open scoped Pointwise ENNReal

variable {K F ι : Type} [OpField K] [OpField F] [Consts K F] {A A' B B' V W : Set F} {σ : F} {ε δ θ η r r' s b c v w Λ : ℝ} {n : ℕ} {a : ι → F} {N : ι → Set F}

theorem close_empty : Close K δ r A ∅ ↔ HasFewFunctions K δ r A := by simp [Close, HasFewFunctions]

theorem close_mono (h : Close K δ r A B) (a : A' ⊆ span Kᵐᵒᵖ A) (b : B ⊆ span Kᵐᵒᵖ B') : Close K δ r A' B' :=
  ⟨h.1, h.2.imp fun _ k => ⟨k.1, (Rk.mono_left (span_le.2 a)).trans ((Rk.anti_right (sup_le_sup_right (span_le.2 b) _)).trans k.2)⟩⟩

theorem close_of_share {y : F} (h : span Kᵐᵒᵖ A ≤ span Kᵐᵒᵖ B ⊔ ideal K y) : Close K ‖y‖ 0 A B := ⟨le_rfl, y, le_rfl, (Rk.eq_zero h).trans_le bot_le⟩

theorem close_union : Close K ε r A B → Close K δ r' A' B → Close K (ε + δ) (r + r') (A ∪ A') B := fun ⟨p, y, m, h⟩ ⟨q, z, n, k⟩ => by
  obtain ⟨w, i, j, l⟩ := exists_ideal_sup K y z
  refine ⟨add_nonneg p q, w, by linarith, ?_⟩
  rw [span_union, ENNReal.ofReal_add p q]
  exact (Rk.sup_le_add ..).trans (add_le_add ((Rk.anti_right (sup_le_sup_left i _)).trans h) ((Rk.anti_right (sup_le_sup_left j _)).trans k))

theorem close_tens : Close K ε r A B → HasFewFunctions K δ s V → Close K (ε + δ) (s * r) (tens A V) (tens B V) := fun ⟨p, y, m, h⟩ ⟨q, z, n, k⟩ => by
  obtain ⟨w, i, j, l⟩ := exists_ideal_sup K (ev y) (od z)
  rw [norm_hom, norm_hom] at l
  refine ⟨mul_nonneg q p, w, by linarith, ENNReal.ofReal_mul q ▸ (Rk_tens_le (fun x m v n => ?_) (fun x v d => ?_) k).trans (mul_le_mul_right h _)⟩
  · exact sup_le_sup_left i _ (tens_share (A := {x}) (by simpa using m) V (mul_mem_tens rfl n))
  · exact mem_sup_right (j ((commute_evenEmbedding_oddEmbedding x v).eq ▸ (map_dvd od d).mul_right _))

variable (F) in
theorem exists_regroup : ∃ g : 𝔖, ∀ A B C : Set F, (g • ·) '' tens (tens A B) C = tens A (tens B C) :=
  exists_assoc.imp fun g h A B C => by simp only [tens_eq, image_image2]; exact image2_assoc (by simp [smul_mul', h, mul_assoc])

def comb (a : ι → F) (N : ι → Set F) : Set F := ⋃ i, tens {a i} (N i)

theorem comb_eq : comb a N = ⋃ i, (ev (a i) * od ·) '' N i := by simp [comb, tens_eq]

theorem finite_comb [Finite ι] (f : ∀ i, (N i).Finite) : (comb a N).Finite := finite_iUnion fun i => finite_tens (finite_singleton _) (f i)

@[simp] theorem comb_one : comb (fun _ : Unit => 1) (fun _ => A) = od '' A := by simp [comb_eq, iUnion_const]

variable [Serves K F]

theorem few_of_corner_translates (fV : V.Finite) (h : Close K δ r (tens {σ} V) (od '' B)) (k : HasFewFunctions K η b (od '' B)) (l : 1 ≤ n * ‖σ‖) : HasFewFunctions K (n * δ + η) (n * r + b) V := by
  have this (n : ℕ) : ∃ z : F, min 1 (n * ‖σ‖) ≤ ‖z‖ ∧ Close K (n * δ) (n * r) (tens {z} V) (od '' B) := by
    induction n with
    | zero => exact ⟨0, by simp, by simpa using close_of_share (K := K) (y := (0 : F)) (A := tens {0} V) (B := od '' B) (span_le.2 (tens_subset.2 (by simp)))⟩
    | succ n ih =>
    obtain ⟨y, low, close⟩ := ih
    obtain ⟨q, ann⟩ := exists_ann y
    obtain ⟨c, e⟩ := exists_rank_mul_const K q σ
    obtain ⟨z, m, d⟩ := exists_sample K (toFinite {y, emb K F c * σ})
    refine ⟨z, ?_, ?_⟩
    · obtain ⟨u, eq⟩ := d _ (.inr rfl)
      have : min ‖q‖ ‖σ‖ ≤ ‖q * z‖ := by rw [← e, mul_assoc, eq, ← mul_assoc]; exact rank_mul_le_left ..
      have := ann.norm_mul (d _ (.inl rfl)); have := ann.norm; have := norm_nonneg σ; have := norm_nonneg q
      push_cast; grind
    have two : Close K δ r (tens {emb K F c * σ} V) (od '' B) := close_mono (close_lmul (ev (emb K F c)) h) (by rw [← tens_lmul, image_singleton]; exact subset_span) <|
      image_subset_iff.2 <| forall_mem_image.2 fun x m => by
        rw [mem_preimage, (commute_evenEmbedding_oddEmbedding ..).eq, ← map_ev]; exact Submodule.smul_mem _ (MulOpposite.op (ev c)) (subset_span (mem_image_of_mem _ m))
    refine (close_mono (close_union close two) ?_ subset_span).weaken (by push_cast; linarith) (by push_cast; linarith)
    rw [tens_eq {y}, tens_eq {_ * σ}, ← image2_union_left, ← tens_eq]
    exact tens_subset_span (singleton_subset_iff.2 m) subset_span
  obtain ⟨z, low, close⟩ := this n
  exact (k.close close).of ((Under.unit fV (isUnit_iff_rank.2 (le_antisymm (rank_le_one z) (by simpa [l] using low)))).left (.comm fV (finite_singleton z)))

theorem few_tensor_of_cover (fV : V.Finite) (fW : W.Finite) (fB : B.Finite) (h : Close K θ 0 (tens {σ} V) (od '' B ∪ A)) (a : HasFewFunctions K δ r (tens A W)) (k : HasFewFunctions K η b (tens B W))
    (l : 1 ≤ n * ‖σ‖) : HasFewFunctions K (n * (θ + δ) + η) (n * r + b) (tens V W) := by
  obtain ⟨⟨g, e⟩, x, p, q⟩ := And.intro (exists_regroup F) (exists_real (K := K) fW (ideal K 0))
  replace h := close_tens h ⟨p, 0, norm_zero.le, q.le⟩
  rw [tens_eq (_ ∪ _), image2_union_left, ← tens_eq, ← tens_eq] at h
  replace h := (h.trans (close_mono (close_empty.2 a) subset_span (empty_subset _)).union).copy g
  rw [← one_tens, e, e, one_tens, add_zero, mul_zero, zero_add] at h
  exact few_of_corner_translates (finite_tens fV fW) h (k.of (.move odd (finite_tens fB fW))) l

variable [Algebra ℚ K] [Finite ι]

theorem greedy (fN : ∀ i, (N i).Finite) (fA : A.Finite) (fW : W.Finite) (r0 : 0 ≤ r) (s0 : 0 ≤ s) (η0 : 0 < η) (ε0 : 0 < ε) (le : ε ≤ η) (l : 1 ≤ n * δ)
    (no : ¬HasFewFunctions K δ (r + c) (comb a (ev '' N ·))) (close : Close K η c (comb a (ev '' N ·)) (od '' (ev '' A))) (few : HasFewFunctions K η w (tens A W))
    (few' : HasFewFunctions K η w (tens (comb a (ev '' N ·)) W)) (J : ℕ) {V B : Set F} {y : F} {β b : ℝ} (fV : V.Finite) (fB : B.Finite) (small : ‖y‖ + J * η ≤ θ)
    (old : HasFewFunctions K β b (tens B W)) (big : ¬HasFewFunctions K (n * (θ + η) + J * η + β) ((n + J) * (s * w) + b) (tens V W)) :
    .ofReal (J * (s * r - ε)) ≤ Rk (span Kᵐᵒᵖ (tens (comb a fun i => copies (N i) J) V)) (span Kᵐᵒᵖ (od '' B) ⊔ ideal K y) := by
  induction J generalizing V B y β b with
  | zero => simp
  | succ J ih =>
  have fC : (comb a (ev '' N ·)).Finite := finite_comb fun i => (fN i).image _
  obtain ⟨t, ft, sub, size, σ, -, gain, cover⟩ := exists_cover (K := K) fC fV (fB.image od) y s0 ε0
  replace size : HasFewFunctions K 0 s t := ⟨s0, 0, norm_zero.le, by simpa using size⟩
  have times {C : Set F} (f : C.Finite) (h : HasFewFunctions K η w (tens C W)) : HasFewFunctions K η (s * w) (tens (tens C t) W) :=
    zero_add η ▸ (size.tens h).of (((Under.comm f ft).tens_right W).right (.assoc' ..))
  have J0 := mul_nonneg J.cast_nonneg η0.le
  push_cast at small big ⊢
  obtain large | thin := lt_or_ge δ ‖σ‖
  · obtain ⟨z, nz, h⟩ := exists_absorb (finite_tens (finite_singleton σ) fV) cover
    obtain ⟨u, i, j, nu⟩ := exists_ideal_sup K y z
    refine (big ((few_tensor_of_cover (n := n) (σ := σ) fV fW fB (close_of_share (y := u) (h.trans ?_)) (times fC few') old (l.trans (by gcongr))).weaken
      (by grw [show ‖u‖ ≤ θ by linarith]; linarith) (by nlinarith [mul_nonneg s0 few.1, J.cast_nonneg (α := ℝ)]))).elim
    rw [span_union]; order
  obtain ⟨π, e⟩ : ∃ π : 𝔖, ∀ s : F, π • ev (ev s) = ev (ev s) ∧ π • ev (od (od s)) = ev (od s) ∧ π • ev (od (ev s)) = od (ev s) ∧ π • od s = od (od s) := by
    obtain ⟨⟨p, h⟩, g, k⟩ := And.intro (exists_left_comm F) exists_assoc
    obtain ⟨γ, e⟩ := exists_halves (F := F) p 1
    exact ⟨p * g * γ, by simp [mul_smul, h, k, e]⟩
  obtain ⟨-, z, nz, lost⟩ := close_tens close size
  obtain ⟨u, i, j, nu⟩ := exists_ideal_sup K y z
  replace ih := ih (V := od '' V) (B := tens A t ∪ od '' B) (y := π • u) (β := η + β) (b := s * w + b) (fV.image _) ((finite_tens fA ft).union (fB.image _))
    (by rw [show ‖π • u‖ = ‖u‖ by simp]; linarith)
    (((times fA few).union (old.of ((Under.move odd fB).tens_right W))).of (.of_subset (by rw [tens_eq (_ ∪ _), image2_union_left, ← tens_eq, ← tens_eq]; rfl)))
    fun h => big ((h.of ((Under.under_move_image odd fV).tens_right W)).weaken (by linarith) (by linarith))
  have moved := Rk_copy (K := K) π (tens (comb a fun i => od '' copies (N i) J) V) (tens (od '' (ev '' A)) t ∪ od '' B) u
  rw [show (π • ·) '' tens (comb a fun i => od '' copies (N i) J) V = tens (comb a fun i => copies (N i) J) (od '' V) by
      simp [comb_eq, tens_eq, image2_iUnion_left, image_iUnion, image_image2, image2_image_left, image2_image_right, smul_mul', e],
    show (π • ·) '' (tens (od '' (ev '' A)) t ∪ od '' B) = od '' (tens A t ∪ od '' B) by
      simp [tens_eq, image_union, image_image, image_image2, image2_image_left, smul_mul', e]] at moved
  replace gain := (mul_le_mul_right (not_le.1 fun h => no ⟨add_nonneg r0 close.1, σ, thin, h⟩).le _).trans gain
  set Y := span Kᵐᵒᵖ (od '' B) ⊔ ideal K y
  set C := span Kᵐᵒᵖ (tens (comb a (ev '' N ·)) t)
  set R := span Kᵐᵒᵖ (tens (comb a fun i => od '' copies (N i) J) V)
  set Y' := span Kᵐᵒᵖ (tens (od '' (ev '' A)) t ∪ od '' B) ⊔ ideal K u
  have rest : Rk R Y' ≤ Rk R (C ⊔ Y) + .ofReal (s * c) := (Rk.triangle R (C ⊔ Y) Y').trans <| add_le_add_right ((Rk.sup_le_add ..).trans <| by
    rw [Rk.eq_zero (show Y ≤ Y' from sup_le_sup (span_mono subset_union_right) i), add_zero]
    exact (Rk.anti_right (sup_le_sup (span_mono subset_union_left) j)).trans lost) _
  have all : Rk C Y + Rk R (C ⊔ Y) ≤ Rk (span Kᵐᵒᵖ (tens (comb a fun i => copies (N i) (J + 1)) V)) Y := (Rk.sup_left ..).ge.trans <| Rk.mono_left <| sup_le
    (span_le.2 (tens_subset_span (subset_span.trans' (iUnion_mono fun i => tens_mono le_rfl subset_union_right)) sub))
    (span_mono (tens_mono (iUnion_mono fun i => tens_mono le_rfl subset_union_left) le_rfl))
  rw [← ENNReal.ofReal_mul s0, ← tsub_le_iff_right, ← ENNReal.ofReal_sub _ ε0.le] at gain
  replace rest := (ih.trans moved).trans rest
  rw [← tsub_le_iff_right, ← ENNReal.ofReal_sub _ (mul_nonneg s0 close.1)] at rest
  exact ((ENNReal.ofReal_le_ofReal (by linarith)).trans ENNReal.ofReal_add_le).trans ((add_le_add gain rest).trans all)

variable (K F ι) in
def Triangle (δ C : ℝ) (J : ℕ) (θ η : ℝ) : Prop := ∀ ⦃a : ι → F⦄ ⦃N : ι → Set F⦄ ⦃A V W : Set F⦄ ⦃r c v w τ : ℝ⦄, (∀ i, (N i).Finite) → A.Finite → V.Finite → W.Finite → 0 ≤ r →
  ¬HasFewFunctions K δ (r + c) (comb a N) → Close K η c (comb a N) (od '' A) → HasFewFunctions K η w (tens A W) → HasFewFunctions K η w (tens (comb a N) W) →
    HasFewFunctions K η v (tens (comb a fun i => copies (N i) J) V) → v < τ * r → HasFewFunctions K θ (C * τ * w) (tens V W)

variable (K F ι) in
theorem triangle {J : ℕ} {C : ℝ} (l : 1 ≤ n * δ) (J0 : 0 < J) (le : n + J ≤ C * J) (p : 0 < θ) : ∃ η > 0, Triangle K F ι δ C J θ η := by
  obtain ⟨η, η0, small⟩ := exists_pos_mul_lt p (n * (J + 2) + J)
  refine ⟨η, η0, fun a N A V W r c v w τ fN fA fV fW r0 no close few few' ⟨v0, y, ny, h⟩ lt => by_contra fun big => ?_⟩
  obtain ⟨s, rfl⟩ : ∃ s, τ = J * s := ⟨τ / J, by field_simp⟩
  have s0 : 0 < s := pos_of_mul_pos_right (pos_of_mul_pos_left (v0.trans_lt lt) r0) J.cast_nonneg
  obtain ⟨ε, ε0, tiny⟩ := exists_pos_mul_lt (sub_pos.2 lt) J
  obtain ⟨g, e⟩ := exists_move_on even (fA.union (finite_iUnion fN)).countable
  obtain ⟨γ, k⟩ := exists_halves (F := F) 1 g
  have eq : (γ • ·) '' comb a N = comb a (ev '' N ·) := by
    simp only [comb_eq, image_iUnion, image_image, smul_mul', k, one_smul]
    exact iUnion_congr fun i => image_congr fun x m => by rw [← e x (.inr (mem_iUnion_of_mem i m))]; rfl
  have same : (γ • ·) '' (od '' A) = od '' (ev '' A) := by simp only [image_image, k]; exact image_congr fun x m => by rw [← e x (.inl m)]; rfl
  have := greedy (θ := η + J * η) (y := y) (β := 0) (b := 0) fN fA fW r0 s0.le η0 (lt_min ε0 η0) (min_le_right ..) l
    (fun h => no (by simpa [← eq, image_image] using h.of (.copy γ⁻¹ _))) (eq ▸ same ▸ close.copy γ) few (few'.of (eq ▸ (Under.copy γ _).tens_right W)) J fV finite_empty
    (by linarith) (by simp [HasFewFunctions]) fun h => big (h.weaken (by linarith) (by nlinarith [mul_nonneg s0.le few.1]))
  have := (ENNReal.ofReal_le_ofReal_iff v0).1 (this.trans ((Rk.anti_right le_sup_right).trans h))
  nlinarith [min_le_left ε η, J.cast_nonneg (α := ℝ)]

variable (K F ι) in
theorem exists_triangle {C : ℝ} (p : 0 < δ) (q : 1 < C) : ∃ J, ∀ θ > 0, ∃ η > 0, Triangle K F ι δ C J θ η := by
  obtain ⟨n, l⟩ := exists_lt_nsmul p 1
  obtain ⟨J, k⟩ := exists_lt_nsmul (sub_pos.2 q) n
  rw [nsmul_eq_mul] at l k
  exact ⟨J + 1, fun _ => triangle K F ι l.le J.succ_pos (by push_cast; linarith)⟩

omit [Serves K F] [Algebra ℚ K] in
theorem Triangle.plain {C τ : ℝ} {J} (h : Triangle K F Unit δ C J θ η) (fA : A.Finite) (fV : V.Finite) (fW : W.Finite) (r0 : 0 ≤ r) (no : ¬HasFewFunctions K δ r A)
    (few : HasFewFunctions K η w (tens A W)) (k : HasFewFunctions K η v (tens (copies A J) V)) : v < τ * r → HasFewFunctions K θ (C * τ * w) (tens V W) :=
  h (a := fun _ => 1) (N := fun _ => A) (c := 0) (fun _ => fA) fA fV fW r0 (by rw [comb_one, add_zero]; exact mt (·.of (.under_move_image odd fA)) no)
    (let ⟨_, y, n, _⟩ := few; (close_of_share (y := y) (by simp)).weaken n le_rfl) few (by rw [comb_one]; exact few.of ((Under.move odd fA).tens_right W))
    (by rw [comb_one]; exact k.of ((Under.move odd (finite_copies fA J)).tens_right V))

theorem exists_under (fA : A.Finite) (fV : V.Finite) (rich : 1 - δ ≤ excess K Λ A ∅) (h : HasFewFunctions K δ v (tens A V)) (Λ0 : 0 < Λ) (p : 0 < δ) (lt : v < s * (Λ * δ)) :
    ∃ t : Set F, t.Finite ∧ HasFewFunctions K 0 s t ∧ Under K (4 * δ) V (tens A t) := by
  obtain ⟨v0, y, ny, h⟩ := h
  obtain ⟨t, ft, -, size, σ, -, large, w, nw, cover⟩ := exists_denominator fA fV finite_empty v0 ((Rk.anti_right le_sup_right).trans h) Λ0
    (pos_of_mul_pos_left (v0.trans_lt lt) (by positivity)) lt p
  obtain ⟨⟨z, i, j, nz⟩, c, nc, u, e⟩ := And.intro (exists_ideal_sup K y w) (exists_isUnit_add K σ)
  have one : Under K ‖ev (emb K F c)‖ (tens {u.1} V) (tens {σ} V) := .of_share <| tens_subset.2 fun x m v n => by
    rw [m, e, map_add, add_mul]; exact Submodule.add_mem_sup (subset_span (mul_mem_tens rfl n)) (dvd_mul_right ..)
  have two : Under K ‖z‖ (tens {σ} V) (tens A t) := .of_share <| tens_subset.2 fun x m v n => by
    rw [m]; exact sup_le (sup_le_sup (by simp) i) (le_sup_of_le_right j) (cover v n)
  exact ⟨t, ft, size, (((Under.unit fV u.isUnit).left (.comm fV (finite_singleton _))).left (one.trans two)).weaken
    (by rw [norm_hom, show ‖emb K F c‖ = ‖c‖ from norm_hom (emb K F).toRingHom c]; linarith)⟩

omit [Serves K F] [Algebra ℚ K] in
theorem few_part_of_not_few_whole (f : B.Finite) (sub : A ⊆ B) (up : HasFewFunctions K η v B) (low : ¬HasFewFunctions K (δ + η) w B) (h : HasFewFunctions K δ r A) : HasFewFunctions K η (r + (v - w)) A := by
  obtain neg | w0 := lt_or_ge w 0
  · exact (up.of (.of_subset sub)).weaken le_rfl (by linarith [h.1])
  obtain ⟨⟨v0, y, ny, up⟩, r0, z, nz, h⟩ := And.intro up h
  obtain ⟨u, i, j, nu⟩ := exists_ideal_sup K y z
  replace low := (not_le.1 fun k => low ⟨w0, u, by linarith, k⟩).le
  rw [← sup_of_le_right (span_mono (R := Kᵐᵒᵖ) sub), Rk.sup_left] at up low
  replace low := low.trans (add_le_add ((Rk.anti_right j).trans h) (Rk.anti_right (sup_le_sup_left i _)))
  obtain ⟨⟨a, a0, e⟩, b, b0, k⟩ := And.intro (exists_real (f.subset sub) (ideal K y)) (exists_real f (span Kᵐᵒᵖ A ⊔ ideal K y))
  rw [k, ← ENNReal.ofReal_add r0 b0, ENNReal.ofReal_le_ofReal_iff (by positivity)] at low
  rw [e, k, ← ENNReal.ofReal_add a0 b0, ENNReal.ofReal_le_ofReal_iff v0] at up
  exact ⟨by linarith, y, ny, e.trans_le (ENNReal.ofReal_le_ofReal (by linarith))⟩

end FormsAsCovers.Summit.Far.Regular
