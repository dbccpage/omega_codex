import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Layers.FrameChange

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.Layers

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Set Filter Topology FormsAsCovers.Blur.True
open Submodule (span subset_span span_le)
open scoped Pointwise

variable {K F G F' G' : Type} [OpField K] [OpField F] [OpField G] [OpField F'] [OpField G'] [Consts K F] [Consts F G] {x : F →ₒ G} {δ ε η r : ℝ} {N X Z : Set G} {A M : Set F}

theorem eventually_pads [Consts K G] [Serves K F] [Serves K G] {d : ℕ} [NeZero d] (h : Blur.True.IsSquare K x) (T : Tower K F late Unit d) {X Z : Set (ℕ → G)} (f : X.Finite)
    (g : Z.Finite) {t b : ℚ} (pb : 0 < b) (pr : 0 ≤ r) (p : 0 < η) (l : letI S := h.prod T tendsto_id tendsto_id
      Rk (⨆ z ∈ UltraPower.mk late '' X, S.im z (real ![t, b])) (⨆ z ∈ UltraPower.mk late '' Z, S.im z (real ![t, b])) ≤ .ofReal (r * b ^ d)) :
    ∀ᶠ n in late, ∀ᶠ i in late, Close F η (T.κ i * (2 * r / T.v + η)) (tens ((· n) '' X) (x '' T.pad (fun _ => t) i)) (tens ((· n) '' Z) (x '' T.pad (fun _ => t) i)) := by
  have := f.fintype; have := g.fintype; have := T.v_pos
  obtain ⟨ε, q, small⟩ := exists_pos_mul_lt p (4 + 2 / (T.v * b ^ d))
  have pos : 0 < 2 / (T.v * b ^ d) * ε := by positivity
  rw [iSup_image, iSup_image, iSup_subtype', iSup_subtype'] at l
  filter_upwards [(Tower.Rk_le_iff _ (by positivity)).1 l ε q] with n close
  filter_upwards [close, stable_lower (T.stable (t := fun _ => b) fun _ => pb) (w := T.v * b ^ d) (by positivity) (by simp [Blur.True.monomial]) (sub_lt_self 1 q)] with i close rich
  have one : (1 : ℝ) ≤ T.κ i := mod_cast T.κ_pos i
  obtain ⟨γ, e⟩ := exists_assoc
  have row (X : Set (ℕ → G)) : (γ⁻¹ • ·) '' (h.prod T tendsto_id tendsto_id).row (fun j : X => j.1 n) (fun _ => approx (real ![t, b]) n) i =
      tens (tens ((· n) '' X) (x '' T.pad (fun _ => t) i)) (emb F G '' T.pad (fun _ => b) i) := by
    rw [Tower.row, approx_rat, image_eq_range _ X, ← iUnion_singleton_eq_range]
    simp only [tens_eq, image2_iUnion_left, image_iUnion, image_image2]
    refine iUnion_congr fun j => (congrArg _ (tens_eq ..)).trans (image2_assoc fun _ _ _ => ?_).symm
    rw [eq_inv_smul_iff]; simp [smul_mul', e, mul_assoc]
  replace close := close.copy γ⁻¹
  rw [row, row] at close
  have fin {X : Set (ℕ → G)} (f : X.Finite) := finite_tens (f.image (· n)) ((T.finite (fun _ => t) i).image x)
  obtain ⟨o, back⟩ := exists_move_on TestsBoundedBy.even ((fin f).union (fin g)).countable
  refine (close_mono (fun z m => by exact ⟨_, ⟨z, m, rfl⟩, inv_smul_eq_iff.2 (back z (.inl m))⟩)
    (by rintro _ ⟨_, ⟨z, m, rfl⟩, rfl⟩; exact mem_of_eq_of_mem (inv_smul_eq_iff.2 (back z (.inr m))) m)
    ((close_of_rich_factor h.x_emb (Λ := T.κ i * (T.v * b ^ d) / 2) (fin f) (T.finite ..) (by positivity) q (by rwa [mul_div_cancel₀ _ two_ne_zero]) close).copy o⁻¹)).weaken (by linarith) ?_
  rw [show (↑((h.prod T tendsto_id tendsto_id).κ i) * (r * b ^ d + ε) / (T.κ i * (T.v * b ^ d) / 2) : ℝ) = T.κ i * (2 * r / T.v + 2 / (T.v * b ^ d) * ε) by
    rw [show (h.prod T tendsto_id tendsto_id).κ i = T.κ i * T.κ i from rfl]; push_cast; field_simp]
  nlinarith

theorem Spans.enlarge (same : ∀ a, x (emb K F a) = emb F G (emb K F a)) (f : A.Finite) (h : Spans x N X Z δ r M) (p : 0 < ε) :
    Close K ε ε A M → Spans x N X Z (3 * ε + δ) r (M ∪ A)
  | ⟨_, y, n, l⟩ => by
    obtain ⟨w, small, sub⟩ := Seeds.exists_absorb f (l.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg p.le).2 (lt_two_mul_self p)))
    obtain ⟨z, i, j, le⟩ := exists_ideal_sup K y w
    refine ((close_of_dvd (y := od (x z)) fun _ m => ?_).trans (close_mono le_rfl (by gcongr; simp) h)).weaken (δ' := 3 * ε + δ) (by simp; linarith) (zero_add r).le
    obtain ⟨g, mg, _, ⟨a, ma, rfl⟩, rfl⟩ := mem_tens.1 m
    obtain ⟨b, k, d⟩ := (Seeds.mem_share (Y := span Kᵐᵒᵖ M) (y := z) (z := a)).1 (ma.elim (fun m => Submodule.mem_sup_left (subset_span m))
      fun m => sup_le (sup_le_sup_left i _) (le_sup_of_le_right j) (sub (subset_span m)))
    exact ⟨ev g * od (x b), mul_oddEmbedding_mem_of_mem_span (fun _ m => subset_span (mul_mem_tens mg m))
      (map_mem_span (emb K F).toRingHom x.toRingHom.toAddMonoidHom (fun a c => (map_mul x c _).trans (congrArg _ (same a))) k),
      by simpa [(commute_evenEmbedding_oddEmbedding g _).eq, sub_mul] using (map_dvd od (map_dvd x d)).mul_right (ev g)⟩

theorem Spans.exists_row (f : X.Finite) (g : M.Finite) (p : 0 < η) : Spans x N X Z δ r M → ∃ D : Set G, D.Finite ∧ D ⊆ span Fᵐᵒᵖ (tens Z (x '' M) ∪ tens X (x '' M)) ∧
    (∃ y, ‖y‖ ≤ δ ∧ ∀ a ∈ D, ∃ b ∈ span Fᵐᵒᵖ (nulls x N), y ∣ a - b) ∧ Rk (span Fᵐᵒᵖ (tens X (x '' M))) (span Fᵐᵒᵖ (D ∪ tens Z (x '' M))) ≤ .ofReal (r + η)
  | ⟨q, y, n, h⟩ => by
    have fin := finite_tens f (g.image x)
    generalize tens X (x '' M) = A, tens Z (x '' M) = B at h fin
    obtain ⟨D, sub, fin, -, z, zero, l⟩ := close_finite (K := F) (δ := 0) (B := B ∪ ↑((span Fᵐᵒᵖ (nulls x N) ⊔ ideal F y) ⊓ span Fᵐᵒᵖ (B ∪ A))) fin p ⟨q, 0, by simp, by
      rw [Submodule.span_union, sup_assoc, ← Rk.inf_self] at h
      rw [Submodule.span_union, Submodule.span_eq, ← sup_inf_assoc_of_le _ (Submodule.span_mono subset_union_left)]
      exact (Rk.anti_right (le_sup_of_le_left (inf_le_inf_left _ (Submodule.span_mono subset_union_right)))).trans h⟩
    obtain rfl := norm_le_zero_iff.1 zero
    rw [← sdiff_subset_iff] at sub
    exact ⟨D \ B, fin.sdiff, fun _ m => (sub m).2, ⟨y, n, fun _ m => Seeds.mem_share.1 (sub m).1⟩,
      l.trans' (Rk.anti_right (sup_le (Submodule.span_mono (by simp)) fun _ m => by simp [zero_dvd_iff.1 m]))⟩

variable [Consts K F'] [Consts F' G'] {x' : F' →ₒ G'} {ι : G →ₒ G'} {ι₁ : F →ₒ F'} {j : G' →ₒ UltraPower G late} {j₁ j₂ : F' →ₒ UltraPower F late}

theorem exists_special (left : ∀ a, j (x' a) = .map late x (j₁ a)) (right : ∀ a, j (emb F' G' a) = emb _ _ (j₂ a)) (old : ∀ g, j (ι g) = .diag late g)
    (old₁ : ∀ a, j₁ (ι₁ a) = .diag late a) (tower : ∀ a, ι₁ (emb K F a) = emb K F' a) {M : Set F'} (f : M.Finite) : ∃ M' : ℕ → Set F, (∀ ω, (M' ω).Finite) ∧ ∀ η > 0,
      (∀ {N X Z δ r}, X.Finite → Spans x' (ι '' N) (ι '' X) (ι '' Z) δ r M → ∀ᶠ ω in late, Spans x N X Z (δ + η) (r + η) (M' ω)) ∧
      ∀ {A ε}, A.Finite → Close K ε 0 (ι₁ '' A) M → ∀ᶠ ω in late, Close K (ε + η) (0 + η) A (M' ω) := by
  choose t eq using fun a => UltraPower.mk_surjective late (j₁ a)
  have term (z a) : UltraPower.mk late (fun ω => ev z * od (x (t a ω))) = j (ev (ι z) * od (x' a)) := by
    rw [map_mul, ← map_ev, old, map_oddEmbedding, left, ← eq, UltraPower.map_mk, oddEmbedding_mk]; exact map_mul (UltraPower.mk late) (fun _ => ev z) _
  have poly : words x' ≤ ((UltraPower.mk late).comp ((words x).subtype.compLeft ℕ)).range.comap j.toRingHom := Subring.closure_le.2 <| by
    rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · exact ⟨fun ω => ⟨_, x_words (t a ω)⟩, ((left a).trans (eq a ▸ UltraPower.map_mk ..)).symm⟩
    · obtain ⟨b, e⟩ := UltraPower.mk_surjective late (j₂ a)
      exact ⟨fun ω => ⟨_, emb_words (b ω)⟩, ((right a).trans (e ▸ emb_mk b)).symm⟩
  refine ⟨fun ω => (t · ω) '' M, fun _ => f.image _, fun η p => ⟨fun {N X Z δ r} g h => ?_, fun {A ε} g h => ?_⟩⟩
  · refine (close_special j₂.toRingHom j.toRingHom right (g.image2 (fun z a ω => ev z * od (x (t a ω))) f) (B' := fun ω => tens Z (x '' ((t · ω) '' M)) ∪ nulls x N) ?_ ?_ p h).mono
      fun ω => close_mono (by simp [tens_eq, image_image2, image2_image_right, -image2_subset_iff]) le_rfl
    · rintro _ ⟨_, ⟨z, m, a, k, rfl⟩, rfl⟩; exact ⟨_, mul_mem_tens ⟨z, m, rfl⟩ ⟨a, k, rfl⟩, (term z a).symm⟩
    refine image_subset_iff.2 (union_subset (tens_subset.2 ?_) ?_)
    · rintro _ ⟨z, m, rfl⟩ _ ⟨a, k, rfl⟩; exact ⟨_, fun _ _ => .inl (mul_mem_tens m ⟨_, ⟨a, k, rfl⟩, rfl⟩), term z a⟩
    rintro _ ⟨_, ⟨_, ⟨z, m, rfl⟩, rfl⟩, w, k, rfl⟩
    obtain ⟨v, e : UltraPower.mk late (v · |>.1) = _⟩ := poly k
    exact ⟨(fun _ => ev z) * (v · |>.1), fun ω _ => .inr (Set.mul_mem_mul (mem_image_of_mem ev m) (v ω).2), by rw [map_mul, map_mul, e, ← map_ev]; exact congrArg (· * _) (old _).symm⟩
  refine (close_special (UltraPower.diag late).toRingHom j₁.toRingHom (fun a => (congrArg j₁ (tower a)).symm.trans ((old₁ _).trans (emb_mk fun _ => a).symm))
    (g.image fun a (_ : ℕ) => a) (B' := fun ω => (t · ω) '' M) ?_ (image_subset_iff.2 fun a m => ⟨t a, fun _ _ => ⟨a, m, rfl⟩, eq a⟩) p h).mono
      fun _ => close_mono (by simp [image_image]) le_rfl
  rintro _ ⟨_, ⟨a, m, rfl⟩, rfl⟩; exact ⟨_, ⟨a, m, rfl⟩, old₁ a⟩

end FormsAsCovers.Summit.Diagonal.Layers
