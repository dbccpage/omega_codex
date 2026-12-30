import Gln.GaussianModel.AllRanks.Variety.Defs
import Gln.GaussianModel.AllRanks.Variety.SystemProducts

noncomputable section

namespace Grand.Variety.Pads

open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology MulOpposite
open Submodule (span subset_span span_le)
open scoped Pointwise

variable {K E : Type} [OpField K] [AddCommGroup E] [Module ℚ E] (X : Pads K E) {D D' : Val E → ℝ} {φ : E} {i : ℕ} {t ε : ℝ} {U : Set (Set X.F)}

theorem H_nonneg (G : Val E) : 0 ≤ X.H G := let ⟨_, p, h⟩ := X.absorbs 0; nonneg_of_mul_nonneg_right (by simpa using h G) p

theorem commute_x (φ : E) (s : X.F) : Commute (X.x φ) s := (Apart.of_fixed (X.smul_x · φ)).commute

@[simp] theorem ev_x (φ : E) : ev (X.x φ) = X.x φ := let ⟨_, e⟩ := exists_move_eq _ (X.x φ); e.trans (X.smul_x ..)

@[simp] theorem oddEmbedding_variety_scalar (φ : E) : od (X.x φ) = X.x φ := let ⟨_, e⟩ := exists_move_eq _ (X.x φ); e.trans (X.smul_x ..)

theorem finite_pad (D i) : (X.pad D i).Finite := ((X.finite_grid i D).image _).mul (X.finite_base i)

theorem pad_mono (h : ∀ G, D G ≤ D' G) : X.pad D i ⊆ X.pad D' i := mul_subset_mul_right (image_mono fun _ m => ⟨m.1, fun G => (m.2 G).trans (h G)⟩)

theorem x_mul_mem {z} (g : φ ∈ X.grid i) (m : z ∈ X.pad D i) (h : ∀ G : Val E, G φ + D G ≤ D' G) : X.x φ * z ∈ X.pad D' i := by
  obtain ⟨_, ⟨ψ, m, rfl⟩, p, b, rfl⟩ := m
  exact ⟨_, ⟨φ + ψ, ⟨add_mem g m.1, fun G => by grw [map_add, m.2 G, h]⟩, rfl⟩, p, b, by simp [AddChar.map_add_eq_mul, mul_assoc]⟩

theorem _root_.Grand.Variety.exists_cover_of [Module.Finite ℚ E] {H : Val E → ℝ} (absorbs : ∀ φ, ∃ c > 0, ∀ G : Val E, G φ ≤ c * H G)
    (D : Val E → ℝ) (p : 0 < t) : ∃ s : Finset E, (∀ φ ∈ s, ∀ G : Val E, G φ ≤ D G) ∧
    ∀ ψ, (∀ G : Val E, G ψ ≤ D G) → ∃ φ ∈ s, ∀ G : Val E, G (ψ - φ) ≤ t * H G := by
  let b := Module.finBasis ℚ E
  let f k : Val E := (Rat.castHom ℝ).toAddMonoidHom.comp (b.coord k).toAddMonoidHom
  choose c c0 h using absorbs
  obtain ⟨δ, q, l⟩ := exists_pos_mul_lt p (∑ k, (c (b k) + c (-b k)))
  have bdd : (fun φ k => f k φ) '' {φ | ∀ G : Val E, G φ ≤ D G} ⊆ Icc (fun k => -D (-f k)) fun k => D (f k) := by
    rintro _ ⟨φ, m, rfl⟩; exact ⟨fun k => neg_le.1 (m (-f k)), fun k => m (f k)⟩
  obtain ⟨S, sub, fin, near⟩ := exists_subset_image_finite_and.1 (Metric.finite_approx_of_totallyBounded (isCompact_Icc.totallyBounded.subset bdd) δ q)
  refine ⟨fin.toFinset, fun φ m => sub (fin.mem_toFinset.1 m), fun ψ m => ?_⟩
  obtain ⟨_, ⟨φ, m, rfl⟩, d⟩ := mem_iUnion₂.1 (near ⟨ψ, m, rfl⟩)
  refine ⟨φ, fin.mem_toFinset.2 m, fun G => ?_⟩
  have z : 0 ≤ H G := nonneg_of_mul_nonneg_right (by simpa using h 0 G) (c0 0)
  grw [← b.sum_repr (ψ - φ), map_sum, ← l.le, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  have u : |(b.repr (ψ - φ) k : ℝ)| ≤ δ := by simpa [f, Real.dist_eq] using (dist_le_pi_dist _ _ k).trans d.le
  have v : |G (b k)| ≤ (c (b k) + c (-b k)) * H G := by
    have := h (-b k) G; rw [map_neg] at this
    exact abs_le.2 ⟨by nlinarith [c0 (b k)], by nlinarith [c0 (-b k), h (b k) G]⟩
  grw [map_rat_smul, Rat.smul_def, le_abs_self (_ * G _), abs_mul, u, v]; linarith

theorem exists_cover (D : Val E → ℝ) (p : 0 < t) : ∃ s : Finset E, (∀ φ ∈ s, ∀ G : Val E, G φ ≤ D G) ∧
    ∀ ψ, (∀ G : Val E, G ψ ≤ D G) → ∃ φ ∈ s, ∀ G : Val E, G (ψ - φ) ≤ t * X.H G := have := X.finite; exists_cover_of X.absorbs D p

theorem exists_pad_subset (D : Val E → ℝ) : ∃ n : ℕ, 0 < n ∧ ∀ i, X.pad D i ⊆ X.pad ((n : ℝ) • X.H) i := by
  obtain ⟨s, -, h⟩ := X.exists_cover D one_pos
  choose c p k using X.absorbs
  refine ⟨⌈∑ φ ∈ s, c φ⌉₊ + 1, by simp, fun i => mul_subset_mul_right (image_mono fun ψ m => ⟨m.1, fun G => ?_⟩)⟩
  obtain ⟨φ, m, l⟩ := h ψ m.2
  have := (Finset.single_le_sum (fun φ _ => (p φ).le) m).trans (Nat.le_ceil _)
  have := l G
  simp only [map_sub, Pi.smul_apply, smul_eq_mul, Nat.cast_succ] at *; nlinarith [k φ G, X.H_nonneg G]

theorem tendsto_sections {α : Type*} {l : Filter α} {N : α → Set X.F} : Tendsto N l (X.sections D) ↔
    (∀ᶠ a in l, (N a).Finite) ∧ ∀ t > 0, ∀ ε > 0, ∀ᶠ a in l, ∀ᶠ i in late, X.defect D t (N a) i ≤ ε := by
  simp only [sections, tendsto_inf, tendsto_iInf, tendsto_principal, mem_ofPred]

theorem eventually_finite (D) : ∀ᶠ N in X.sections D, N.Finite := (X.tendsto_sections.1 tendsto_id).1

theorem exists_excess_le (D' : Val E → ℝ) (p : 0 < t) : ∃ m : ℕ, ∀ᶠ i in late, ∀ D N,
    excess K (X.κ i) (tens N (X.pad D' i)) (od '' X.pad (D + D' + (2 * t) • X.H) i) ≤ m * X.defect D t N i := by
  obtain ⟨s, sub, h⟩ := X.exists_cover D' p
  refine ⟨s.card, ((eventually_all_finset s).2 fun φ _ => X.mem_grid φ).mono fun i g D N => ?_⟩
  refine (excess_mono le_rfl (S' := ⋃ φ ∈ s, (X.x φ * ·) '' tens N (X.pad (t • X.H) i)) (tens_subset.2 ?_) subset_rfl).trans <| (excess_biUnion ..).trans <|
    (Finset.sum_le_card_nsmul _ _ (X.defect D t N i) fun φ m => (excess_mono le_rfl subset_rfl ?_).trans (excess_lmul ..)).trans (by simp)
  · rintro z n _ ⟨_, ⟨ψ, m, rfl⟩, b, j, rfl⟩
    obtain ⟨φ, k, l⟩ := h ψ m.2
    refine mem_biUnion k ⟨_, mul_mem_tens n ⟨_, ⟨ψ - φ, ⟨sub_mem m.1 (g φ k), l⟩, rfl⟩, b, j, rfl⟩, ?_⟩
    simp only [map_mul, oddEmbedding_variety_scalar, (X.commute_x φ (ev z)).left_comm, ← mul_assoc (X.x φ), ← AddChar.map_add_eq_mul, add_sub_cancel]
  · rintro _ ⟨_, ⟨z, j, rfl⟩, rfl⟩
    exact ⟨_, X.x_mul_mem (g φ m) j fun G => by dsimp; linarith [sub φ m G], by simp⟩

theorem eventually_excess (D D' : Val E → ℝ) (p : 0 < t) (q : 0 < ε) :
    ∀ᶠ N in X.sections D, ∀ᶠ i in late, excess K (X.κ i) (tens N (X.pad D' i)) (od '' X.pad (D + D' + t • X.H) i) ≤ ε := by
  obtain ⟨m, h⟩ := X.exists_excess_le D' (half_pos p)
  obtain ⟨δ, z, l⟩ := exists_pos_mul_lt q m
  filter_upwards [(X.tendsto_sections.1 tendsto_id).2 _ (half_pos p) δ z] with N k
  filter_upwards [h, k] with i h k
  grw [← l.le, ← k, id, ← h, mul_div_cancel₀ _ two_ne_zero]

theorem eventually_basis (h : U ∈ X.sections D) : ∀ᶠ t in 𝓝[>] 0, ∃ ε > 0, ∀ N : Set X.F, N.Finite → (∀ᶠ i in late, X.defect D t N i ≤ ε) → N ∈ U := by
  have : Tendsto id ((𝓝[>] (0 : ℝ)).bind fun t => (𝓝[>] (0 : ℝ)).bind fun ε => 𝓟 {N : Set X.F | N.Finite ∧ ∀ᶠ i in late, X.defect D t N i ≤ ε})
      (X.sections D) := by
    simp only [tendsto_sections, eventually_bind, eventually_principal]
    refine ⟨by simp +contextual, fun s p ε q => ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (half_pos p)] with t ⟨z, l⟩
    obtain ⟨m, h⟩ := X.exists_excess_le (s • X.H) z
    obtain ⟨δ, z, k⟩ := exists_pos_mul_lt q m
    filter_upwards [Ioc_mem_nhdsGT z] with η e N n
    filter_upwards [h, n.2] with i h n
    grw [← k.le, ← e.2, ← n, ← h]
    exact excess_mono le_rfl subset_rfl (image_mono (X.pad_mono fun G => by dsimp; nlinarith [X.H_nonneg G]))
  replace := this.eventually (p := (· ∈ U)) h
  simp only [eventually_bind, eventually_principal] at this
  exact this.mono fun t h => (h.and self_mem_nhdsWithin).exists.imp fun ε h => ⟨h.2, fun N f e => h.1 N ⟨f, e⟩⟩

theorem exists_basis (h : U ∈ X.sections D) : ∃ t > 0, ∃ ε > 0, ∀ N : Set X.F, N.Finite → (∀ᶠ i in late, X.defect D t N i ≤ ε) → N ∈ U :=
  (eventually_mem_nhdsWithin.and (X.eventually_basis h)).exists

instance : (X.sections D).IsCountablyGenerated := by
  convert (inferInstance : (𝓟 {N : Set X.F | N.Finite} ⊓
    ⨅ (n : ℕ) (m : ℕ), 𝓟 {N | ∀ᶠ i in late, X.defect D (1 / (n + 1)) N i ≤ 1 / (m + 1)}).IsCountablyGenerated)
  refine le_antisymm (inf_le_inf_left _ (le_iInf₂ fun n m => iInf₂_le_of_le _ Nat.one_div_pos_of_nat (iInf₂_le_of_le _ Nat.one_div_pos_of_nat le_rfl))) fun U h => ?_
  obtain ⟨n, ε, p, h⟩ := ((tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall fun _ => Nat.one_div_pos_of_nat⟩).eventually
    (X.eventually_basis h)).exists
  obtain ⟨m, l⟩ := exists_nat_one_div_lt p
  exact mem_inf_of_inter (mem_principal_self _) (mem_iInf_of_mem n (mem_iInf_of_mem m (mem_principal_self _))) fun N k =>
    h N k.1 (k.2.mono fun _ k => k.trans l.le)

theorem sections_mono : Monotone X.sections := fun _ _ h => X.tendsto_sections (N := id) |>.2 ⟨X.eventually_finite _, fun t p ε q =>
  ((X.tendsto_sections.1 tendsto_id).2 t p ε q).mono fun _ k => k.mono fun _ =>
    (excess_mono le_rfl subset_rfl (image_mono (X.pad_mono fun G => add_le_add (h G) le_rfl))).trans⟩

theorem eventually_mem_sections (h : U ∈ X.sections D) : ∀ᶠ t : ℝ in 𝓝[>] 0, U ∈ X.sections (D + t • X.H) := by
  obtain ⟨s, p, ε, q, h⟩ := X.exists_basis h
  filter_upwards [Ioo_mem_nhdsGT (half_pos p)] with t l
  filter_upwards [X.eventually_finite _, X.eventually_excess _ (s • X.H) (half_pos p) q] with N f e
  exact h N f (e.mono fun i => (excess_mono le_rfl subset_rfl (image_mono (X.pad_mono fun G => by dsimp; nlinarith [X.H_nonneg G, l.2]))).trans)

theorem _root_.Grand.Variety.excess_tens_copy {F : Type} [OpField F] [Consts K F] {Λ} (g : 𝔖) (N A B : Set F) :
    excess K Λ (tens ((g • ·) '' N) A) (od '' B) = excess K Λ (tens N A) (od '' B) := by
  have a (s : F) : GaussianFoundations.TestsBoundedBy.spare g • ev s = ev (g • s) := (move_smul _ (by simp) s).symm
  have b (s : F) : GaussianFoundations.TestsBoundedBy.spare g • od s = od s := smul_move (by simp) s
  rw [← excess_copy (GaussianFoundations.TestsBoundedBy.spare g) (tens N A)]
  simp only [tens_eq, image_image2, image2_image_left, image_image, smul_mul', a, b]

theorem eventually_span (h : U ∈ X.sections D) : ∀ᶠ N in X.sections D, ∀ (g : 𝔖) N', N'.Finite → (g • ·) '' N' ⊆ span Kᵐᵒᵖ N → N' ∈ U := by
  obtain ⟨t, p, ε, q, h⟩ := X.exists_basis h
  filter_upwards [(X.tendsto_sections.1 tendsto_id).2 t p ε q] with N e g N' f s
  exact h N' f (e.mono fun i => ((excess_tens_copy g ..).ge.trans (excess_le_of_span (tens_subset_span s subset_span) subset_span)).trans)

theorem tendsto_union : Tendsto (fun p => p.1 ∪ p.2) (X.sections D ×ˢ X.sections D) (X.sections D) := by
  obtain ⟨f, h⟩ := X.tendsto_sections.1 (tendsto_id (x := X.sections D))
  refine X.tendsto_sections.2 ⟨(f.prod_mk f).mono fun _ h => h.1.union h.2, fun t p ε q => ?_⟩
  filter_upwards [(h t p _ (half_pos q)).prod_mk (h t p _ (half_pos q))] with N ⟨a, b⟩
  filter_upwards [a, b] with i a b
  rw [defect, tens_eq, image2_union_left, ← tens_eq, ← tens_eq]
  exact (excess_union ..).trans ((add_le_add a b).trans (by simp))

theorem x_mem_sections (l : ∀ G : Val E, G φ ≤ D G) (h : U ∈ X.sections D) : {X.x φ} ∈ U := by
  obtain ⟨t, p, ε, q, h⟩ := X.exists_basis h
  refine h _ (by simp) ((X.mem_grid φ).mono fun i g => (excess_eq_zero (tens_subset.2 ?_)).trans_le q.le)
  rintro _ rfl z m
  exact subset_span ⟨_, X.x_mul_mem g m fun G => by dsimp; nlinarith [X.H_nonneg G, l G], by simp⟩

theorem one_mem_sections (h : U ∈ X.sections 0) : 1 ∈ U := by simpa [singleton_one] using X.x_mem_sections (φ := 0) (by simp) h

theorem eventually_mul (h : U ∈ X.sections (D + D')) : ∀ᶠ N in X.sections D, ∀ᶠ N' in X.sections D', N * N' ∈ U := by
  obtain ⟨t, p, ε, q, h⟩ := X.exists_basis h
  filter_upwards [X.eventually_finite _, X.eventually_excess D (D' + t • X.H + (t / 2) • X.H) (half_pos p) (half_pos q)] with N f a
  obtain ⟨δ, z, l⟩ := exists_pos_mul_lt (half_pos q) f.toFinset.card
  filter_upwards [X.eventually_finite _, X.eventually_excess D' (t • X.H) (half_pos p) z] with N' f' b
  refine h _ (f.mul f') ((a.and b).mono fun i ⟨a, b⟩ => (excess_triangle _ (tens N (X.pad (D' + t • X.H + (t / 2) • X.H) i)) _).trans <|
    (add_le_add (le_trans ?_ l.le) (le_trans ?_ a)).trans (by simp))
  · refine (excess_mono le_rfl (S' := ⋃ s ∈ f.toFinset, (ev s * ·) '' tens N' (X.pad (t • X.H) i)) (tens_subset.2 ?_) subset_rfl).trans <|
      (excess_biUnion ..).trans <| (Finset.sum_le_card_nsmul _ _ δ fun s m => ((excess_mono le_rfl subset_rfl ?_).trans (excess_lmul ..)).trans b).trans (by simp)
    · rintro _ ⟨s, m, s', m', rfl⟩ z n; exact mem_biUnion (f.mem_toFinset.2 m) ⟨_, mul_mem_tens m' n, by simp [mul_assoc]⟩
    · rintro _ ⟨_, ⟨z, n, rfl⟩, rfl⟩; exact mul_mem_tens (f.mem_toFinset.1 m) n
  · exact excess_mono le_rfl subset_rfl (image_mono (X.pad_mono fun G => by dsimp; linarith))

theorem Axioms.tendsto_pad {X : Pads K E} (h : X.Axioms) (D) : Tendsto (X.pad D) late (X.sections D) := by
  refine X.tendsto_sections.2 ⟨.of_forall (X.finite_pad D), fun t p ε q => ?_⟩
  filter_upwards [h.narrow.eventually (X.eventually_excess 0 (D + t • X.H) p q)] with n h
  filter_upwards [h, (X.finite_grid n D).eventually_all.2 fun φ _ => X.mem_grid φ] with i h g
  refine (excess_mono le_rfl (tens_subset.2 ?_) (image_mono (X.pad_mono fun G => by dsimp; linarith))).trans h
  rintro _ ⟨_, ⟨φ, m, rfl⟩, b, j, rfl⟩ z k
  exact mem_tens.2 ⟨b, j, _, X.x_mul_mem (g φ m) k fun G => add_le_add (m.2 G) le_rfl, by simp [← mul_assoc, (X.commute_x φ (ev b)).eq]⟩

end Grand.Variety.Pads
