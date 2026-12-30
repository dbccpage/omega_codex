import Gln.GaussianModel.AllRanks.ShtukaField.Cone.Cover
import Gln.GaussianModel.AllRanks.ShtukaField.Cone.Subquotients
import Gln.GaussianModel.AllRanks.Line.AdelicCoordinates
import Gln.GaussianModel.Foundations.Orbits.LinearAlgebra

noncomputable section

namespace Grand.Conjugates
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology 𝔸 Far Finset
open RankTwoForms.Planes hiding Frame
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {L Ω : Lin} [World L] [Tensor Ω] {I : Type} [Fintype I]

omit [Fintype I] in
theorem finsetInf_sup {K : I → Ω.Sub Unit} {Y : Ω.Sub Unit} (i : ∀ a, Indep (K a) Y) (s : Finset I) : (s.inf fun a => K a ⊔ Y) = s.inf K ⊔ Y := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ h => simpa only [inf_cons, h, Lin.Sub.pow_unit] using (inf_sup_pow (i a) (X' := s.inf K) ((Apart Y).finsetInf fun a _ => i a)).symm

variable (L I) in
@[reducible] def boxTest : RankTest (Const L) Bool I :=
  ⟨⟨I ⊕ I, Bool, Sum.isLeft, fun b => b, Sum.elim id id⟩, ((⊤ : (Const L).Sub Unit).map (.pull fun _ : I => ())).comap (.fst + .snd)⟩

theorem value_boxTest [Nonempty I] (j : SitedFieldEmbedding (Const L) Ω) {T : Bool → I → Ω.Sub Unit} {S} {π : Equiv.Perm Site} (d : Disjoint S (π '' S)) (o : ∀ b q, On S (T b q)) :
    (boxTest L I).value j T = rk (univ.inf fun q => T true q ⊔ perm π (T false q)) + ∑ q, rk (T true q) * rk (T false q) := by
  have i (a b) := On.indep (o true a) (On.image (o false b) π) d
  let K := Sum.elim (T true) (perm π <| T false ·)
  have e : (fun s : I ⊕ I => perm (cond s.isLeft 1 π) ((boxTest L I).kernels T s)) = K := by funext s; cases s <;> simp [K, Layout.kernels]
  have placed : Placed ∅ Sum.isLeft K := ⟨fun | .inl q => On.mono (o true q) (by simp) | .inr q => On.mono (On.image (o false q) π) (by simp), by
    rintro (a | a) (b | b) n; exacts [(n rfl).elim, i a b, (i b a).symm, (n rfl).elim]⟩
  have sum : (directSumSub₂ K).map (.fst + .snd) = directSumSub₂ fun q => T true q ⊔ perm π (T false q) := by
    ext x; simp only [Lin.Sub.mem_map, mem_directSumSub₂, Lin.Sub.mem_sup]
    refine ⟨fun ⟨y, m, e⟩ q => ⟨_, m (.inl q), _, m (.inr q), by ext; simp [← e]⟩, fun h => ?_⟩
    choose a u b v e using h
    exact ⟨Sum.elim (a · ()) (b · ()), Sum.rec u v, funext fun q => by simpa using congrFun (e q) ()⟩
  have diag (M : I → Ω.Sub Unit) : rk (directSumSub₂ M ⊓ (⊤ : Ω.Sub Unit).map (.pull fun _ => ())) = rk (univ.inf M) := by
    rw [← rk_map_eq (X := univ.inf M) (f := .pull fun _ : I => ()) fun x _ h => funext fun _ => by simpa using congrFun h (Classical.arbitrary I)]
    congr 1; ext x; simp; aesop
  have := Orbits.excess_comap₂ (.fst + .snd) (directSumSub₂ K) ((⊤ : Ω.Sub Unit).map (.pull fun _ => ()))
  rw [Tangent.rankExcess_eq_sub_inf, Tangent.rankExcess_eq_sub_inf, sum, diag, rk_directSumSub, rk_directSumSub, Fintype.sum_sum_type] at this
  rw [RankTest.value, ← solCount_perm _ _ _ (cond · 1 π), e, Hom.map_comap, Hom.map_map, show j ⊤ = (⊤ : Ω.Sub Unit) by simp, placed.solCount_eq (by in_class)]
  have r := sum_congr rfl fun q (_ : q ∈ univ) => rk_sup_add_inf (T true q) (perm π (T false q))
  simp only [(i _ _).rk_inf, sum_add_distrib, Emb.rk_eq, K, Sum.elim_inl, Sum.elim_inr] at r this; linarith

theorem inf_model_eq_bot [Nonempty I] {W : AllFields τ L} {Q : Width τ} [Q.Linear] (F : RankTwoForms.Planes.Frame W Q) {α : Type} {S : Finset α} {s : α → Qbar} (inj : s.Injective)
    {o : I → α → ℝ} (d : ∀ t a b, o a t ≠ 0 → o b t ≠ 0 → a = b) (big : 1 ≤ ∑ a, ∑ t ∈ S, o a t) : (univ.inf fun a => F.model 1 S s (o a)) = ⊥ := by
  have mem (ψ y) : y ∈ F.model 1 S s ψ ↔ _ := F.mem_model_iff (by simp) fun _ _ _ _ n => by simpa using inj.ne n
  have z : F.model 1 S s (∑ a, o a ·) = ⊥ := rk_eq_zero.1 ((F.rk_model_eq (by simp) ..).trans (max_eq_right (by
    rw [min_self, sub_nonpos]; exact (big.trans_eq sum_comm).trans (sum_le_sum fun _ _ => le_sup_left))))
  refine bot_unique (z ▸ fun y m => ?_)
  have h (a) := (mem _ _).1 (Finset.inf_le (f := fun a => F.model 1 S s (o a)) (mem_univ a) m)
  refine (mem _ _).2 ⟨(h (Classical.arbitrary I)).1, fun t k => ?_⟩
  by_cases! e : ∀ a, o a t = 0
  · simpa only [e, sum_const_zero] using (h (Classical.arbitrary I)).2 t k
  obtain ⟨a, e⟩ := e
  rw [Fintype.sum_eq_single a fun b n => by_contra fun z => n (d t b a z e)]; exact (h a).2 t k

theorem inf_grid_eq_bot [Nonempty I] {W : AllFields τ L} {Q : Width τ} [Q.Linear] (F : RankTwoForms.Planes.Frame W Q) {α : Type} {S : Finset α} {s : α → Qbar} (inj : s.Injective)
    {f : I → α → ℝ} (f0 : ∀ a z, 0 ≤ f a z) (apart : ∀ t a b, f a t ≠ 0 → f b t ≠ 0 → a = b) {m r : ℝ} (m0 : 0 ≤ m) (r0 : 0 < r) (big : ∀ a, m ≤ ∑ z ∈ S, f a z)
    (many : r ≤ Fintype.card I * m * m) {π : Equiv.Perm Site} (d : Disjoint F.sites (π '' F.sites)) : (univ.inf fun q : I × I =>
      F.model 1 (S ×ˢ S) (s ·.1) (fun t => f q.1 t.1 * f q.2 t.2 / r) ⊔ perm π (F.model 1 (S ×ˢ S) (s ·.2) fun t => f q.1 t.1 * f q.2 t.2 / r)) = ⊥ := by
  classical
  obtain ⟨K, e⟩ : ∃ K : I → _, K = fun a => F.model 1 S s fun z => f a z * m / r := ⟨_, rfl⟩
  have bot : univ.inf K = ⊥ := by
    rw [e]
    refine inf_model_eq_bot F inj (fun z a b x y => apart z a b (left_ne_zero_of_mul (left_ne_zero_of_mul x)) (left_ne_zero_of_mul (left_ne_zero_of_mul y))) ?_
    simp only [← sum_div, ← sum_mul]
    grw [one_le_div r0, ← sum_le_sum fun a _ => big a]; simpa
  have i (a b) : Indep (K a) (perm π (K b)) := by rw [e]; exact On.indep F.on_model (On.image F.on_model π) d
  have z (a b) (t : α × α) : 0 ≤ f a t.1 * f b t.2 / r := div_nonneg (mul_nonneg (f0 ..) (f0 ..)) r0.le
  have all : (univ.inf fun q : I × I => K q.1 ⊔ perm π (K q.2)) = ⊥ := by
    rw [← univ_product_univ, inf_product_right]
    simp only [finsetInf_sup (i · _), bot, bot_sup_eq, ← Hom.map_finsetInf]; simp
  rw [eq_bot_iff, ← all]
  refine inf_mono_fun fun q _ => sup_le_sup ?_ ((perm π).mono ?_)
  · rw [e, ← F.model_merge (S := S) (s := s) (f := Prod.fst) (by simp) (by simp +contextual) fun t _ => z _ _ t]
    refine F.model_mono (by simp) le_rfl fun z m => ?_
    have := f0 q.1 z
    grw [big q.2]; simp [sum_filter, sum_product_right, m, mul_sum, sum_div]
  · rw [e, ← F.model_merge (S := S) (s := s) (f := Prod.snd) (by simp) (by simp +contextual) fun t _ => z _ _ t]
    refine F.model_mono (by simp) le_rfl fun z m => ?_
    have := f0 q.2 z
    grw [big q.1, mul_comm]; simp [sum_filter, sum_product, m, sum_mul, sum_div]

theorem exists_apart (χ : ContinuousProfile 1) : ∃ v : ℕ → Fin 1 → 𝔸, ∀ u a b, χ (u + v a) ≠ 0 → χ (u + v b) ≠ 0 → a = b := by
  have far (x) : ∀ᶠ y in cocompact _, ∀ u, χ (u + x) ≠ 0 → χ (u + y) ≠ 0 → False := mem_of_superset
    ((IsCompact.prod χ.hasCompactSupport χ.hasCompactSupport).image (f := fun p => p.2 - p.1 + x) (by fun_prop)).compl_mem_cocompact
      fun y m u a b => m ⟨(u + x, u + y), ⟨subset_tsupport χ a, subset_tsupport χ b⟩, by simp⟩
  obtain ⟨v, -, h⟩ := exists_seq_of_forall_finset_exists (fun _ => True) _ fun s _ => ((eventually_true _).and (s.eventually_all.2 fun x _ => far x)).exists
  exact ⟨v, fun u a b x y => le_antisymm (not_lt.1 (h _ _ · u y x)) (not_lt.1 (h _ _ · u x y))⟩

theorem exists_grid (W : AllFields τ L) : ∃ A : ContinuousProfile 2, (∀ u, A u ∈ Set.Icc 0 1) ∧ ∀ w : Pos, ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (v : I → Fin 2 → 𝔸), ∀ᶠ X in atTop,
    ∀ π : Equiv.Perm Site, Disjoint (levels W).sites (π '' (levels W).sites) → (univ.inf fun q =>
      FarPoint.model W ⟨shrink 2 X, ![1, 0]⟩ w (A.shift (v q), w) ⊔ perm π (FarPoint.model W ⟨shrink 2 X, ![0, 1]⟩ w (A.shift (v q), w))) = ⊥ := by
  obtain ⟨χ, one, r⟩ := exists_cutoff (isCompact_singleton (x := (0 : Fin 1 → 𝔸)))
  obtain ⟨c, c0, mass⟩ := exists_between (χ.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (f := χ) (μ := MeasureTheory.volume) χ.hasCompactSupport (r · |>.1) (x := 0) (by simp [one]))
  let e (R : Type) : (Fin 1 → R) × (Fin 1 → R) ≃ (Fin 2 → R) := ⟨fun t => ![t.1 0, t.2 0], fun u => (fun _ => u 0, fun _ => u 1),
    fun _ => by simp [Prod.ext_iff, funext_iff], fun _ => by simp [funext_iff]⟩
  obtain ⟨A, val⟩ : ∃ A : ContinuousProfile 2, ∀ u, A u = χ (fun _ => u 0) * χ fun _ => u 1 := ⟨⟨⟨fun u => χ (fun _ => u 0) * χ fun _ => u 1, by fun_prop⟩,
    .of_support_subset_isCompact ((IsCompact.prod χ.hasCompactSupport χ.hasCompactSupport).image (f := fun t => ![t.1 0, t.2 0]) (by fun_prop)) fun u m =>
      ⟨(e 𝔸).symm u, ⟨subset_tsupport χ (left_ne_zero_of_mul m), subset_tsupport χ (right_ne_zero_of_mul m)⟩, (e 𝔸).apply_symm_apply u⟩⟩, fun _ => rfl⟩
  refine ⟨A, fun u => val u ▸ unitInterval.mul_mem (r _) (r _), fun w => ?_⟩
  obtain ⟨v, apart⟩ := exists_apart χ
  obtain ⟨N, many⟩ := exists_nat_ge (w / c ^ 2 : ℝ)
  refine ⟨Fin (N + 1) × Fin (N + 1), inferInstance, inferInstance, fun q => e 𝔸 (v q.1, v q.2), ?_⟩
  filter_upwards [eventually_gt_atTop 0, tendsto_shrink.eventually (eventually_even χ (sub_pos.2 mass))] with X X0 even π d
  let f (a : Fin (N + 1)) (z) := χ (address (shrink 1 X) z + v a)
  let S := univ.biUnion fun a : Fin (N + 1) => vectors (shrink 1 X) (χ.shift (v a))
  have mem {a z} (h : f a z ≠ 0) : z ∈ S := mem_biUnion.2 ⟨a, mem_univ a, mem_vectors.2 h⟩
  have big (a) : c * X ≤ ∑ z ∈ S, f a z := by
    have := (abs_lt.1 (even (v a))).1
    rw [finsum_eq_sum_of_support_subset (f a) fun _ => mem, density_shrink X0, pow_one] at this
    exact (le_div_iff₀ X0).1 (by linarith)
  have ⟨w0, r0⟩ := And.intro w.2 (density_pos (shrink 2 X))
  let F := (levels W).frame (w * density (shrink 2 X))
  have eq (α a b) : FarPoint.model W ⟨shrink 2 X, α⟩ w (A.shift (e 𝔸 (v (a : Fin (N + 1)), v (b : Fin (N + 1)))), w) =
      F.model 1 (S ×ˢ S) (fun t => t.1 0 * α 0 + t.2 0 * α 1) fun t => f a t.1 * f b t.2 / (w * density (shrink 2 X)) := by
    have k (t) : A.shift (e 𝔸 (v a, v b)) (address (shrink 2 X) (e ℚ t)) = f a t.1 * f b t.2 := by
      rw [ContinuousProfile.shift_apply, val]; congr 2 <;> simp [funext_iff, address_shrink X0.ne', e]
    rw [FarPoint.model, FarPoint.frame_eq _ _ (S := (S ×ˢ S).map (e ℚ).toEmbedding), Acts.model_finsetMap, div_self w0.ne']
    · exact F.model_congr (fun _ _ => by simp [FarPoint.site, e]) fun t _ => congrArg (· / _) (k t)
    · exact (e ℚ).surjective.forall.2 fun t z => mem_map_of_mem _ (mem_product.2 ((mul_ne_zero_iff.1 (k t ▸ z)).imp mem mem))
  have := inf_grid_eq_bot F (s := fun z : Fin 1 → ℚ => z 0) (f := f) (fun _ _ => by simp [funext_iff]) (fun _ _ => (r _).1) (fun z a b x y => Fin.ext (apart _ _ _ x y))
    (by positivity) (mul_pos w0 r0) big (by grw [Fintype.card_fin, ← N.le_add_right 1, ← many, density_shrink X0]; exact le_of_eq (by field_simp))
    (π := π) (by rwa [Levels.sites_frame])
  simpa only [eq, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero, zero_add] using this

end Grand.Conjugates
