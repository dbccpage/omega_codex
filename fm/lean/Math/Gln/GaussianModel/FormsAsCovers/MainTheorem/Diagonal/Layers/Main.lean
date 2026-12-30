import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Layers.FactorFlag

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.Layers

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Topology Set
open Grand.Variety hiding Term
open QuaternionForms hiding red ulim
open FormsAsCovers.Blur.Diagonal (Label translate)
open FormsAsCovers.Summit.Diagonal.True (Fibred Amalgam Legs tensAll)
open Submodule (span subset_span span_le span_mono)
open scoped Pointwise Grand.Volume

variable {L : Lin} [World L] [Arith L] {n d : ℕ} [HasField n] [NeZero n] {𝓖 : Grand.Setting L n} {P ι : Type} [Divisors P] {X : Model P d} [Fintype ι]
  {β 𝔻 : Set (Label n)} {F₀ : Set (Op (Sht (matrices L) n))} {B : Fibred 𝓖 X ι} (two : 2 ≤ frank n)

local notation "𝔽" => Op (Sht (matrices L) n)
local notation "Ω" => ℕ × ℕ × ℕ

theorem excess_one {K F : Type} [OpField K] [OpField F] [Consts K F] : excess K 1 (1 : Set F) ∅ = 1 := excess_le_one.antisymm <| le_excess fun y r p h =>
  le_of_forall_pos_le_add fun ε q => by
    rw [Submodule.span_empty, bot_sup_eq, one_mul] at h
    obtain ⟨w, small, sub⟩ := Seeds.exists_absorb finite_one (h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg p).2 (lt_add_of_pos_right r q)))
    obtain ⟨a, x, d⟩ := Seeds.mem_share.1 (sub (subset_span (Set.one_mem_one (α := F))))
    linarith [Seeds.norm_le_of_dvd x, Seeds.norm_le_of_dvd d, norm_sub_norm_le 1 a, norm_one (α := F)]

theorem copy_rest (i) (γ : 𝔖) : ∀ a ∈ B.T.rest i, γ • a ∈ B.T.rest i := by
  rintro _ ((⟨a, rfl⟩ | ⟨a, rfl⟩) | m)
  · exact .inl (.inl ⟨_, map_smul ..⟩)
  · exact .inl (.inr ⟨a, (B.T.scalar ..).symm⟩)
  obtain ⟨j, ne, a, rfl⟩ := mem_iUnion₂.1 m
  exact .inr (mem_iUnion₂.2 ⟨j, ne, _, map_smul ..⟩)

include two in
theorem tendsto_excess_tens_image {α : Type} {l : Filter α} {i} {A : α → Set 𝔽} {Z : α → Set X.F} {μ κ : α → ℝ} (h : ∀ a, ((A a).Finite ∧ 0 < μ a) ∧ (Z a).Finite ∧ 0 < κ a ∧ Z a ⊆ True.field (B.T.rest i))
    (x : Tendsto (fun a => excess (Legs 𝓖) (μ a) (A a) ∅) l (𝓝 1)) (y : Tendsto (fun a => excess B.L (κ a) (Z a) ∅) l (𝓝 1)) :
    Tendsto (fun a => excess B.L (κ a * (μ a / 2)) (tens (Z a) (B.T.f i '' A a)) ∅) l (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa only [sub_self, zero_div, sub_zero] using x.sub ((y.const_sub 1).div_const (1 - 2⁻¹))) tendsto_const_nhds
    (fun a => sub_le_iff_le_add.2 ?_) fun _ => excess_le_one
  obtain ⟨⟨f, p⟩, g, q, sub⟩ := h a
  obtain ⟨γ, e⟩ := exists_comm (f.image (B.T.f i)) g
  refine (B.T.le_excess_tens (True.isAmenable 𝓖 two) f g sub p q (t := 2⁻¹) (by norm_num)).trans_eq ?_
  rw [← excess_copy γ, e, image_empty]; congr 2; ring

theorem tens_field {i} {A Z : Set X.F} (a : A ⊆ True.field (B.T.rest i)) (z : Z ⊆ True.field (B.T.rest i)) : tens A Z ⊆ True.field (B.T.rest i) :=
  tens_subset.2 fun _ x _ y => mul_mem (True.copy_mem_field (copy_rest i) _ (a x)) (True.copy_mem_field (copy_rest i) _ (z y))

theorem factor_field {i j} (ne : j ≠ i) (A : Set 𝔽) : B.T.f j '' A ⊆ True.field (B.T.rest i) :=
  image_subset_iff.2 fun a _ => True.subset_field _ (.inr (mem_iUnion₂.2 ⟨j, ne, a, rfl⟩))

namespace Core

variable (𝕂 : Core B) (S : Amalgam B.L X.F) {R : True.Rep B.L X.F} (within : Fibred.Within R β) (count : F₀.Countable) (carries : ∀ i, Carries 𝓖 X β 𝔻 F₀ (B.T.f i))

include two in
theorem words (words : IsCofinal (Legs 𝓖) F₀) : Powers.Generates 𝕂.k (tensAll (𝕂.f · '' F₀) Finset.univ.toList) ∧
    ∀ s : Set 𝕂.K, s.Finite → ∀ η > 0, ∃ t : Finset 𝔽, ↑t ⊆ F₀ ∧ True.Under 𝕂.k η s (tensAll (𝕂.f · '' t) Finset.univ.toList) := by
  have rich {A : ℕ → Set 𝔽} {μ : ℕ → ℝ} (h : ∀ m, (A m).Finite ∧ 0 < μ m) (t : Tendsto (fun m => excess (Legs 𝓖) (μ m) (A m) ∅) atTop (𝓝 1)) (l : List ι) (nodup : l.Nodup) :
      (∀ i ∉ l, ∀ m, tensAll (B.T.f · '' A m) l ⊆ True.field (B.T.rest i)) ∧ Tendsto (fun m => excess B.L ((μ m / 2) ^ l.length) (tensAll (B.T.f · '' A m) l) ∅) atTop (𝓝 1) := by
    induction l with
    | nil => simp [tensAll, excess_one]
    | cons i l ih =>
      obtain ⟨sub, lim⟩ := ih nodup.of_cons
      exact ⟨fun j k m => tens_field (sub j (List.not_mem_of_not_mem_cons k) m) (factor_field (List.ne_of_not_mem_cons k).symm _),
        tendsto_excess_tens_image two (fun m => ⟨h m, True.finite_tensAll (fun _ => (h m).1.image _) l, pow_pos (half_pos (h m).2) _, sub i nodup.notMem m⟩) t lim⟩
  obtain ⟨base, eq⟩ := exists_factor_hom (𝕂.j.comp (emb 𝕂.k _)) _ 𝕂.base
  exact words (k := 𝕂.k) (f := 𝕂.f) (fun i => (exists_factor_hom ((𝕂.f i).comp (emb _ 𝔽)) _ (𝕂.legs i)).elim fun ψ e => ⟨ψ.toRingHom, e⟩) Finset.univ.toList
    (by simpa using 𝕂.generates) fun h t => tendsto_of_tendsto_of_tendsto_of_le_of_le (rich h t _ Finset.univ.nodup_toList).2 tendsto_const_nhds
      (fun m => le_of_eq_of_le (by simp [True.image_tensAll, image_image, 𝕂.eq]) (excess_image_le base.toRingHom 𝕂.j.toRingHom eq _ _)) fun _ => excess_le_one

theorem exists_restrict {φ : X.F →ₒ X.F} {u : ι → 𝔽 → 𝔽} (fix : ∀ c, φ (𝕂.j (emb 𝕂.k _ c)) = 𝕂.j (emb _ _ c)) (moves : ∀ i b, φ (B.T.f i b) = B.T.f i (u i b)) :
    ∃ ψ : 𝕂.K →ₒ 𝕂.K, ∀ a, φ (𝕂.j a) = 𝕂.j (ψ a) := exists_factor_hom (φ.comp 𝕂.j) 𝕂.j fun b => by
  induction 𝕂.generates b with
  | mem m => obtain ⟨i, b, rfl⟩ := mem_iUnion.1 m; exact ⟨𝕂.f i _, (𝕂.eq ..).trans ((moves i b).symm.trans (congrArg _ (𝕂.eq ..).symm))⟩
  | const c => exact ⟨_, (fix c).symm⟩
  | copy γ _ ih => exact ih.elim fun c e => ⟨γ • c, by simp only [map_smul, e]⟩
  | add _ _ x y => rw [map_add]; exact 𝕂.j.toRingHom.range.add_mem x y
  | mul _ _ x y => rw [map_mul]; exact 𝕂.j.toRingHom.range.mul_mem x y
  | inv _ e x => have e := map_mul_eq_one (φ.comp 𝕂.j) e; exact (True.isSub_range 𝕂.j.toRingHom).inv (u := ⟨_, _, mul_eq_one_comm.1 e, e⟩) x
  | lim _ t x => exact (True.isSub_range 𝕂.j.toRingHom).closed.mem_of_tendsto (((map_continuous (φ.comp 𝕂.j)).tendsto _).comp t) (.of_forall x)

attribute [local irreducible] Grand.Variety.tens

set_option maxHeartbeats 800000

include two within count carries

theorem exists_flags [Nonempty 𝔻] (l : List ι) (nodup : l.Nodup) : ∃ Q, IsConvex Q ∧ 0 ≤ Q ∧ ∀ ν > (0 : ℚ), ∃ C > 0, ∀ ε > 0, ∃ D, IsConvex D ∧ ∀ s : Finset 𝔽, ↑s ⊆ F₀ →
    ∃ k p M κ, 𝕂.HasFlag S R ε C D (tensAll (𝕂.f · '' F₀) l) p M κ k ∧ 𝕂.ContainsFactorSystem l ((ν : ℝ) • Q) M κ ∧ ∀ a, ∃ h : ι → 𝔻, ∀ φ : 𝕂.K →ₒ 𝕂.K,
      (∀ i ∈ l, ∀ b, φ (𝕂.f i b) = 𝕂.f i (translate (h i).1⁻¹ b)) → ∀ w ∈ tensAll (𝕂.f · '' s) l, (w, φ w) ∈ p a := by
  classical
  induction l with
  | nil =>
    have pos (_ : Ω) : (0 : ℝ) < 1 := one_pos
    have one {Z} : (𝕂.slights S R).Lim tripleUltrafilter (fun _ => 1) 1 (fun _ => block (𝕂.x S) 1 1 1) Z := fun δ p => .of_forall fun _ =>
      GradedSmallSetSystem.RankLeModuloRow.weaken (r := 1) ⟨zero_le_one, ∅, .empty, GradedSmallSetSystem.empty _, by
        rw [show block (𝕂.x S) 1 1 1 = {1} by simp [block, one_tens]]; exact (Rk_span_le_norm (a := 1) (by simp)).trans (by simp)⟩ p.le (by linarith)
    refine ⟨0, convex_zero, le_rfl, fun ν _ => ⟨1, one_pos, fun ε p => ⟨0, convex_zero, fun s _ => ⟨1, fun _ => {(1, 1)}, fun _ => 1, fun _ => 1, ⟨one_pos, fun _ _ => {1},
      fun _ => ⟨rfl, fun _ => ⟨finite_singleton _, singleton_subset_iff.2 ?_⟩⟩, ?_⟩, ⟨fun _ => 1, fun _ => 1, fun _ => ⟨le_rfl, subset_span, by simp⟩,
      by simpa using tendsto_consts X fun _ : Ω => ⟨1, map_one _⟩, by simpa [singleton_one, excess_one] using tendsto_const_nhds⟩, fun _ => ⟨Classical.arbitrary _, by simp [tensAll]⟩⟩⟩⟩⟩
    · have : Tendsto (fun _ : ℕ => {𝕂.j 1}) late (X.systems 0) := tendsto_consts X fun _ => ⟨1, by simp⟩
      exact AddSubgroup.subset_closure ⟨1, this, 1, this, funext fun _ => by simp⟩
    simp only [image_singleton, Pi.one_apply]
    exact ⟨by simp [tensAll], fun _ _ => .one, fun _ => finite_one, pos, by simpa using! one, fun _ (e : _ = _) => .of_span pos fun _ => by rw [e, map_one]; exact subset_span,
      0, 1, by simpa using p.le, by simp, fun _ _ => ⟨.of_span pos fun _ => tens_subset.2 (by simp [diffs]), one⟩⟩
  | cons i l ih =>
    obtain ⟨fresh, nodup⟩ := List.nodup_cons.1 nodup
    obtain ⟨⟨Q, c, z, ih⟩, Q', E, c', convex, U, sec, layers⟩ := And.intro (ih nodup) (carries i)
    refine ⟨_, Divisors.add_mem c c'.1, add_nonneg z c'.2, fun ν pν => ?_⟩
    obtain ⟨⟨C, pC, ih⟩, W, 𝒯, has, wide, tiny⟩ := And.intro (ih ν pν) (layers ν pν)
    obtain ⟨C', pC', new⟩ := exists_flag (𝕂 := 𝕂) (S := S) two within count i convex sec has wide tiny
    refine ⟨_, mul_pos pC pC', fun ε pε => ?_⟩
    obtain ⟨⟨D, c, ih⟩, D', c', new⟩ := And.intro (ih (ε / 2 / C') (by positivity)) (new (ε / 2 / C) (by positivity))
    refine ⟨_, Divisors.add_mem c c', fun s sub => ?_⟩
    obtain ⟨k, p, M, κ, ⟨pk, g, rows, flag⟩, ⟨A, V, inside, narrow, rich⟩, labels⟩ := ih s sub
    obtain ⟨k', h, M', A', V', κ', ⟨pk', g', rows', flag'⟩, inside', narrow', isRich_field₂⟩ := new s sub
    have both := flag.mul flag'
    rw [mul_div_cancel₀ _ pC.ne', div_mul_cancel₀ _ pC'.ne', add_halves] at both
    have eq (A Z) : 𝕂.j '' tens A (𝕂.f i '' Z) = tens (𝕂.j '' A) (B.T.f i '' Z) := by simp only [image_tens, image_image, 𝕂.eq]
    refine ⟨_, _, _, _, ⟨mul_pos pk pk', fun q a => image2 (fun u v m => ev (u m) * od (v m)) (g q (a / k')) (g' q (a % k')), fun q =>
      ⟨⟨1, by simpa using (rows q).1, 1, by simpa using (rows' q).1, funext fun _ => by simp⟩, fun a => ⟨((rows q).2 _).1.image2 _ ((rows' q).2 _).1,
        image2_subset_iff.2 fun _ x _ y => sums_mul (((rows q).2 _).2 x) (((rows' q).2 _).2 y)⟩⟩,
      cast (congrArg (GradedSmallSetSystem.IsFlag _ _ _ _ _ _ _ · _ _) (funext₂ fun _ _ => by simp only [tens_eq, image_image2, image2_image_left, image2_image_right])) both⟩,
      ⟨fun ω => tens (A ω) (𝕂.f i '' A' ω), fun ω => tens (V ω) (𝕂.f i '' V' ω), fun ω => ⟨tens_mono (inside ω).1 (image_mono (inside' ω).2.1),
        tens_subset_span (inside ω).2.1 (image_subset_iff.2 fun _ m => mem_span_image _ (𝕂.legs i) ((inside' ω).2.2 m)), fun j m =>
          eq .. ▸ tens_field ((inside ω).2.2 j (List.not_mem_of_not_mem_cons m)) (factor_field (List.ne_of_not_mem_cons m).symm _)⟩,
        by simpa only [eq, smul_add] using Model.systems_tens narrow narrow', ?_⟩, fun a => ?_⟩
    · refine (tendsto_excess_tens_image two (i := i) (fun ω => ⟨⟨(inside' ω).1, flag'.pos ω⟩, ((flag.frame ω).subset (inside ω).1).image _,
        div_pos (flag.pos ω) (by positivity), (inside ω).2.2 i fresh⟩) isRich_field₂ rich).congr fun ω => ?_
      rw [eq, div_mul_div_comm]; rfl
    obtain ⟨u, old⟩ := labels (a / k')
    refine ⟨Function.update u i (h (a % k')), fun φ e w m => ?_⟩
    obtain ⟨v, x, _, ⟨b, y, rfl⟩, rfl⟩ := mem_tens.1 m
    exact ⟨_, old φ (fun j m => by simpa [ne_of_mem_of_not_mem m fresh] using e j (.tail _ m)) v x, _, ⟨b, y, rfl⟩, by simp [e i (.head _)]⟩

theorem hasCertificates [Nonempty 𝔻] (words : IsCofinal (Legs 𝓖) F₀) {Λ : Set (X.F →ₒ X.F)} (labels : ∀ h : ι → 𝔻, ∃ φ ∈ Λ,
    (∀ c, φ (𝕂.j (emb 𝕂.k _ c)) = 𝕂.j (emb _ _ c)) ∧ ∀ i b, φ (B.T.f i b) = B.T.f i (translate (h i).1⁻¹ b)) :
    (Fibred.slight S R).HasCertificates 𝕂.K (range 𝕂.j) (range 𝕂.j) Λ := by
  obtain ⟨gen, under⟩ := 𝕂.words two words
  refine (𝕂.exists_flags two S within count carries _ (Finset.univ.nodup_toList)).imp fun Q ⟨c, z, flags⟩ => ⟨c, z, fun ν₀ p ε₀ pε₀ => ?_⟩
  obtain ⟨ε, pε, scale⟩ : ∃ ε > 0, ε₀ / 2 ^ (Finset.univ (α := ι)).toList.length = ε := ⟨_, by positivity, rfl⟩
  obtain ⟨ν, pν, lt⟩ := exists_pos_rat_lt p
  obtain ⟨C, pC, flags⟩ := flags ν pν
  obtain ⟨D, c, flags⟩ := flags (ε / 4) (by positivity)
  refine ⟨_, Divisors.add_mem c X.isConvex_first, fun s sub fin => ?_⟩
  obtain ⟨s, rfl⟩ := subset_range_iff_exists_image_eq.1 sub
  replace fin := fin.of_finite_image 𝕂.j.injective.injOn
  obtain ⟨t, sub, under⟩ := under _ (fin.insert 1) (ε / 4 / C) (by positivity)
  obtain ⟨k, p, M, κ, ⟨pk, g, rows, flag⟩, ⟨A, V, inside, narrow, rich⟩, pairs⟩ := flags t sub
  choose h pairs using pairs
  choose φ mem fix moves using fun a => labels (h a)
  choose ψ lift using fun a => 𝕂.exists_restrict (fix a) (moves a)
  obtain ⟨r, m, sr, sm, steps⟩ := flag.steps
  have row (a ω) := (flag.row ω a).tens (.image (flag.frame ω))
  have keeps {a} (l : a < k) (b) := GradedSmallSetSystem.keeps_of_generated (𝕂.same S) flag.pos (row a)
    (flag.total.mono (fun _ => tens_mono le_rfl (tens_mono (subset_iUnion₂_of_subset a l le_rfl) le_rfl)) fun _ => le_rfl) (fun _ => flag.kept l) (gen b)
  have later (a ω) := ((IsRow.iUnion (flag.row ω) (finite_Ioo a k)).tens (.image (flag.frame ω))).1
  choose! w small near using fun a (l : a < k) => GradedSmallSetSystem.Lim.fractions (φ := ψ a) (𝕂.same S) flag.pos (row a) (fun c => 𝕂.j.injective ((lift a _).symm.trans (fix a c))) (later a)
    (fun b => ⟨keeps l b, (GradedSmallSetSystem.Lim.biUnion flag.pos (finite_Ioo a k) fun c i => GradedSmallSetSystem.Lim.mono (keeps i.2 b) (fun _ => le_rfl) fun ω =>
      tens_mono le_rfl (tens_mono (subset_biUnion_of_mem (u := fun a => (· ω.2.1) '' g ω.1 a) i) le_rfl)).mono
        (fun _ => by simp only [tens_eq, image2_iUnion_left, image2_iUnion_right, le_rfl]) fun _ => le_rfl⟩) (steps a l).2
    ((steps a l).1.mono (fun _ => tens_mono (image_subset_iff.2 fun b m => ⟨_, pairs a (ψ a) (fun i _ b => 𝕂.j.injective (by simp [← lift, 𝕂.eq, moves])) b m, rfl⟩) le_rfl) fun _ => le_rfl) fin under
  refine ⟨k, fun a => ⟨_, mem a⟩, fun δ pδ => ?_⟩
  have pη : 0 < min δ (ε / 4 / k) := by positivity
  obtain ⟨q, all⟩ := (eventually_threefoldUltrafilter.1 ((finite_lt_nat k).eventually_all.2 fun a l => near a l _ (div_pos pη (Nat.cast_pos.2 pk)))).exists
  obtain ⟨p, all, clears⟩ := ((eventually_pair_iff_eventually_eventually.1 all).and ((finite_lt_nat k).eventually_all.2 fun a _ => eventually_clears (R := R) ((rows q).2 a).1 ((rows q).2 a).2 c pδ)).exists
  have poly {N} (h : IsRow (𝕂.x S) N) : N.Finite ∧ N ⊆ span 𝕂.Kᵐᵒᵖ (S.x '' range 𝕂.j) := range_comp S.x 𝕂.j ▸ h
  refine ⟨fun a => ⋃ _ : a < k, (· p) '' g q a, fun a => (poly (flag.row (q, p, 0) a)).imp (·.subset (by simp)) (iUnion_subset fun _ => ·),
    mem_iUnion.2 ⟨pk, 1, (rows q).1, rfl⟩, (Fibred.slight S R).mono pδ.le (by simp) (Fibred.slight S R).empty, fun a l => by simpa only [l, iUnion_true] using clears a l, fun U u => ?_⟩
  obtain ⟨u, all, good⟩ := (all.and (eventually_comap.1 ((narrow.eventually_mem (Model.systems_mono (smul_le_smul_of_nonneg_right lt.le z) u)).and
    (rich.eventually_const_le (sub_lt_self 1 pε₀))))).exists
  obtain ⟨narrow, rich⟩ := good (q, p, u) rfl
  choose! nonneg N row slight le using all
  have both := poly (N := ⋃ a ∈ Finset.range k, N a) ⟨(Finset.finite_toSet _).biUnion fun a m => (row a (by simpa using m)).1, iUnion₂_subset fun a m => (row a (by simpa using m)).2⟩
  refine ⟨_, ⟨_, narrow, image_subset_range .., image_subset_iff.2 fun _ m => mem_span_image _ 𝕂.base ((inside _).2.1 m), ?_⟩, _, div_pos (flag.pos _) (by positivity), rich,
    _, image_subset_range .., (flag.frame _).image 𝕂.j, image_mono (inside _).1, _, both.1, both.2,
    (Fibred.slight S R).mono (by simp [mul_div_cancel₀, pk.ne']) le_rfl ((Fibred.slight S R).biUnion _ fun a m => slight a (by simpa using m)), ?_⟩
  · rw [image_image, image_image]; exact image_subset_iff.2 fun _ m => mem_span_image (𝕂.x S) (fun c => ⟨_, (𝕂.same S c).symm⟩) ((inside _).2.1 m)
  replace le := (Finset.sum_le_sum fun a m => le a (Finset.mem_range.1 m)).trans (ENNReal.ofReal_sum_of_nonneg fun a m => nonneg a (Finset.mem_range.1 m)).ge
  refine le_trans (Finset.sum_le_sum fun a m => ?_) (le.trans (ENNReal.ofReal_le_ofReal ?_))
  refine Rk.mono (span_mono ?_) (span_mono (union_subset_union (Finset.subset_set_biUnion_of_mem m) ?_))
  · dsimp only; rw [image_image, image_image]
    exact tens_mono (image_congr fun b _ => congrArg (_ - S.y ·) (lift a b)).le (tens_mono (iUnion_subset fun _ => le_rfl) le_rfl)
  · dsimp only; rw [one_tens, image_image]
    exact image_mono (tens_mono (iUnion₂_subset fun b m => subset_iUnion₂_of_subset b (Ioo_subset_Ioc_self m) (subset_iUnion_of_subset m.2 le_rfl)) le_rfl)
  rw [← Finset.sum_mul, ← mul_comm_div ε₀, scale]
  refine mul_le_mul_of_nonneg_right ?_ (flag.pos _).le
  have : ∑ a ∈ .range k, w a * m a ≤ ε / 4 := by
    refine (Finset.sum_le_sum fun a i => mul_le_mul_of_nonneg_right (small a (by simpa using i)).2 ((steps a (by simpa using i)).2.nonneg flag.pos)).trans ?_
    grw [← Finset.mul_sum, sm.2, div_mul_cancel₀ _ pC.ne']
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [mul_div_cancel₀ _ (by positivity)]
  linarith [sr.2, (min_le_right δ _).trans (div_le_self (a := ε / 4) (by positivity) (Nat.one_le_cast.2 pk))]

end Core

variable (B) in
theorem exists_core {k : Type} [OpField k] (c : k →ₒ X.F) (base : range c ⊆ range (emb B.L X.F)) (const : range (emb X.k X.F) ⊆ range c) (legs : ∀ i a, B.T.f i (emb (Legs 𝓖) 𝔽 a) ∈ range c) :
    ∃ 𝕂 : Core B, range (𝕂.j <| emb 𝕂.k _ ·) = range c ∧ range 𝕂.j = True.field (range c ∪ ⋃ i, range (B.T.f i)) := by
  have swaps := (True.swaps_range X.k X.F).mono const
  obtain ⟨K, _, j, e⟩ := True.exists_subfield (s := range c ∪ ⋃ i, range (B.T.f i)) c swaps (subset_union_left.trans (True.subset_field _)) (by
    rintro g _ (⟨a, rfl⟩ | ⟨_, ⟨i, rfl⟩, a, rfl⟩)
    exacts [.inl ⟨_, map_smul ..⟩, .inr (mem_iUnion.2 ⟨i, _, map_smul ..⟩)])
  obtain ⟨b, eb⟩ := exists_factor_hom c j fun a => e.ge (True.subset_field _ (.inl ⟨a, rfl⟩))
  choose f ef using fun i => exists_factor_hom (B.T.f i) j fun a => e.ge (True.subset_field _ (.inr (mem_iUnion.2 ⟨i, a, rfl⟩)))
  let _ : Consts k K := ⟨b⟩
  have : Serves k K := True.Swaps.serves j (by simpa only [funext eb] using! swaps)
  refine ⟨⟨k, K, j, f, (ef · · |>.symm), fun a => base ⟨a, eb a⟩, fun i a => (legs i a).imp fun _ h => j.injective ((eb _).symm.trans (h.trans (ef ..))), fun a => ?_⟩,
    congrArg range (funext eb).symm, e⟩
  let R : Subring K := ⟨⟨⟨⟨{a | Powers.Generated k (⋃ i, range (f i)) a}, .mul⟩, map_one (emb k K) ▸ .const 1⟩, .add, map_zero (emb k K) ▸ .const 0⟩,
    fun h => by simpa using (Powers.Generated.const (-1)).mul h⟩
  obtain ⟨a', m, same⟩ := True.field_le (S := R.map j.toRingHom) ⟨(True.isometry_hom j.toRingHom).isClosedEmbedding.isClosedMap _ (IsSeqClosed.isClosed fun _ _ => .lim),
    fun {u} ⟨a, m, h⟩ => let ⟨t, k⟩ := (True.isSub_range j.toRingHom).inv ⟨a, h⟩; ⟨t, .inv m (j.injective (show j.toRingHom _ = _ by rw [map_mul, k, h]; simp)), k⟩⟩
    (by rintro _ (⟨a, rfl⟩ | ⟨_, ⟨i, rfl⟩, a, rfl⟩); exacts [⟨_, .const a, (eb a).symm⟩, ⟨_, .mem (mem_iUnion.2 ⟨i, a, rfl⟩), (ef i a).symm⟩]) (e.le ⟨a, rfl⟩)
  exact j.injective same ▸ m

include two in
theorem exists_cofinal (𝓖 : Grand.Setting L n) : ∃ F₀ : Set 𝔽, F₀.Countable ∧ IsCofinal (Legs 𝓖) F₀ :=
  let ⟨_, c, gen⟩ := (Blur.True.ground 𝓖).exists_generates 𝓖; exists_words (True.true_wide 𝓖 two) c gen

theorem Carries.map {P' : Type} [Divisors P'] {d'} {X' : Model P' d'} {f} (φ : X.F →ₒ X'.F)
    (keeps : ∀ Q, IsConvex Q ∧ 0 ≤ Q → ∃ Q', (IsConvex Q' ∧ 0 ≤ Q') ∧ ∀ t ≥ (0 : ℝ), Tendsto (φ '' ·) (X.systems (t • Q)) (X'.systems (t • Q'))) :
    Carries 𝓖 X β 𝔻 F₀ f → Carries 𝓖 X' β 𝔻 F₀ (φ.comp f)
  | ⟨R, Q, r, q, U, sec, h⟩ => by
    obtain ⟨⟨R', r', a⟩, Q', q', b⟩ := And.intro (keeps R r) (keeps Q q)
    refine ⟨R', Q', r', q', U, fun H c m => by simpa [Function.comp_def] using (b _ (abs_nonneg H)).comp (sec H c m), fun ν p => (h ν p).imp fun W => .imp fun 𝒯 ⟨l, w, t⟩ =>
      ⟨l, by simpa [Function.comp_def, image_image] using! (a ν (by positivity)).comp w, fun V v => ?_⟩⟩
    simpa only [show ∀ T, φ.comp f '' T = φ '' (f '' T) from image_comp φ f] using! t _ ((show Tendsto _ (X.systems 0) (X'.systems 0) by simpa using a 0 le_rfl) v)

set_option maxHeartbeats 800000 in
variable (P) in
theorem Layered.eventually_carries (h : Layered 𝓖) {P₀ : Type} [FormsAsCovers.Graph.Meets d P₀] {W : Counted P₀} (H : W.Fibres 𝓖 ι) (i)
    (const : ∀ c, H.f i (emb (Op 𝓖.factor.k.lin) (Op 𝓖.factor.F) c) ∈ range (emb W.K W.F)) : ∀ᶠ β in (𝓝 (1 : Label n)).smallSets, IsCompact β → β.Nonempty →
    ∀ ⦃𝔻⦄ ⦃F₀ : Set 𝔽⦄, β ⊆ closure 𝔻 → F₀.Countable → ∀ᶠ A in W.models, ∀ Y : A.Places P,
      (∀ t > (0 : ℚ), ∀ D, IsConvex D → ∀ a : ℕ → 𝔽, Tendsto (fun m => {H.f i (a m)}) late (Y.model.systems D) →
        Tendsto (fun m => {H.f i (OpHom.ofFEmb (Sht.flow _ n (Real.log t)) (a m))}) late (Y.model.systems ((t : ℝ) • D))) → Carries 𝓖 Y.model β 𝔻 F₀ (H.f i) := by
  obtain ⟨P₁, Q₁, N, 𝒯, p, q, below, count, layers⟩ := h
  have degree {Q} := H.transfer (fun 𝓕 σ => letI f := (emb (Op W.Ω) W.F).comp (OpHom.ofFEmb σ); 𝓕.d ≠ 0 → (∀ c, f (emb (Op 𝓕.k.lin) _ c) ∈ range (emb W.K W.F)) → ∀ {Q}, IsPolytope Q →
    ∃ R : Val W.E → ℝ, 0 ≤ R ∧ (∀ {A : W.Atlas} (Y : A.Places P), IsConvex (R ∘ Y.val)) ∧ ∀ t > (0 : ℚ), ∀ N, 𝓕.monos.Below N (Toric.points ((t : ℝ) • Q)) →
      ∀ᶠ A in W.models, ∀ Y : A.Places P, Tendsto (fun m => f '' N m) late (Y.model.systems ((t : ℝ) • R ∘ Y.val))) i (eventually_below P W _)
        (show 2 * frank n ≠ 0 by have := H.two; omega) const (Q := Q)
  have tiny := H.transfer (fun 𝓕 σ => ∀ 𝒯 : Set (Set (Op 𝓕.F)), 𝒯.Countable → ∀ᶠ A in W.models, ∀ Y : A.Places P, ∀ V ∈ Y.model.systems 0, ∃ δ > 0, ∀ T ∈ 𝒯,
    Variety.Cover.Tiny 𝓕.H δ T → (emb (Op W.Ω) W.F).comp (OpHom.ofFEmb σ) '' T ∈ V) i fun _ => eventually_tiny P W _
  obtain ⟨⟨R, r, cr, wide⟩, Q, z, cq, secs⟩ := And.intro (degree p) (degree q)
  let I := {x : Σ A : W.Atlas, A.Places P // ∀ t > (0 : ℚ), ∀ D, IsConvex D → ∀ a : ℕ → 𝔽, Tendsto (fun m => {H.f i (a m)}) late (x.2.model.systems D) →
    Tendsto (fun m => {H.f i (OpHom.ofFEmb (Sht.flow _ n (Real.log t)) (a m))}) late (x.2.model.systems ((t : ℝ) • D))}
  let U (x : I) : Widths 𝓖 := ⟨fun t => {a | 0 ≤ t ∧ Tendsto (fun m => {H.f i (a m)}) late (x.1.2.model.systems (t • Q ∘ x.1.2.val))},
    fun c p => ⟨p, (tendsto_consts x.1.2.model (const <| c ·)).mono_right (Model.systems_mono (smul_nonneg p fun _ => z _))⟩,
    fun a b => ⟨add_nonneg a.1 b.1, by simpa only [tens_eq, image2_singleton, map_mul, map_ev, map_oddEmbedding, add_smul] using Model.systems_tens a.2 b.2⟩,
    fun γ _ _ a => ⟨a.1, by simpa only [image_singleton, Pi.smul_apply, map_smul] using Model.systems_copy a.2 fun _ => γ⟩,
    fun p a => ⟨mul_nonneg (by positivity) a.1, by simpa only [mul_smul] using x.2 _ p _ (Divisors.smul_mem a.1 (cq _)) _ a.2⟩⟩
  have all := layers I (W.models.comap (·.1.1)) U fun t p c b => ((secs t p _ b).comap _).mono fun x h => (eventually_ge_atTop (t : ℝ)).mono fun _ l =>
    ⟨l.trans' (by positivity), by simpa using (h x.1.2).mono_right (Model.systems_mono (smul_le_smul_of_nonneg_right l fun _ => z _))⟩
  filter_upwards [all] with β all compact ne 𝔻 F₀ dense few
  filter_upwards [eventually_countable_forall.2 fun ν : {ν : ℚ // 0 < ν} => (eventually_comap.1 (all compact ne dense few ν ν.2)).and
    ((wide ν ν.2 _ (below ν ν.2)).and (tiny _ (count ν ν.2)))] with A h Y flows
  exact ⟨_, _, ⟨cr Y, fun _ => r _⟩, ⟨cq Y, fun _ => z _⟩, U ⟨⟨A, Y⟩, flows⟩, fun t _ m => (abs_of_nonneg m.1).symm ▸ m.2,
    fun ν p => ⟨_, _, (h ⟨ν, p⟩).1 _ rfl, (h ⟨ν, p⟩).2.1 Y, (h ⟨ν, p⟩).2.2 Y⟩⟩

end FormsAsCovers.Summit.Diagonal.Layers
