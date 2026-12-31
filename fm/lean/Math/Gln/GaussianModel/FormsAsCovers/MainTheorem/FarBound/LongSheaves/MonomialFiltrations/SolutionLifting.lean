import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.MonomialFiltrations.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.MultipleCovers.SecondAveragingBlocks

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Far.Supply

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Diagonal Pairing _root_.FormsAsCovers.Summit.Far.Second Double
open Subquotient₃ (ScaledKernel)
open Boxes (isConvex_add₂ isConvex_smul isConvex_nsmul isConvex_congr)
open scoped ENNReal NNReal

attribute [local instance] module_ambient_space

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

variable {P I : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {B : Diagonal.Base X} {D D' E H : P → ℝ} {l : Filter I} {wide : ℕ → Set (UltraPower X.F tripleUltrafilter)}
  {β β' : Set (X.self.Fn →ₒ X.self.Fn)} {F₀ : Subring X.F} {κ : Diagonal.Kernel B wide β F₀} {κ' : Diagonal.Kernel B wide β' F₀} {t t' : ℝ} {f : ScaledKernel κ t}

theorem hull_null {N : Native X} (L : N.Limit) {U V} (h : 𝔤 U V = 0) : 𝔤 (L.hull U D) (L.hull V D) = 0 :=
  (Gauge.iSup_eq_zero _).2 fun s => (Gauge.iSup_eq_zero _).2 fun m => nonpos_iff_eq_zero.1 <|
    (Gauge.anti_right _ (le_iSup₂_of_le s m le_rfl)).trans ((Gauge.map_le ..).trans ((L.gauge ..).trans h.le))

theorem Holds.last {K F Q J : Type} [OpField K] [OpField F] [Consts K F] {S : Boxes.Surface K F Q} {π : Boxes.Link S X} {𝓔 Z A R v} {lv : J → _} {N : Native X} {L : N.Limit}
    {x : Long.Stock π 𝓔 H Z lv L A R v} {B gen top W₀ W a c m g k k₁} (h : Holds x B gen top W₀ ((𝔤).closure W) a c m g k k₁) (large : IsLarge H) (j)
    (le : d • π.pull v⁺ + a + (lv j : ℝ) • H + H ≤ E) : 𝔤 (L.hull (x.rel (x.c ^ 2 * (x.m + x.m))) (x.a + x.c • Z + (lv j : ℝ) • H)) (L.hull W E) = 0 := by
  obtain ⟨w, i, -, T, sub, -, split⟩ := exists_narrow X x.convex.1 large (isConvex_nsmul x.convex.2.1 c)
  rw [h.numbers.1, h.numbers.2.1]
  exact null_mono (hull_null L ((Gauge.le_closure_iff _).1 le_rfl)) ((LatticeTranslates.spanned_mono (sub_nonneg.1 (i.1.trans_eq (by module)))).trans
    ((split L _ (D := x.a + (lv j : ℝ) • H + w) (isConvex_congr (isConvex_add₂ (isConvex_add₂ x.convex.2.2 (map_nsmul π.pull d v⁺ ▸ π.convex (x.room d))) (isConvex_smul x.convex.1 (lv j))))).trans
      (L.hull_mono ((biSup_mono sub).trans h.twisted)))) (LatticeTranslates.spanned_mono ((add_le_add (add_le_add h.degree.2 le_rfl) i.2).trans le))

theorem eventually_block (t0 : 0 < t) (cv : IsConvex H ∧ IsConvex D' ∧ IsConvex E) (large : IsLarge H) (room : HasRoom D H) : ∀ᶠ c : ℝ in atTop,
    ∀ {A : MatrixSequenceModule X} (L : (native f A).Limit) Z, L.hull (cover f A D' Z) E ≤ L.hull (cover f A D Z) (c • H) := by
  obtain ⟨⟨θ, p, q⟩, M, bound⟩ := And.intro room (Divisors.exists_le (room.convex cv.1))
  obtain ⟨a, le, a0⟩ := (((large_smul t0 large).eventually_le (isConvex_add₂ cv.2.1 (isConvex_smul Divisors.majorant_mem |M|))).and (eventually_ge_atTop 0)).exists
  replace le : D' ≤ D + a • t • H := fun q => by
    linarith! only [show D' q + |M| * majorant q ≤ (a • t • H) q from le q, (abs_le.1 (bound q)).1, mul_le_mul_of_nonneg_right (le_abs_self M) (Divisors.majorant_pos q).le, Pi.add_apply D (a • t • H) q]
  have z : 0 ≤ a + θ / t := by positivity
  refine (large.eventually_le (isConvex_add₂ cv.2.2 (isConvex_smul cv.1 _ z))).mono fun c big A L Z => ?_
  obtain ⟨s, sub, all⟩ := (spanned_cover f Z t0.le).exists_generators (isConvex_smul q t⁻¹) (isConvex_smul cv.1 _ z) (smul_nonneg z large.nonneg) (large_smul (div_pos p t0) large)
  obtain ⟨T, some, few, eq⟩ := s.finite_toSet.exists_subset_finite_image_eq (f := X.self.fn) (s := centralSections X ((a + θ / t) • H)) fun _ m => let ⟨z, a, e⟩ := sub m; ⟨z, ⟨z.2, a⟩, e⟩
  refine (L.hull_mono ((cover_mono f (le.trans_eq (by match_scalars <;> field_simp; ring)) le_rfl).trans (all.trans (Finset.sup_le fun _ m => ?_)))).trans
    ((hull_multiples L few some).trans (LatticeTranslates.spanned_mono big))
  obtain ⟨z, i, rfl⟩ := eq.ge m
  exact le_iSup₂_of_le z i (Submodule.map_mono (cover_mono f (le_of_eq (by match_scalars <;> field_simp; ring)) le_rfl))

theorem gauge_chain {R V : Type} [Ring R] [AddCommGroup V] [Module R V] (G : Gauge R) {U W : Submodule R V} (le : W ≤ U) : G U ⊥ = G U W + G W ⊥ := by
  have := G.swap (X := U) (Y := W) bot_le bot_le
  rw [G.eq_zero le] at this; simpa only [zero_add, add_zero, eq_comm] using this

theorem nearly_pure_row_inf_le {S : Pairing X} {c : _ → _ → B.cone} {𝓢 : S.Scene c} {U ε} (h : Wide.IsNearlyExactOn D' ε 𝓢 U) (le : D ≤ D') : 𝓢.G (𝓢.row D' U ⊓ 𝓢.row D ⊤) (𝓢.row D U) ≤ ε := by
  have sub : S.lat D ⊆ S.lat D' := Set.image2_subset_right (sections_mono₂ le)
  have more : 𝓢.row D U ≤ 𝓢.row D' U := biSup_mono sub
  have eq D : Rk (S.gen D) ⊥ = Rk (Submodule.span S.Φᵐᵒᵖ (S.lat D)) ⊥ := Rk.closure_left ..
  have out := (𝓢.flat.positive (S.lat D') (.span S.Φᵐᵒᵖ (S.lat D)) h.full).trans
    (𝓢.G.anti_right (show 𝓢.row D ⊤ ≤ 𝓢.T.prod (Submodule.span S.Φᵐᵒᵖ (S.lat D)) ⊤ from iSup₂_le fun u m => le_iSup₂_of_le u (Submodule.subset_span m) le_rfl))
  refine Wide.gauge_le_of_le _ (le_inf more (iSup₂_mono fun _ _ => Submodule.map_mono le_top)) (ne_top_of_le_ne_top h.finite (𝓢.G.mono_left more))
    (ENNReal.le_of_add_le_add_left (a := 𝓢.G (𝓢.row D' U) (𝓢.row D ⊤)) (ne_top_of_le_ne_top h.finite (𝓢.G.anti_right bot_le)) ?_)
  calc _ = 𝓢.G (𝓢.row D' U) ⊥ := by rw [← 𝓢.G.self_inf (𝓢.row D' U) (𝓢.row D ⊤)]; exact (gauge_chain _ inf_le_left).symm
    _ ≤ _ := by grw [h.le, eq, gauge_chain Rk (Submodule.span_mono (R := S.Φᵐᵒᵖ) sub), add_mul, out, ← eq, Wide.le_row h.full, add_assoc]

theorem curry_of_isFree_of_isDeep {J : Type} {l' : Filter J} {S : Pairing X} {c : _ → _ → B.cone} {𝓢 : I × J → S.Scene c} {N : ∀ i, Submodule (𝓢 i).R (𝓢 i).N} (free : S.IsFree)
    (h : ∀ᶠ n in l, IsDeep (𝓢 := fun j => 𝓢 (n, j)) l' fun j => N (n, j)) :
    Wide.HasGenericLengths (l.curry l') 𝓢 N ∧ ∀ E : B.cone, Inside (𝓢 := 𝓢) (l.curry l') (fun i => S.spread E (N i)) N :=
  ⟨fun _ cv _ pos => h.mono fun _ k => Wide.HasGenericLengths.of free k cv pos, fun E _ m => h.mono fun _ k => k.base E m⟩

variable (B H l) in
def IsNarrow (F : I → P → ℝ) : Prop := 0 ≤ F ∧ ∃ E ∈ B.cone, ∃ θ : I → ℝ, Tendsto θ l (𝓝 0) ∧ ∀ᶠ i in l, F i ≤ θ i • H + E

theorem isNarrow_zero : IsNarrow B H l 0 := ⟨le_rfl, 0, zero_mem _, 0, tendsto_const_nhds, by simp⟩

variable {F : I → P → ℝ} {c : ℝ}

theorem fades_twist {N : I → Native X} {M : ∀ i, (N i).Limit} (L : ∀ i, (native f (M i).host).Limit) {Z} (k : IsBaseLattice (A := (M · |>.host)) H l f Z) (room : HasRoom D H) (exchange_hypotheses : KernelExchangeHypotheses f)
    (narrow : IsNarrow B H l F) {V : ∀ i, (N i).Sub} {b W : I → P → ℝ} (pos : 0 < c)
    (h : ∀ᶠ i in l, HasHulls (M i) (V i) ∧ IsConvex (b i) ∧ W i ∈ B.cone ∧ 𝔤 ((M i).hull (V i) (b i + c • H + W i)) (Z i) = 0) :
    TendsToZero l fun i => 𝔤 ((L i).hull (cover f (M i).host D ((M i).hull (V i) (b i))) (F i + W i)) (limitRow (A := (M · |>.host)) D Z L i) := by
  obtain ⟨-, E, m, θ, lim, le⟩ := narrow
  refine fades_limitRow_of_higher_rows (A := (M · |>.host)) L k room m fun x p => tendsto_const_nhds.congr' ?_
  have t0 := k.pos; have H0 := k.large.nonneg
  obtain ⟨u, u0, small⟩ := exists_between (lt_min pos (show 0 < x / (2 * t + 1) by positivity))
  rw [lt_min_iff, lt_div_iff₀ (by positivity)] at small
  filter_upwards [h, le, lim.eventually_le_const u0] with i ⟨fin, cb, mem, null⟩ le less
  have cu := isConvex_smul k.convex u; have large := large_smul u0 k.large; have cD := room.convex k.convex
  have first := (exchange_hypotheses.finite fin cb).wide_le (L i) t0.le cD (isConvex_add₂ (isConvex_add₂ cu (B.convex m)) (B.convex mem)) cu large
  have second := (exchange_hypotheses.trade fin ⟨cu, isConvex_add₂ cD (isConvex_smul (isConvex_add₂ (isConvex_add₂ cu cu) (B.convex m)) t), cb⟩ large mem).1
  have third := cover_null f (A := (M i).host) (D := D + x • H + t • E)
    (null_mono null (LatticeTranslates.spanned_mono (add_le_add (add_le_add le_rfl (smul_le_smul_of_nonneg_right small.1.le H0)) le_rfl)) le_rfl)
  exact .symm (Gauge.zero_trans _ (null_mono first (LatticeTranslates.spanned_mono (add_le_add (le.trans (add_le_add (smul_le_smul_of_nonneg_right less H0) le_rfl)) le_rfl)) le_rfl)
    (nonpos_iff_eq_zero.1 (((L i).gauge ..).trans (Gauge.zero_trans _ (null_mono second (cover_mono f (le_of_eq (by module)) le_rfl)
      (cover_mono f (sub_nonneg.1 ((smul_nonneg (sub_nonneg.2 small.2.le) H0).trans_eq (by module))) le_rfl)) third).le)))

variable {A : I → MatrixSequenceModule X} {Z N : ∀ i, (A i).Sub} (L : ∀ i, (native f (A i)).Limit) (k : IsBaseLattice H l f Z) (room : HasRoom D H)

include k room

theorem fades_narrow (narrow : IsNarrow B H l F) (z : 0 ≤ c) (m : E ∈ B.cone) : TendsToZero l fun i => 𝔤 (block D (F i + c • H + E) Z L i) (limitRow (D + t • c • H) Z L i) :=
  let ⟨_, _, mem, _, lim, le⟩ := narrow
  (fades_block_limitRow L k room z (add_mem mem m) lim).of_le (le.mono fun _ l => Gauge.mono_left _ (LatticeTranslates.spanned_mono (sub_nonneg.1 ((sub_nonneg.2 l).trans_eq (by module)))))

theorem row_le_narrow (narrow : IsNarrow B H l F) (z : 0 ≤ c) : TendsToZero l fun i => 𝔤 (limitRow (D + t • c • H) Z L i) (block D (F i + c • H) Z L i) :=
  (row_le_block L k room z).mono fun i => Gauge.anti_right _ (LatticeTranslates.spanned_mono (le_add_of_nonneg_left (narrow.1 i)))

theorem settled_narrow (narrow : IsNarrow B H l F) (z : 0 ≤ c) : Settled B l L fun i => block D (F i + c • H) Z L i := by
  obtain ⟨m, size⟩ := (settled_row L k (hasRoom_add_smul k room z)).bounded
  refine ⟨fun i c => LatticeTranslates.spanned_keeps (by rw [sub_self]; exact wild_const c), ⟨1 + m, ?_⟩,
    fun m => ⟨_, fades_trans (fades_narrow L k room narrow z m) (row_le_narrow L k room narrow z), fun _ _ m => LatticeTranslates.spanned_keeps (by rwa [add_sub_cancel_left])⟩⟩
  filter_upwards [size, Tendsto.eventually_le_const one_pos (fades_narrow L k room narrow z B.cone.zero_mem)] with i a b
  rw [add_zero] at b; rw [ENNReal.coe_add]; exact (Gauge.triangle ..).trans (add_le_add b a)

variable [∀ i, Boxes.Faithful (L i)] (snug : Wide.HasGenericLengths l (f.scene <| A ·) N) {r : ∀ i, (L i).host.Sub} (high : ∃ c ≥ (0 : ℝ), ∀ᶠ i in l, 𝔤 (r i) (block D (c • H) N L i) = 0)

include snug high

theorem fades_outer {M : ∀ i, (L i).host.Sub} (near : TendsToZero l fun i => 𝔤 (M i) (limitRow D Z L i)) : TendsToZero l fun i => 𝔤 (M i ⊓ r i) (limitRow D (fun i => Z i ⊓ N i) L i) := by
  obtain ⟨c, z, high⟩ := high
  obtain ⟨D', le, cv, null⟩ : ∃ D' ≥ D, IsConvex D' ∧ TendsToZero l fun i => 𝔤 (r i) (limitRow D' N L i) :=
    ⟨D + t • (c • H + H), le_add_of_nonneg_right (smul_nonneg k.pos.le (add_nonneg (smul_nonneg z k.large.nonneg) k.large.nonneg)),
      isConvex_add₂ (room.convex k.convex) (isConvex_smul (isConvex_add₂ (isConvex_smul k.convex c) k.convex) t k.pos.le), tendsto_const_nhds.congr' ((high.and (eventually_isFinite_of_hasGenericLengths k snug)).mono fun i h =>
        (Gauge.zero_trans _ h.1 (h.2.wide_le (L i) k.pos.le (room.convex k.convex) (isConvex_smul k.convex c) k.convex k.large)).symm)⟩
  refine fades_trans (Y := fun i => limitRow D Z L i ⊓ limitRow D' N L i) ((near.add null).mono fun _ => Gauge.inf_inf ..) (ENNReal.tendsto_nhds_zero.2 fun ε pos => ?_)
  have half := ENNReal.half_pos pos.ne'; have quarter := ENNReal.half_pos half.ne'; have cD := room.convex k.convex
  filter_upwards [Wide.HasGenericLengths.of κ.free k.deep cD quarter, snug cD quarter, snug cv half] with i a b last
  have meet := (lim_square (L i) (fun _ a b => (Boxes.Faithful.size le_rfl a b).ge) (π := .id) (π' := .id) (fun _ _ => rfl) (by simp only [Submodule.map_id, implies_true])
    (full_cover f (D := D) (Z := Z i)) (full_cover f (D := D') (Z := N i)) a.finite last.finite).2
  have pure : 𝔤 (cover f (A i) D (Z i) ⊓ cover f (A i) D' (N i)) (cover f (A i) D (Z i) ⊓ cover f (A i) D (N i)) ≤ ε / 2 :=
    (Gauge.mono_left _ (le_inf inf_le_left (le_inf inf_le_right (inf_le_of_left_le (cover_mono f le_rfl le_top))))).trans
      ((Gauge.inf_inf ..).trans ((add_le_add (Gauge.self ..).le (nearly_pure_row_inf_le last le)).trans (zero_add _).le))
  have near := (a.square b (σ := .id) (τ := .id) ⟨fun _ _ => rfl, fun _ _ => rfl⟩).2.2
  exact ((Gauge.triangle ..).trans (add_le_add meet.le (((L i).gauge ..).trans ((Gauge.triangle ..).trans (add_le_add pure near))))).trans_eq (by simp only [zero_add, ENNReal.add_halves])

variable [∀ i, LosProperty (L i)] {P₀ ι α K Ψ : Type} [Divisors P₀] [Nonempty P₀] [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] {d₀ n : ℕ} {X₀ : Summit.Model P₀ d₀}
  {H₀ : (Summit.convex P₀).Convex} [OpField K] [OpField Ψ] [Consts K Ψ] [Serves K Ψ] {Λ : Degrees K Ψ} {π : Lined ι X₀ X} {δ : π.link.Lowering κ'.S Λ}
  {list : Option α → Subquotient₃.Terms X₀ X} {g : Deg H₀}

set_option maxHeartbeats 800000 in
theorem fades_lifts (both : IsBaseLattice H l f fun i => Z i ⊓ N i) (narrow : IsNarrow B H l F) (s : Subquotient₃.Script list δ n g H) {f' : ScaledKernel κ' t'} (based : Subquotient₃.IsWide δ f') (t0 : 0 < t')
    (a0 : 0 ≤ s.a) {V : ∀ i, (L i).host.Sub} (low : TendsToZero l fun i => 𝔤 (limitRow D (fun i => Z i ⊓ N i) L i) (V i)) (j) :
    letI Y i (b : Subquotient₃.Block α) := block D (F i + (b.level * s.a / t') • H) Z L i; TendsToZero l fun i => s.unlifted (f'.scene (L i).host) (Y i) (Y i .top ⊓ r i) (V i) j := by
  have z (b : Subquotient₃.Block α) : 0 ≤ b.level * s.a / t' := by positivity
  obtain ⟨⟨c₀, -, high⟩, -, E, m, θ, lim, le⟩ := And.intro high narrow
  obtain ⟨c, big, c0, later⟩ := ((k.large.eventually_le (B.convex m)).and ((eventually_ge_atTop 0).and (eventually_ge_atTop c₀))).exists
  have H0 := k.large.nonneg; have top : 0 ≤ 2 * s.a / t' + 1 + c := by positivity
  refine both.fades_unlifted L s based t0 a0 one_pos (E := fun o => D + t • ((Subquotient₃.Block.level (α := α) (o.elim .main .rel) : ℕ) * s.a / t') • H) (hasRoom_add_smul k room top)
    (fun o => ⟨hasRoom_add_smul k room (z _), ?_⟩) j (fun o => ?_) (fun o => ?_) ?_
  · rw [add_assoc, ← smul_add, ← add_smul]
    refine add_le_add le_rfl (smul_le_smul_of_nonneg_left (smul_le_smul_of_nonneg_right ?_ H0) k.pos.le)
    have := div_nonneg a0 t0.le
    cases o <;> simp only [Option.elim, Subquotient₃.Block.level, mul_div_assoc, Nat.cast_zero, Nat.cast_one] <;> linarith only [this, c0]
  · have a := fades_narrow L k room narrow (z (o.elim .main .rel)) B.cone.zero_mem
    simp only [add_zero] at a
    exact (fades_trans ((settled_narrow L k room narrow (z (o.elim .main .rel))).word s based) a).mono fun i => Gauge.anti_right _ ((L i).mono (cover_mono f le_rfl le_top))
  · obtain _ | a := o
    · simpa only [Option.elim, Subquotient₃.Block.level, Nat.cast_zero, zero_mul, zero_div, zero_smul, smul_zero, add_zero] using low
    exact (row_le_narrow L k room narrow (z (.rel a))).mono fun i => Gauge.mono_left _ ((L i).mono (cover_mono f le_rfl inf_le_left))
  have a := fades_meet L k room snug both top B.cone.zero_mem
  rw [add_zero] at a
  refine (fades_trans ((settled_meet L k room snug both top).word s based) a).of_le ?_
  filter_upwards [high, le, lim.eventually_le_const one_pos] with i null le one
  exact Gauge.mono_left _ (Subquotient₃.word_le_of_null (G := (f'.scene (L i).host).G) ((Gauge.inf_eq_zero _).2 ⟨Gauge.eq_zero _ (inf_le_of_left_le (LatticeTranslates.spanned_mono
    ((add_le_add (le.trans (add_le_add (smul_le_of_le_one_left H0 one) big)) le_rfl).trans_eq (by simp only [Subquotient₃.Block.level]; module)))),
      null_mono null inf_le_right (LatticeTranslates.spanned_mono (smul_le_smul_of_nonneg_right (le_add_of_nonneg_of_le (by positivity) later) H0))⟩))

end FormsAsCovers.Summit.Far.Supply
