import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.FreeProductCover

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Diagonal

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Seeds PartialClassEmbedding Pairing
open scoped ENNReal NNReal Pointwise

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} (B : Base X) (wide : ℕ → Set (UltraPower X.F tripleUltrafilter)) (β : Set (X.self.Fn →ₒ X.self.Fn)) (F₀ : Subring X.F)

local notation "𝔽" => X.self.Fn

structure Pairing.Flows (S : Pairing X) (t : ℝ) (φ : 𝔽 →ₒ 𝔽) (ψ : S.Φ →+* UltraPower X.F tripleUltrafilter) : Prop extends IsTame F₀ φ where
  back (s) : ψ (S.ι (φ s)) = raise s
  onto : Function.Surjective φ
  secs {D s} : φ s ∈ secs X (t • D) ↔ s ∈ secs X D
  base {D s} : φ s ∈ B.secs (t • D) → s ∈ B.secs D
  slow {D} : IsConvex D → ∀ η > 0, ∀ᶠ θ in 𝓝[>] 0, ∀ s, IsSlow X θ (t • D) (φ s) → IsSlow X η D s
  labels (s) : ∀ h ∈ β, h (φ s) = φ (h s)
  consts : ∀ c ∈ S.consts, ψ c ∈ Set.range (emb (UltraPower X.k tripleUltrafilter) _)
  wide (E : B.cone) : ∃ n, Set.MapsTo ψ (S.wide E) (wide n)

structure Kernel where
  S : Pairing X
  C : S.Contacts
  k : Type
  [field : OpField k]
  [consts : Consts k S.Φ]
  [serves : Serves k S.Φ]
  V : Set S.U
  c : (P → ℝ) → ℝ → B.cone
  free : S.IsFree
  plain : S.IsPlain k V
  flat {R N : Type} [Ring R] [AddCommGroup N] [Module R N] [Module S.Φ N] [SMulCommClass S.Φ R N] (G : Gauge R) : (S.product R N).IsFlat G B c
  freezes : C.Freezes
  base : C.ExchangesWithinBase B
  layers : C.HasLayers (X.self.embed '' F₀) β
  flows : ∃ᶠ t in atTop, ∃ φ ψ, S.Flows B wide β F₀ t φ ψ ∧ S.IsPure V φ ψ

attribute [instance] Kernel.field Kernel.consts Kernel.serves

def HasKernels : Prop := ∀ A : Finset ((P → ℝ) × ℝ), (∀ a ∈ A, IsConvex a.1 ∧ 0 < a.2) → ∃ κ : Kernel B wide β F₀, ∀ a ∈ A, κ.C.EventuallyExchanges a.1 a.2

variable {B wide β F₀}

namespace Pairing
variable {S : Pairing X} {A : Set Site} {W : Submodule S.Φᵐᵒᵖ S.U}

theorem IsStep.injective {R N : Type} [Ring R] [BigLength R] [AddCommGroup N] [Module R N] [Module S.Φ N] [SMulCommClass S.Φ R N] {Q : S.Product R N} {U G c D s M} (step : S.IsStep A U W)
    (flat : Q.IsFlat G B c) (closed : Rk.Closed W) (j : Zone X A) (m : s ∈ secs X D) (u : IsUnit s) (le : M ≤ Q.whole U) : M.map (Q.whole W).mkQ ⊓ (Q.onX W j s).ker = ⊥ := by
  refine bot_unique ?_
  rintro _ ⟨⟨v, x, rfl⟩, z⟩
  obtain ⟨σ, eq⟩ := (u.map j.hom).map S.x
  have into := Q.whole_keeps (f := ↑σ⁻¹) (W' := W.comap (S.act σ)) (fun _ m => by simpa [smul_smul])
    ((Submodule.Quotient.mk_eq_zero _).1 ((onQuot_mk (Q.whole_keeps (step.bot.keeps (j.x_mem m).1 (j.x_mem m).2)) v).symm.trans z))
  refine (Submodule.Quotient.mk_eq_zero _).2 (Q.whole_mono (W := Rk.closure U ⊓ Rk.closure (W.comap (S.act σ))) (closed ?_)
    (flat.inf_le U (W.comap (S.act σ)) ⟨le x, by simpa [← eq, smul_smul] using! into⟩))
  grw [← Rk.closure_inf, Rk.closure_left, ← le_zero_iff, eq, step.comap_le (j.mem m) (u.map _) (j.lies s), Rk.self]

theorem lat_subset_all (D) : S.lat D ⊆ S.all := Set.image2_subset_iff.2 fun s m u x => let ⟨_, c, m⟩ := mem_allDegreeSections m; gen_le_all c (lat_subset ⟨s, m, u, x, rfl⟩)

abbrev blur (M : MatrixSequenceModule X) [Module S.Φ M.N] [SMulCommClass S.Φ M.R M.N] (h : (convex P).Convex) (j : Zone X A) (o : S.Off A W) (closed : Rk.Closed W)
    (step : ∃ U ≥ S.all, S.IsStep A U W) {D : P → ℝ} {t : ℝ} {r : ℝ≥0}
    {n} {ρ : ℕ → ℝ≥0} (label : ℕ → 𝔽 →ₒ 𝔽) (sum : ∑ i ∈ .range n, ρ i = r) (pos : 0 < r) (le : r ≤ Rk (S.gen D) W) {c} (flat : (S.product M.R M.N).IsFlat (ParametrisedFamilies.gauge M.R) B c) (full : ∀ {Z}, M.Full Z → S.IsFull Z)
    (acts : ∀ φ : S.Φ, ∃ s, ∀ v, φ • v = M.y s v) (mem : ∀ {D s}, s ∈ secs X D → j.hom s ∈ secs X (t • D)) (free : M.Cover h)
    (p : free.V →ₗ[M.R] (S.product M.R M.N).A) (comm : ∀ s v, p (free.u s v) = S.x (j.hom s) • p v)
    (image : ∀ Z a, (free.of Z a).map p = (S.product M.R M.N).prod (S.lat (D + t • a.1)) Z) : M.SubspaceToLatticeMap h := letI Q := S.product M.R M.N
  have mk {D s} (m : s ∈ secs X D) := onQuot_mk (Q.whole_keeps (o.keeps (j.x_mem m).1 (j.x_mem m).2))
  { V := Q.A ⧸ Q.whole W
    u := Q.onX W j
    action := Q.isAction_left j o
    pos, n, label, sum, free
    p := (Q.whole W).mkQ ∘ₗ p
    comm m := LinearMap.ext fun v => (congrArg (Q.whole W).mkQ (comm _ v)).trans (mk m _).symm
    image _ _ := by rw [Submodule.map_comp, image]
    weight := ρ
    μ := r
    of Z a := (Q.prod (S.lat (D + t • a.1)) Z).map (Q.whole W).mkQ
    sup _ _ := funext fun _ => by simp only [Product.prod, Submodule.map_sup, iSup_sup_eq, Pi.sup_apply]
    bot := funext fun _ => by simp [Product.prod]
    lattice Z a b s m _ := fun ⟨v, x, e⟩ => ⟨_, Q.prod_mono (lat_mono (le_of_eq (by change t • (b.1 - a.1) + _ = _; module))) le_rfl (Q.map_lat (mem m) _ Z ⟨v, x, rfl⟩),
      e ▸ (mk m v).symm⟩
    lift π comm := by
      let f : Module.End M.R Q.A := ⟨⟨π.toAddMonoidHom.comp, AddMonoidHom.comp_add _⟩, fun r _ => AddMonoidHom.ext fun _ => π.map_smul r _⟩
      have image (L Z) : (Q.prod L Z).map f = Q.prod L (Z.map π) := by
        simp only [Product.prod, Submodule.map_iSup, ← Submodule.map_comp]
        refine biSup_congr fun u _ => congrArg Z.map (LinearMap.ext fun v => AddMonoidHom.ext fun p => ?_)
        obtain ⟨s, e⟩ := acts (p u)
        exact (congrArg π (e v)).trans (congr($(comm s) v).trans (e _).symm)
      have keeps : Q.whole W ≤ (Q.whole W).comap f := Submodule.map_le_iff_le_comap.1 ((image ..).trans_le (Q.prod_mono le_rfl le_top))
      refine ⟨Submodule.mapQ _ _ f keeps, fun D s m =>
        Submodule.linearMap_qext _ (LinearMap.ext fun v => (congrArg (Submodule.mapQ _ _ f keeps) (mk m v)).trans (mk m (f v)).symm), fun Z a => ?_⟩
      rw [← Submodule.map_comp, Submodule.mapQ_mkQ, Submodule.map_comp, image]
    injective _ _ m u := step.elim fun _ h => h.2.injective flat closed j m u (Q.prod_mono ((lat_subset_all _).trans h.1) le_top)
    first k := by
      grw [le, Rk_gen, flat.positive _ _ (full k), Gauge.map_bot, Submodule.ker_mkQ]; simp [Q] }

end Pairing

variable [NeZero d]

set_option maxHeartbeats 800000 in
variable (d) in
theorem exists_hasBlurs (b) : ∃ K ≥ d + b, ∃ K', ∀ {P : Type} [Divisors P] {X : Model P d} {B : Base X} {wide β F₀}, HasKernels B wide β F₀ → IsCell F₀ β → HasSmoothings B wide β b K K' := by
  classical
  obtain ⟨cost, untwist⟩ := exists_plain d b
  obtain ⟨K, K', ranges⟩ := exists_ranges (exists_hasAgreeingTests d) (cost + (d + b))
  have far : d + b ≤ K := by
    obtain ⟨C, _, _, -, -, -, rfl, -⟩ := ranges
    have := Nat.zero_lt_of_lt ((le_many (d := d) (C := C)).1.trans_le le_many.2)
    exact (le_add_self.trans Test.lt_next.le).trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.zero_lt_of_lt Test.lt_next) (by beta_reduce; positivity)))
  refine ⟨K, far, K' + cost * K, fun {P _ X B wide β F₀} kernels cell => ?_⟩
  intro H cv large I l 𝓓 T simple τ m ω 𝓩 J zm lim rows window pτ δ pδ ε pos m' 𝓤 extra
  obtain ⟨w, ⟨pw, thin⟩, bounds⟩ := exists_joins.{0} (B := B) cv large window zm (half_pos (NNReal.coe_pos.2 pos)) lim
  obtain ⟨⟨S, C, k, V, c, free, plain, flat, freezes, base, layers, flows⟩, far⟩ := kernels ({(X.first, 4⁻¹), (majorant, 1)} ∪ J.image fun j => ((j + w) • H, w))
    (Finset.forall_mem_union.2 ⟨by simpa [X.isConvex_first] using convex_majorant (P := P) 1, Finset.forall_mem_image.2 fun j m => ⟨Divisors.smul_mem (add_nonneg (window j m).1 pw.le) cv, pw⟩⟩)
  simp only [Finset.forall_mem_union, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, Finset.forall_mem_image] at far
  obtain ⟨t₀, halves, μ, pμ, ν, pν, bounds⟩ := bounds free freezes base far.1.1 far.1.2 far.2
  obtain ⟨ζ, pζ, tiny⟩ := exists_pos_mul_lt (mul_pos pμ (half_pos (NNReal.coe_pos.2 pos))) (3 * (m + ε))
  obtain ⟨D, cvD, passes⟩ := layers.exists_closed free plain cell ranges halves pζ
  have cv₀ := convex_first X halves.pos.le
  obtain ⟨e, seed, low, pe⟩ := ((large.eventually_le (Divisors.add_mem cvD cv₀)).and ((large.eventually_le cv₀).and (eventually_ge_atTop 0))).exists
  obtain ⟨t, ⟨φ, ψ, flow, pure⟩, ⟨bounds, zt⟩, narrow⟩ := (flows.and_eventually (((bounds c e).and (eventually_gt_atTop 0)).and
    ((tendsto_id.atTop_mul_const pδ).eventually (large.eventually_le cvD)))).exists
  have pt := zt.le
  let _ (i) : Module S.Φ (𝓓.A i).N := .compHom _ ((𝓓.A i).y.comp ψ)
  have _ (i) : SMulCommClass S.Φ (𝓓.A i).R (𝓓.A i).N := ⟨fun s => ((𝓓.A i).y (ψ s)).map_smul⟩
  let 𝓢 (i) : S.Scene c := ⟨(𝓓.A i).R, (𝓓.A i).N, ParametrisedFamilies.gauge _, _, flat _⟩
  have full {i Z} (h : (𝓓.A i).Full Z) : S.IsFull Z := fun c m v x => let ⟨a, e⟩ := flow.consts c m; show (𝓓.A i).y (ψ c) v ∈ Z from e ▸ h a x
  have act (i s) : DistribSMul.toLinearMap (𝓓.A i).R (𝓓.A i).N (S.ι (φ s)) = (𝓓.A i).y (raise s) := flow.back s ▸ rfl
  have family (Z) (mem : Z ∈ 𝓩) : IsFamily (𝓢 := 𝓢) H t τ m ω l 𝓓.E Z := have h := rows Z mem
    { full i m := full (h.full i m), bounded := h.bounded, gap := h.gap
      base i a b c d := iSup₂_le (flow.onto.forall.2 fun s m => (act i s).symm ▸ Submodule.map_le_iff_le_comap.2 (h.base i a b c d s (flow.base (by rwa [smul_smul]))))
      spread E a b c d := (flow.wide E).elim fun n m => (h.spread n a b c d).mono fun i k => iSup₂_le fun s x => Submodule.map_le_iff_le_comap.2 (k _ (m x))
      takes a b c d le ε z := by
        obtain ⟨η, z, k⟩ := h.takes a b c d ε z
        refine (flow.slow (Divisors.smul_mem (sub_nonneg.2 c) cv) η z).mono fun θ slow => flow.onto.forall.2 fun s x =>
          (k s (slow s (x.mono (le.trans_eq (smul_comm ..))))).mono fun i k => ?_
        rw [times, iSup_singleton]; exact (act i s).symm ▸ k }
  obtain ⟨s, keeps, short⟩ := bounds (𝓢 := 𝓢) 𝓩 𝓓.deep family fun i => 𝓤.image fun u => ⟨_, B.cone.smul_mem pt (u.2 i).2⟩
  have := NNReal.coe_pos.2 pos
  obtain ⟨top, most, covers⟩ := ((eventually_ge_atTop (Rk (S.gen (t₀ • X.first)) ⊥).toNNReal).and (𝓩.eventually_all.2 fun Z m => J.eventually_all.2 fun j n =>
    (family Z m).free_le lim free base 𝓓.deep cv (Divisors.smul_mem pe cv) zt (window j n))).exists
  refine ⟨(μ / 2).toNNReal, by positivity, top, ?_⟩
  filter_upwards [𝓩.eventually_all.2 fun Z m => (((family Z m).isDeep lim ⟨le_rfl, pτ.le⟩ ⟨le_rfl, pτ⟩).finite free cv₀).and (J.eventually_all.2 fun j n => ((short Z m j n).and
    (𝓤.eventually_all.2 fun u _ => eventually_imp_distrib_left.2 fun h : 𝓓.Feeds Z j u.1 u.2 => h (w / 2) ⟨half_pos pw, by linarith⟩)).and
    ((rows Z m).bounded (a := (j, j)) (by have := window j n; simp only [Set.mem_Icc, Prod.le_def]; dsimp; grind))), 𝓓.deep.eventually (B.eventually_le 0 one_pos),
    𝓤.eventually_all.2 extra, 𝓩.eventually_all.2 fun Z m => J.eventually_all.2 (covers Z m)] with i short effective extra covers
  obtain ⟨κ, pκ, above⟩ := ((eventually_gt_atTop 0).and (large.eventually_le X.isConvex_first)).exists
  have le : H ≤ (𝓓.h i).1 := 𝓓.eq i ▸ le_add_of_nonneg_right (by simpa using effective)
  have small := X.isBig_first.smul (inv_pos.2 pκ)
  obtain ⟨A, _, θ, n, ρ, label, W, unipotent, ⟨ι, eq⟩, -, rank, ker, closed, ⟨U, all, step, old⟩, upper, passes⟩ := passes (T i) ⟨(𝓓.h i).2, large.nonneg.trans le,
    small.3.trans_le (Free.vol_mono X small.1 (𝓓.h i).2 (((inv_smul_le_iff_of_pos pκ).2 above).trans le))⟩ (simple i) δ pδ m' flow.toIsTame ((keeps i).mono pν.le)
  have off := step.bot
  let j := Zone.of TestsBoundedBy.even φ flow.mem
  generalize sum : ∑ i ∈ .range n, ρ i = r at rank upper passes
  replace rank : μ ≤ r + 3 * ζ := by simpa [ENNReal.toReal_add, ENNReal.mul_ne_top, pζ.le] using (ENNReal.ofReal_le_iff_le_toReal (by finiteness)).1 rank
  refine ⟨blur (𝓓.A i) _ j off closed ⟨U, all, step⟩ (t := t) (label ·) sum (NNReal.coe_pos.1 (by nlinarith)) (upper.trans (Rk.mono_left (gen_mono low))) (flat _) full (fun φ => ⟨ψ φ, fun _ => rfl⟩)
    (fun m => smul_mem_sections₃ _ (flow.secs.2 m)) (pure.cover plain _ _ (e • H) (fun _ _ => rfl) flow.back flow.onto full flow.secs.2) .id (fun _ _ => rfl) fun _ _ => Submodule.map_id _,
    ⟨Real.toNNReal_le_iff_le_coe.2 (show _ ≤ (r : ℝ) by nlinarith),
    (ENNReal.le_toNNReal_of_coe_le (upper.trans (Rk.anti_right bot_le)) (free.finite cv₀)).trans most⟩, (label · |>.2), 
    ⟨fun Z whole fin g => ?_, fun Z mem j n => by have := covers Z mem j n; rwa [← 𝓓.eq] at this⟩,
    fun Z mem => ⟨fun n o => ?_, fun Γ sub whole η ℓ a calm M f lattice top z error first size => ?_⟩⟩
  · obtain ⟨G, cG, le⟩ := Model.exists_convex_ge g
    have convex := Divisors.add_mem (Divisors.smul_mem pe cv) (Divisors.smul_mem pt cG)
    obtain ⟨n, maps⟩ := flow.wide (c (e • H + t • G) 1)
    exact ne_top_of_le_ne_top ((𝓢 i).finite free convex (full whole) (ne_top_of_le_ne_top (fin n)
      (Gauge.mono_left _ (iSup₂_le fun s m => le_iSup₂_of_le _ (maps m) le_rfl)))) (Gauge.mono_left _ (Product.prod_mono _ (lat_mono (by gcongr)) le_rfl))
  · obtain ⟨⟨short, feeds⟩, bound⟩ := (short Z mem).2 n o
    dsimp only
    simp only [← Submodule.map_iSup, ← Submodule.map_sup]
    rw [Gauge.map_bot, Submodule.ker_mkQ, show t • (n • (convex P).polar (𝓓.h i)).1 = (t * n) • (H + 𝓓.E i) by rw [← 𝓓.eq, mul_smul]; rfl]
    refine (Gauge.anti_right _ (Product.whole_mono _ ker)).trans ?_
    refine (Gauge.mono_left _ (sup_le_sup_left (iSup₂_le fun u m => iSup₂_le fun f D => iSup_le fun l => ?_) _)).trans
      ((short (fun F => ⨆ (u) (_ : u ∈ 𝓤 ∧ 𝓓.Feeds Z n u.1 u.2 ∧ t • (u.2 i).1 = F), u.1 i) fun F _ => ⟨isFull_iSup fun u => isFull_iSup fun m => full (extra u m.1).1,
        iSup₂_le fun u m => (extra u m.1).2, iSup₂_le (flow.onto.forall.2 fun s k => Submodule.map_le_iff_le_comap.2 (iSup₂_le fun u m => ?_))⟩).trans ?_)
    · exact le_iSup₂_of_le _ (Finset.mem_image_of_mem _ m) (Product.prod_mono _ (lat_mono (by grw [l]; exact le_of_eq (by module))) (le_iSup₂_of_le u ⟨m, f, rfl⟩ le_rfl))
    · exact (act i s).symm ▸ mul_div_cancel₀ w two_ne_zero ▸ feeds u m.1 m.2.1 s (flow.base (by rwa [smul_add, m.2.2, smul_smul]))
    change ParametrisedFamilies.gauge _ _ ⊥ ≤ _ at bound; change _ * (ParametrisedFamilies.gauge _ _ ⊥ + _) ≤ _
    generalize ParametrisedFamilies.gauge _ (Z (n, n) i) ⊥ = x at bound
    lift x to ℝ≥0 using ne_top_of_le_ne_top (by simp) bound
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff zm] at bound
    simp (disch := positivity) only [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add, ← ENNReal.ofReal_mul]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [x.coe_nonneg])
  let Q := S.product (𝓓.A i).R (𝓓.A i).N
  replace passes := passes (Q := Q) (flat _) (core := (ParametrisedFamilies.gauge _).closure (Q.prod (S.lat (e • H)) Γ)) (η := η) (ℓ := ℓ) (a := a) fun h m => by
    obtain ⟨Z, fits, all, into⟩ := calm h m
    refine ⟨Z, by convert fits.mono le_self_add using 1; exact RingHom.ext fun s => (congrArg _ (congrArg S.ι (flow.labels s h m))).trans (act i _), (full <| all ·), Q.prod_le.2 ?_⟩
    rintro _ ⟨f, poly, u, x, rfl⟩ v y
    refine AddSubmonoid.closure_induction (Set.forall_mem_image2.2 fun a p => flow.onto.forall.2 fun b q => ?_) (by simp) (fun _ _ _ _ a b => by simpa [add_smul] using add_mem a b) poly
    have k := (Gauge.map_le _ (Q.act (S.x a)) ..).trans ((flat (ParametrisedFamilies.gauge _)).y_le (t₀ • X.first) (full (all 0)) (full whole) (s := φ b)
      (by rw [times, iSup_singleton, act]; exact Submodule.map_le_iff_le_comap.2 (into b (flow.secs.1 (sections_mono₂ (narrow.trans (mul_smul ..).le) q))))
      (ne_top_of_le_ne_top (short _ mem).1 (Gauge.mono_left _ (Q.prod_mono le_rfl fun v x => sub (by simpa using into 1 (one_mem_secs_of_nonneg (smul_nonneg pδ.le large.nonneg)) x))))).le
    exact (Gauge.le_closure_iff _).2 (nonpos_iff_eq_zero.1 (k.trans' (Gauge.anti_right _ ((Q.map_lat p ..).trans (Q.prod_mono (lat_mono seed) le_rfl)))))
      ⟨_, ⟨_, Q.mul_mem x y, rfl⟩, by simp only [mul_smul, Q.smul_mul]; rfl⟩
  obtain ⟨fills, passes⟩ := passes W le_rfl old
  have image (g) : ((M g).comap (Q.whole W).mkQ ⊓ Q.whole S.all).map (Q.whole W).mkQ = M g := by
    rw [inf_comm, ← Submodule.map_inf_eq_map_inf_comap]; exact inf_of_le_right ((top g).trans (Submodule.map_mono (Q.prod_mono (lat_subset_all _) le_rfl)))
  have len (g) := image g ▸ ((ParametrisedFamilies.gauge _).map_bot (Q.whole W).mkQ _).trans (congrArg _ (Submodule.ker_mkQ _))
  have starts : Q.Starts j δ ((ParametrisedFamilies.gauge _).closure (Q.prod (S.lat (e • H)) Γ)) η ℓ S.all W r f fun g => (M g).comap (Q.whole W).mkQ ⊓ Q.whole S.all := by
    refine ⟨fun _ _ s m v x => ⟨?_, Q.whole_keeps (j.x_mem m).1 x.2⟩, fun _ => inf_le_right, z, error, le_trans ?_ first, (len _).ge.trans (by simpa only [zero_smul, zero_add] using size 0 K.zero_le)⟩
    · exact Set.mem_of_eq_of_mem (s := M _) (onQuot_mk (Q.whole_keeps (off.keeps (j.x_mem m).1 (j.x_mem m).2)) v).symm (lattice s m _ x.1)
    · grw [inf_le_left (a := Gauge.closure ..), Gauge.closure_left]; nth_rw 2 [← image 0]; dsimp only; rw [Gauge.map_map, Submodule.ker_mkQ]; simp [Q]
  have test := untwist (simple i) unipotent eq old (fun o _ _ s l => (passes o s l).mono le_self_add le_rfl) off starts fun n l => (len _).ge.trans (size n l)
  simp only [image] at test
  exact ⟨fun n l => (fills (starts.zone eq) n l).trans (add_le_add (len _).ge (by gcongr; simp)), test.mono le_rfl (by rw [← mul_assoc]; gcongr; simp)⟩

end FormsAsCovers.Summit.Diagonal
