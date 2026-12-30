import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.RegularityAlongPolarisation.CommonConstants
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.RegularLatticeScales

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Slow
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Diagonal Seeds PartialClassEmbedding Pairing Subquotient₃
open GaussianFoundations.TestsBoundedBy (even odd)
open scoped ENNReal NNReal Pointwise

local notation "𝔤" => ParametrisedFamilies.gauge _

theorem weigh_low {μ x ℓ η K : ℝ≥0} {z : ℝ≥0∞} {ξ m : ℝ} (fills : x * ℓ ≤ z + ↑(K * (2 * (x * η)))) (rank : μ ≤ x + 3 * ξ) (bound : ℓ ≤ m) (p : 0 ≤ ξ)
    (tiny : 3 * m * ξ ≤ μ * η) : ↑(μ * ℓ) ≤ z + ↑((2 * K + 1) * (μ * η)) := by
  induction z with | top => simp | coe z
  replace fills : (x * ℓ : ℝ) ≤ z + K * (2 * (x * η)) := mod_cast fills
  suffices (μ * ℓ : ℝ) ≤ z + (2 * K + 1) * (μ * η) from mod_cast this
  have : (0 : ℝ) ≤ μ * η ∧ 0 ≤ η * ξ ∧ 0 ≤ K * η * ξ := by refine ⟨?_, ?_, ?_⟩ <;> positivity
  obtain l | l := le_total (ℓ : ℝ) (2 * K * η)
  · linarith [mul_le_mul_of_nonneg_left l μ.coe_nonneg, z.coe_nonneg]
  linarith [mul_le_mul_of_nonneg_right rank (sub_nonneg.2 l), mul_le_mul_of_nonneg_left bound p]

section

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {B : Diagonal.Base X} {wide : ℕ → Set (UltraPower X.F tripleUltrafilter)} {β : Set (X.self.Fn →ₒ X.self.Fn)} {F₀ : Subring X.F}
  {κ : Diagonal.Kernel B wide β F₀} {t : ℝ} (f : ScaledKernel κ t) {A : MatrixSequenceModule X} {p q : κ.S.Rule}

theorem row_le {D E Γ Δ} (k : p.ker ≤ q.ker) (l : D ≤ E) (sub : Γ ≤ Δ) : 𝔤 (f.row A q D Γ) ⊥ ≤ 𝔤 (f.row A p E Δ) ⊥ := by
  rw [f.len_row, f.len_row]; exact Gauge.mono _ (Product.prod_mono _ (lat_mono l) sub) (Product.whole_mono _ k)

theorem row_sub {D Γ Δ y} (k : p.ker ≤ q.ker) (sub : Γ ≤ Δ) (fin : 𝔤 (f.row A p D Δ) ⊥ ≠ ∞) (h : 𝔤 (f.row A p D Δ) ⊥ ≤ 𝔤 (f.row A q D Δ) ⊥ + y) :
    𝔤 (f.row A p D Γ) ⊥ ≤ 𝔤 (f.row A q D Γ) ⊥ + y := by
  replace fin := ne_top_of_le_ne_top fin (row_le f k le_rfl le_rfl)
  rw [f.len_row] at fin; rw [f.len_row, f.len_row] at h ⊢; exact gauge_le_of_add ((f.scene A).T.prod_mono le_rfl sub) ((f.scene A).T.whole_mono k) fin h

variable (A) in
structure Holds [NeZero d] (H : (convex P).Convex) (b K : ℕ) (e ζ ν δ δ' m : ℝ) (μ η : ℝ≥0) (Z : ℝ × ℝ → A.Sub) : Prop where
  high ⦃T : Set Site⦄ : T.Countable → ∃ r : κ.S.Rule, r.RuleLiesOnSites (.range odd \ T) ∧ κ.C.Slight ζ r.B ∧
    ∀ n ≤ b, 𝔤 (f.row A r (e • H.1 + (t * (n + δ')) • H.1) (Z 0)) ⊥ ≤ μ * (𝔤 (Z (n + δ', n + δ')) ⊥ + η)
  low ⦃p : κ.S.Rule⦄ : p.RuleLiesOnSites (.range odd) → κ.C.Slight ν p.B → ∀ Γ ≤ Z 0, ∀ n ≤ b, ∀ ⦃T : PartialClassEmbedding.Test (X.self.all.axes H)⦄ ⦃m' ℓ a⦄ ⦃y : ℝ≥0⦄, T.IsPlain → A.Full Γ →
    A.TranslatesApproximateTest T H β K δ m' η (Z 0) ℓ a → 𝔤 (Z (δ, δ)) ⊥ ≤ ℓ 0 + η → ℓ n ≤ m → ℓ 0 ≤ 𝔤 Γ ⊥ + y →
      ↑(μ * ℓ n) ≤ 𝔤 (f.row A p (e • H.1 + (t * (n + δ)) • H.1) Γ) ⊥ + ↑((2 * K + 1) * (μ * (η + y)))

end

set_option maxHeartbeats 1000000 in
theorem exists_lengths (d b : ℕ) [NeZero d] : ∃ K : ℕ, ∀ {P I : Type} [Divisors P] {X : Summit.Model P d} {B : Diagonal.Base X} {H : (convex P).Convex} {ω} {τ m δ δ' : ℝ} {η : ℝ≥0},
    IsLarge H.1 → 0 ≤ m → Tendsto ω (𝓝 0) (𝓝 0) → 0 < δ → δ ≤ δ' → b + δ' + 1 ≤ τ → 0 < η → ∃ 𝓣 : Finset ((P → ℝ) × ℝ), (∀ a ∈ 𝓣, IsConvex a.1 ∧ 0 < a.2) ∧
    ∀ {wide β F₀} (κ : Diagonal.Kernel B wide β F₀), IsCell F₀ β → Agrees κ.S → (∀ a ∈ 𝓣, κ.C.EventuallyExchanges a.1 a.2) → ∃ μ > (0 : ℝ≥0), ∃ ν > 0, ∀ᶠ e : ℝ in atTop, ∀ ζ ∈ Set.Ioc 0 ν,
    ∀ᶠ t in atTop, ∀ (f : ScaledKernel κ t) {l : Filter I} (𝓓 : Deep B H l) {Z}, 𝓓.Rows wide τ m ω Z → ∀ᶠ i in l, Holds f (𝓓.A i) H b K e ζ ν δ δ' m μ η (Z · i) := by
  classical
  obtain ⟨K, K', ranges, far⟩ := exists_far d b
  refine ⟨K', fun {P I _ X B H ω τ m δ δ' η} large zm lim pδ wider room pos => ?_⟩
  let J := ((Finset.Iic b).image fun n : ℕ => n + δ) ∪ (Finset.Iic b).image fun n : ℕ => n + δ'
  have pδ' := pδ.trans_le wider
  have cv : IsConvex H.1 := H.2
  have window : ∀ j ∈ J, 0 ≤ j ∧ j + 1 ≤ τ := Finset.forall_mem_union.2 ⟨Finset.forall_mem_image.2 fun n m =>
    ⟨by positivity, by grw [← room, Finset.mem_Iic.1 m, wider]⟩, Finset.forall_mem_image.2 fun n m => ⟨by positivity, by grw [← room, Finset.mem_Iic.1 m]⟩⟩
  have pη := NNReal.coe_pos.2 pos; have pτ : 0 < τ := lt_of_lt_of_le (by positivity) room
  obtain ⟨w, ⟨pw, -⟩, bounds⟩ := exists_slight.{0} (B := B) cv large window zm (half_pos pη) lim
  refine ⟨insert (X.first, 4⁻¹) (insert (majorant, 1) (J.image fun j => ((j + w) • H.1, w))), ?_, fun {wide β F₀} κ cell agrees trades => ?_⟩
  · rw [Finset.forall_mem_insert, Finset.forall_mem_insert, Finset.forall_mem_image (s := J)]
    exact ⟨⟨X.isConvex_first, by simp⟩, ⟨Divisors.majorant_mem, one_pos⟩, fun j m => ⟨Divisors.smul_mem (add_nonneg (window j m).1 pw.le) cv, pw⟩⟩
  rw [Finset.forall_mem_insert, Finset.forall_mem_insert, Finset.forall_mem_image (s := J)] at trades
  obtain ⟨t₀, halves, μ₀, pμ, bounds⟩ := bounds κ.free κ.freezes κ.base trades.1 trades.2.1 fun _ m => trades.2.2 m
  obtain ⟨ξ, pξ, tiny⟩ := exists_pos_mul_lt (mul_pos pμ (half_pos pη)) (3 * (m + η))
  obtain ⟨D, cvD, passes⟩ := κ.layers.exists_passes κ.free κ.plain cell ranges halves (half_pos pξ)
  have cv₀ := convex_first X halves.pos.le
  obtain ⟨top, eq⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top (κ.free.ne_top cv₀ _)
    (iSup_le fun ν : Set.Ioi (0 : ℝ) => show least κ.C (t₀ • X.first) ν ≤ Rk (κ.S.gen (t₀ • X.first)) (1 : κ.S.Rule).ker from
      iInf₂_le_of_le 1 (κ.C.mono (N := ∅) ν.2.le subset_rfl κ.C.empty) le_rfl))
  change ((top : ℝ≥0) : ℝ≥0∞) = _ at eq
  obtain ⟨⟨ν, pν⟩, most⟩ : ∃ ν : Set.Ioi (0 : ℝ), (top : ℝ≥0∞) < least κ.C (t₀ • X.first) ν + .ofReal ξ := by
    rw [← lt_iSup_iff, ← ENNReal.iSup_add, ← eq]; exact ENNReal.lt_add_right ENNReal.coe_ne_top (by simpa)
  obtain ⟨μ, same⟩ : ∃ μ, μ₀.toNNReal ⊔ top = μ := ⟨_, rfl⟩
  have big : μ₀ ≤ μ := Real.toNNReal_le_iff_le_coe.1 (le_sup_left.trans same.le)
  replace tiny := tiny.le.trans (mul_le_mul_of_nonneg_right big (half_pos pη).le)
  refine ⟨μ, pμ.trans_le big, ν / 3, div_pos pν three_pos, ((large.eventually_le (Divisors.add_mem cvD cv₀)).and (large.eventually_le cv₀)).mono fun e ⟨seed, deep⟩ ζ ⟨pζ, third⟩ => ?_⟩
  obtain ⟨μ', above, ν', pν', bounds⟩ := bounds _ pζ
  filter_upwards [bounds κ.c e, eventually_gt_atTop 0, (tendsto_id.atTop_mul_const pδ).eventually (large.eventually_le cvD)] with t bounds pt narrow f l 𝓓 Z rows
  have family := f.family cv rows
  obtain ⟨s, keeps, short⟩ := bounds (𝓢 := (f.scene <| 𝓓.A ·)) {Z} 𝓓.deep (fun _ m => Finset.mem_singleton.1 m ▸ family) fun _ => ∅
  filter_upwards [(family.isDeep lim ⟨le_rfl, pτ.le⟩ ⟨le_rfl, pτ⟩).finite κ.free cv₀, J.eventually_all.2 (short Z (Finset.mem_singleton_self _)),
    rows.bounded (a := ((0 : ℕ) + δ, (0 : ℕ) + δ)) (by simpa [Prod.le_def] using And.intro pδ.le (show δ ≤ τ by linarith only [room, wider, b.cast_nonneg (α := ℝ)])),
    𝓓.deep.eventually (B.eventually_le 0 one_pos)] with i fin short bounded effective
  let Q := (f.scene (𝓓.A i)).T
  have less : ENNReal.ofReal μ' ≤ top := eq ▸ le_iSup_of_le ⟨ν', pν'⟩ (le_least κ.free (keeps i).1)
  obtain rfl : μ = top := same.symm.trans (sup_of_le_right (ENNReal.coe_le_coe.1 ((ENNReal.ofReal_le_ofReal above).trans less)))
  have upper (γ) {Γ W} (ker : ((s i).p.copy γ).ker ≤ W) (sub : Γ ≤ Z 0 i) {j} (le : j ∈ J) :
      𝔤 ((f.scene (𝓓.A i)).row (e • H.1 + (t * j) • H.1) Γ) (Q.whole W) ≤ .ofReal μ * (𝔤 (Z (j, j) i) ⊥ + .ofReal (η / 2)) :=
    le_trans (Gauge.mono _ (Q.prod_mono (lat_mono (add_le_add le_rfl (smul_le_smul_of_nonneg_left (le_add_of_nonneg_right (by simpa using effective)) (mul_nonneg pt.le (window j le).1)))) sub)
      (Q.whole_mono ker)) ((agrees.copy_le (f.scene (𝓓.A i)) γ ..).trans (((Gauge.mono_left _ le_sup_left).trans (short _ le ⊥ (by simp))).trans
        (mul_le_mul_left (less.trans ENNReal.ofReal_coe_nnreal.ge) _)))
  refine ⟨fun T count => let ⟨γ, on⟩ := (s i).p.exists_odd count; ⟨_, on, κ.C.copy γ (keeps i).2, fun n low => (f.len_row ..).trans_le
    ((upper γ le_rfl le_rfl (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_Iic.2 low)))).trans (by grw [half_le_self pη.le]; simp))⟩, ?_⟩
  intro p odds slight Γ sub n low T m' ℓ a y simple full calm size bound all
  obtain ⟨O, count, on⟩ := p.exists_on; obtain ⟨γ, fresh⟩ := (s i).p.exists_odd count
  have ker := sup_le_iff.1 (ker_le_mul κ.free fresh on)
  replace odds := (fresh.mono Set.sdiff_subset).mul odds
  replace slight : κ.C.Slight (ζ + ν / 3) ((s i).p.copy γ * p).B := κ.C.union (κ.C.copy γ (keeps i).2) slight
  generalize (s i).p.copy γ * p = q at ker odds slight
  refine le_trans ?_ (add_le_add (row_le f ker.2 le_rfl le_rfl) le_rfl); rw [f.len_row]
  obtain ⟨O, count, on⟩ := q.exists_on
  obtain ⟨A, j, θ, k, ρ, g, -, ⟨σ, moved⟩, -, rank, generic, passes⟩ := passes T (large.isBig cv le_rfl) simple δ pδ m' f.flows.toIsTame
    (s := ⟨_, q, ν / 3, count.mono Set.inter_subset_left, Set.inter_subset_right, on.inter odds, div_pos pν three_pos⟩) (μ := least κ.C (t₀ • X.first) ν)
    fun r _ k => iInf₂_le (r * q) (κ.C.mono (show 0 + ν / 3 + (ζ + ν / 3) ≤ ν by linarith only [third]) le_rfl (κ.C.union k slight))
  generalize ∑ i ∈ .range k, ρ i = x at rank generic passes
  replace rank : μ ≤ x + 3 * (ξ / 2) + ξ := by
    simpa [ENNReal.toReal_add, ENNReal.mul_ne_top, pξ.le, (half_pos pξ).le] using ENNReal.toReal_mono (by finiteness) (most.le.trans (add_le_add rank le_rfl))
  replace rank : μ ≤ x + 3 * ξ := by linarith only [rank, pξ]
  have px : (0 : ℝ) < x := by clear * - rank tiny pη zm pξ; nlinarith
  have deg (n : ℕ) : t • (n • (convex P).polar H + δ • (convex P).polar H).1 = (t * (n + δ)) • H.1 := by change t • (n • H.1 + δ • H.1) = _; module
  have fills := (passes (Q := Q) (f.scene _).flat (f.lattice_le_core large pδ seed narrow (rows.full i ⟨le_rfl, pτ.le, pτ.le⟩) fin calm)).1
  replace upper {Γ} (sub : Γ ≤ Z 0 i) := (upper γ ker.1 sub (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_Iic.2 b.zero_le)))).trans (weigh (ℓ := ℓ 0) zm bounded (by simpa using size) rank pξ.le tiny)
  have first : 𝔤 ((f.scene (𝓓.A i)).row (e • H.1) (Z 0 i)) ((f.scene (𝓓.A i)).row (e • H.1) Γ ⊔ Q.whole q.ker) ≤ ↑(2 * (x * (η + y))) := by
    have high := (Gauge.mono_left _ (sup_le (Q.prod_mono le_rfl sub) le_rfl |>.trans
      (Q.prod_mono (lat_mono (le_add_of_nonneg_right (smul_nonneg (by positivity) large.nonneg))) le_rfl))).trans (upper le_rfl)
    have low := (mul_le_mul_left (generic.trans ((Rk.mono_left (gen_mono deep)).trans (Rk_gen ..).le)) _).trans ((f.scene (𝓓.A i)).flat.positive _ _ (f.full full))
    rw [Gauge.sup_left] at high
    refine ENNReal.le_of_add_le_add_left (ne_top_of_le_ne_top (by finiteness) (le_self_add.trans high)) (high.trans (le_trans ?_ (add_le_add low le_rfl)))
    grw [all]; exact (le_self_add (b := (x * y : ℝ≥0∞))).trans_eq (by change _ = x * 𝔤 Γ ⊥ + _; push_cast; ring)
  have starts : Q.Starts j δ ((𝔤).closure ((f.scene (𝓓.A i)).row (e • H.1) (Z 0 i))) η ℓ κ.S.all q.ker x (2 * (x * (η + y)))
      fun D : Deg H => (f.scene (𝓓.A i)).row (e • H.1 + t • D.1) Γ :=
    ⟨fun a b s m v x => Q.prod_mono (lat_mono (le_of_eq (by change t • (b.1 - a.1) + _ = _; module))) le_rfl
      (Q.map_lat (show j.hom s ∈ secs X (t • (b - a).1) from (moved _).symm ▸ smul_mem_sections₃ _ (f.flows.secs.2 m)) _ _ ⟨v, x, rfl⟩),
      fun _ => Q.prod_mono (lat_subset_all _) le_top, by have := NNReal.coe_pos.1 px; positivity, (mul_le_mul_right le_self_add _).trans (le_mul_of_one_le_left' one_le_two),
      by grw [inf_le_left (a := Gauge.closure ..), Gauge.closure_left]; simpa using! first,
      le_trans (by simpa only [← deg, zero_smul, zero_add] using! upper sub) (by gcongr; exact le_self_add : x * ℓ 0 + ↑(2 * (x * η)) ≤ (x * ℓ 0 + ↑(2 * (x * (η + y))) : ℝ≥0∞))⟩
  exact weigh_low (by simpa only [deg] using! fills starts n (low.trans far)) rank bound pξ.le
    (by push_cast; linarith only [tiny, (by positivity : (0 : ℝ) ≤ 3 * η * ξ + μ * (η / 2 + y))])

end FormsAsCovers.Summit.Far.Slow
