import Gln.GaussianModel.AllRanks.ShtukaField.Cone.StaircaseFiltrations
import Gln.GaussianModel.AllRanks.ShtukaField.Cone.RationalSubspaces
import Gln.GaussianModel.AllRanks.Line.GenusZeroCurves

noncomputable section
namespace Grand.Tangent
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Far Line 𝔸 Finset MeasureTheory
open RankTwoForms.Planes hiding Frame
open GaussianFoundations.Motives (Qbar)
open scoped Matrix

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {n : ℕ} [HasField n] {w : Pos} {ψ : ContinuousProfile n} {a : Fld n} {B : Set (Fin n → 𝔸)} {δ t : ℝ}

variable (W w) in
abbrev first (x : FarPoint n) := ((levels W).frame (w * density x.g)).ordinary

theorem scale_first (W : AllFields τ L) (w : Pos) (x : FarPoint n) : ((levels W).width (w * density x.g)).scale = w * density x.g :=
  (levels W).scale_width (mul_pos w.2 (density_pos _))

theorem scale_pos (W : AllFields τ L) (w : Pos) (x : FarPoint n) : 0 < ((levels W).width (w * density x.g)).scale :=
  (mul_pos w.2 (density_pos _)).trans_eq (scale_first W w x).symm

variable (τ) in
def equation (x : FarPoint n) (ψ : ContinuousProfile n) := (Width.N τ).equation (vectors x.g ψ) x.site fun t => ψ (address x.g t)

theorem monic_equation (x : FarPoint n) (z : ∀ u, 0 ≤ ψ u) : IsMonic Adm (.N τ) (equation τ x ψ) (degree x.g ψ * density x.g) := by
  simpa [degree, z, (density_pos _).ne', equation] using
    IsMonic.equation (R := Adm) (Q := .N τ) (s := vectors x.g ψ) (c := x.site) (by simp) fun t _ => z (address x.g t)

structure IsPlain (B : Set (Fin n → 𝔸)) : Prop where
  compact : IsCompact B
  near {δ : ℝ} : 0 < δ → ∃ χ θ : ContinuousProfile n, ∫ u, θ u < δ ∧ ∀ u, |B.indicator 1 u - χ u| ≤ θ u

def IsPlain.inside (h : IsPlain B) (g : GL (Fin n) 𝔸) : Finset (Fin n → ℚ) := (finite_address g h.compact).toFinset

omit [HasField n] in
@[simp] theorem IsPlain.mem_inside (h : IsPlain B) {g t} : t ∈ h.inside g ↔ address g t ∈ B := by simp [inside]

theorem exists_jordan (n : ℕ) : ∃ (B : Set (Fin n → 𝔸)) (h : IsPlain B), ∃ c > 0, ∀ᶠ g in recedingFilter n, c * density g ≤ #(h.inside g) := by
  obtain ⟨b, one, r⟩ := exists_cutoff (isCompact_singleton (x := (0 : Fin n → 𝔸)))
  obtain ⟨c, null, lo, hi⟩ := ((Measure.countable_meas_level_set_pos (μ := volume) (map_continuous b).measurable).dense_compl ℝ).exists_between one_pos
  have k : IsCompact {u | c ≤ b u} :=
    IsCompact.of_isClosed_subset b.hasCompactSupport (isClosed_le continuous_const (map_continuous b)) fun u l => subset_tsupport b (lo.trans_le l).ne'
  have cut {f : (Fin n → 𝔸) → ℝ} (o : Continuous f) (z : ∀ u, b u = c → f u = 0) : ∃ χ : ContinuousProfile n, ⇑χ = {u | c ≤ b u}.indicator f :=
    ⟨⟨⟨_, o.indicator fun u m => z u (frontier_le_subset_eq continuous_const (map_continuous b) m).symm⟩, .intro k fun _ m => Set.indicator_of_notMem m _⟩, rfl⟩
  have h : IsPlain {u | c ≤ b u} := ⟨k, fun {δ} p => by
    have := (k.of_isClosed_subset (isClosed_eq (map_continuous b) continuous_const) fun _ => Eq.ge).measure_eq_biInf_integral_hasCompactSupport volume
    obtain ⟨θ, o, s, e, z, l⟩ := by simpa only [iInf_lt_iff] using this.ge.trans_lt ((not_lt.1 (Set.notMem_ofPred_iff.1 null)).trans_lt (ENNReal.ofReal_pos.2 p))
    obtain ⟨χ, v⟩ := cut (f := (1 - θ ·)) (by fun_prop) fun u m => by simp [e m]
    exact ⟨χ, ⟨⟨θ, o⟩, s⟩, (ENNReal.ofReal_lt_ofReal_iff p).1 l, fun u => by have : 0 ≤ θ u := z u; by_cases m : c ≤ b u <;> simp [v, m, abs_of_nonneg, this]⟩⟩
  obtain ⟨χ, v⟩ := cut (f := (b · - c)) (by fun_prop) (by simp +contextual)
  have p : 0 < ∫ u, χ u := χ.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (f := χ) χ.hasCompactSupport
    (v ▸ Set.indicator_nonneg fun _ m => sub_nonneg.2 m.out) (x := 0) (by simp [v, one, hi.le, sub_eq_zero, hi.ne'])
  refine ⟨_, h, _, half_pos p, ((tendsto_finsum χ).eventually_const_le (half_lt_self p)).mono fun g l => ((le_div_iff₀ (density_pos g)).1 l).trans ?_⟩
  rw [finsum_eq_sum_of_support_subset (s := h.inside g) _ (by simp +contextual [v]), cast_card]
  exact sum_le_sum fun t m => by rw [v, Set.indicator_of_mem (h.mem_inside.1 m)]; linarith [(r (address g t)).2]

theorem IsPlain.exists_near (h : IsPlain B) (W : AllFields τ L) (w : Pos) (j : ℝ) (p : 0 < δ) :
    ∃ l, ∀ᶠ x in generic W n, dist ((first W w x).model 1 (h.inside x.g) x.site fun _ => j / (w * density x.g)) (x.model W w l) ≤ δ := by
  obtain ⟨ε, e, small⟩ := exists_pos_mul_lt p (|j| / w)
  obtain ⟨χ, θ, l, near⟩ := h.near e
  refine ⟨(j • χ, w), (((tendsto_finsum θ).comp (tendsto_lattice W)).eventually_le_const l).mono fun x l => ?_⟩
  have := w.2; have r := density_pos x.g
  set S := h.inside x.g ∪ (vectors x.g χ ∪ vectors x.g θ)
  rw [Function.comp_apply, finsum_eq_sum_of_support_subset (s := S) _ (by simp +contextual [S])] at l
  rw [Acts.model_congr _ (fun _ _ => rfl) (ψ' := fun t => j * B.indicator 1 (address x.g t) / (w * density x.g)) (by simp +contextual),
    Acts.model_subset _ (S' := S) subset_union_left (by simp +contextual), FarPoint.model, x.frame_eq _ (S := S) (by simp +contextual [S])]
  refine (Acts.dist_model_le _ (by simp) ..).trans ?_
  simp only [div_self this.ne', sub_self, abs_zero, zero_add, CompactlySupportedContinuousMap.smul_apply, smul_eq_mul, ← sub_div, ← mul_sub, abs_div, abs_mul,
    abs_of_pos this, abs_of_pos r, ← sum_div, ← mul_sum, mul_div_mul_comm |j|]
  grw [sum_le_sum fun t _ => near (address x.g t), l, small.le]

variable [NeZero n] [HasCopies L]

theorem exists_kroneckerWithIdentity (W : AllFields τ L) (w : Pos) (z : a ≠ 0) : ∃ d : Divisor (FarGroup n) (Fin n → 𝔸) → ContinuousProfile n, (∀ E u, d E u = E (multIn n 𝔸 a *ᵥ u)) ∧
    ∀ x : GenericPoint W n, ∃ T : Frame x.field (FarGroup n) (Fin n → 𝔸),
      T.width = w ∧ T.unit = w.1⁻¹ ∧ T.sites = (levels W).sites ∧ T.K 0 = ⊤ ∧ ∀ E, T.K E = x.model w (d E, w) := by
  let h := (multGL n (.mk0 a z))⁻¹
  refine ⟨(·.divisorProfile.move h), fun E u => congrArg E (by simp [h, val_multGL, -Matrix.coe_units_inv]), fun x => ?_⟩
  have g := x.isGeneric.act (g := h) (inv_mem (multGL_mem _))
  have e (E) : (g.frame w).K E = x.model w (E.divisorProfile.move h, w) := by rw [g.frame_K, FarModel.act]; apply congrArg₂ <;> ext <;> simp [h]
  exact ⟨{ g.frame w with sites := _, countable := countable_levels W, on_K E := e E ▸ on_ultralimit (.of_forall fun i => (x.pt i).on_model ..) },
    g.frame_width w, g.frame_unit w, rfl, g.frame_K_zero w, e⟩

variable [Motives.HasReadings L]

theorem disjoint_second : Disjoint (levels W).sites (second W n w '' (levels W).sites) :=
  let ⟨_, _, d, l, _⟩ := (exists_second W n w).choose_spec; d.mono l (Set.image_mono l)

variable (W w) in
theorem both (x : FarPoint n) : Pair (first W w x) ((first W w x).move (second W n w)) := ⟨by simpa [Levels.sites_frame] using disjoint_second (W := W) (n := n) (w := w)⟩

variable (W w a ψ) in
def diagonal (x : FarPoint n) : L.Sub Unit := letI s := ((levels W).width (w * density x.g)).scale
  (both W w x).diag (embeddingInAlgebraicClosure₂ n a) (equation τ x ψ) (degree x.g ψ * density x.g) s s

theorem rk_diagonal (x : GenericPoint W n) (z : ∀ u, 0 ≤ ψ u) : rk (x.lim (diagonal W w ψ a)) = (max (w - ∫ u, ψ u) 0 / w) ^ 2 := by
  have t := (tendsto_degree ψ).comp ((tendsto_lattice W).comp x.tendsto)
  simp only [max_eq_left (z _)] at t
  refine tendsto_nhds_unique (tendsto_rk_ultralimit x.𝒰 _) (((((t.const_sub _).max tendsto_const_nhds).div_const _).pow 2).congr fun i => ?_)
  have r := density_pos (x.pt i).g
  rw [diagonal, Pair.rk_diag _ (scale_pos ..) (scale_pos ..) le_rfl le_rfl (by simp) (monic_equation _ z), scale_first, ← sub_mul]
  have (s : ℝ) : max (s * density (x.pt i).g) 0 = max s 0 * density (x.pt i).g := by rw [max_mul_of_nonneg _ _ r.le, zero_mul]
  simp only [Function.comp_apply, this]; field_simp

omit [NeZero n] in
theorem site_mult {x : FarPoint n} (h : x.IsLinear) (a t) : x.site (multAt x.g a *ᵥ t) = embeddingInAlgebraicClosure₂ n a * x.site t := by
  have e (t) : x.site t = x.α ⬝ᵥ (t ·) := by simp only [FarPoint.site, dotProduct, mul_comm]
  rw [e, e, ← smul_eq_mul, ← smul_dotProduct, ← mem_linearAt.1 h.mem a, ← Matrix.dotProduct_mulVec]
  exact congrArg _ (funext fun i => by simp [Matrix.mulVec, dotProduct])

theorem diagonal_le (x : GenericPoint W n) (z : ∀ u, 0 ≤ ψ u) {A B : ContinuousProfile n} (p : ∀ u, 0 ≤ A u) (q : ∀ u, 0 ≤ B u)
    (h : ∀ u v, 0 < A u → 0 < B v → A u + B v ≤ ψ (u - multIn n 𝔸 a *ᵥ v)) :
    x.lim (diagonal W w ψ a) ≤ x.lim fun y => y.model W w (A, w) ⊔ perm (second W n w) (y.model W w (B, w)) := by
  refine ultralimit_mono₄ ((x.isLinear.and (x.tendsto.eventually (eventually_injOn W (IsCompact.union A.hasCompactSupport B.hasCompactSupport)))).mono fun i ⟨lin, inj⟩ => ?_)
  generalize x.pt i = y at lin inj
  simp only [FarPoint.model, FarPoint.frame, div_self w.2.ne', ← Acts.map_model]
  refine (both W w y).le_model_sup (by simp) (by simp)
    (fun s m t k e => distinct_adm.2 (inj.ne (.inl (subset_tsupport A (mem_vectors.1 m))) (.inl (subset_tsupport A (mem_vectors.1 k))) e))
    (fun s m t k e => distinct_adm.2 (inj.ne (.inr (subset_tsupport B (mem_vectors.1 m))) (.inr (subset_tsupport B (mem_vectors.1 k))) e)) fun s m t k => ?_
  replace m := (p _).lt_of_ne' (mem_vectors.1 m); replace k := (q _).lt_of_ne' (mem_vectors.1 k)
  have l := h _ _ m k
  rw [← lin.stable.address_multAt, ← map_sub] at l
  refine ((both W w y).diag_le_kernel (scale_pos ..) (scale_pos ..) le_rfl le_rfl (by simp) (monic_equation y z) (b := y.site s) (b' := y.site t) (by simp) (by simp)
    m.le k.le l fun j => ?_).trans (by simp only [scale_first, le_rfl])
  rw [← site_mult lin, ← y.site_sub]
  exact dvd_prod_of_mem (fun t => (Width.N τ).root (y.site t) (ψ (address y.g t)) j) (mem_vectors.2 ((add_pos m k).trans_le l).ne')

theorem rational_diagonal (z : ∀ u, 0 ≤ ψ u) (o : a ≠ 0) : Rational W w (diagonal W w ψ a) := .of_near fun δ p => by
  obtain ⟨x⟩ : Nonempty (GenericPoint W n) := inferInstance
  obtain ⟨d, e, h⟩ := exists_kroneckerWithIdentity (n := n) W w one_ne_zero; obtain ⟨d', e', h'⟩ := exists_kroneckerWithIdentity (n := n) W w o
  obtain ⟨T, width, unit, sites, top, k⟩ := h x; obtain ⟨T', width', unit', sites', top', k'⟩ := h' x
  let φ : Profile (FarGroup n) := ψ.div
  have val (u) : φ (shift u) = ψ u := max_eq_left (z u)
  have le (x : GenericPoint W n) {A B} (b : IsBox φ A B) := diagonal_le (w := w) (a := a) x z (A := d A) (B := d' B) (by simp [e]) (by simp [e'])
    fun u v => by simpa [e, e', val] using b u (multIn n 𝔸 a *ᵥ v)
  have box (A B) : T.K A ⊔ (T'.move (second W n w)).K B = x.lim fun y => y.model W w (d A, w) ⊔ perm (second W n w) (y.model W w (d' B, w)) := by
    simp [k, k', GenericPoint.model, GenericPoint.lim]
  have eq := eq_D (T := T) (T' := T'.move (second W n w)) (ψ := φ) (by simpa [sites, sites'] using disjoint_second (W := W) (n := n) (w := w)) (by simp [top, top'])
    (fun A B b => (le x b).trans (box A B).ge) (le_of_eq <| by
      rw [rk_diagonal x z, Divisor.mass_eq_integral, ← integral_shift]; simp [width, width', unit, unit', val]; ring)
  obtain ⟨s, b, near⟩ := T.exists_boxes (T'.move (second W n w)) φ p
  have r := Rational.finsetInf s fun q => (Rational.left (W := W) (w := w) (d q.1, w)).sup (.right (d' q.2, w))
  have l (x : GenericPoint W n) := (Finset.le_inf fun q m => le x (b q m)).trans_eq (ultralimit_finsetInf ..).symm
  refine ⟨_, r, fun y => ?_⟩
  rw [dist_of_le (l y), rk_diagonal y z, ← rk_diagonal (a := a) x z]
  refine (sub_le_sub_right (r.rk_le y x) _).trans (le_trans ?_ near)
  rw [sub_le_iff_le_add', ← eq]; refine le_trans (le_of_eq (congrArg _ ?_)) (rk_le_rk_add_excess ..)
  simp only [Frame.box, top, show (T'.move (second W n w)).K 0 = ⊤ by simp [top'], inf_top_eq, top_inf_eq, box]; exact ultralimit_finsetInf ..

theorem polys_first (x : FarPoint n) (v) : (first W w x).polys Unit v = x.model W w (0, v * w) := by
  rw [FarPoint.model, FarPoint.frame, Acts.model_of_nonpos _ (by simp)]; simp [w.2.ne']

theorem rational_polys (v) : Rational W w fun x : FarPoint n => (first W w x).polys Unit v := by simpa only [polys_first] using .left _

theorem rational_triangle (z : 0 < t) (l : t ≤ 1) : Rational W w fun x : FarPoint n => triangle (both W w x) t := .of_eventually fun δ p => by
  obtain ⟨M, m, small⟩ := ((eventually_ge_atTop 2).and ((tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).eventually_le_const p)).exists
  refine ⟨_, .finsetSup _ fun k => (rational_polys _).inf ?_, .of_forall fun x => (dist_triangle_le _ (scale_pos ..) z l m).trans small⟩
  convert Rational.right (W := W) (n := n) (w := w) (0, t * (1 - k / M) * w) using 2
  simp only [← polys_first, ← Acts.model_zero _ (S := (∅ : Finset Unit)) (s := 0), Ordinary.Frame.move, Acts.map_model]

theorem IsPlain.eventually_injOn (h : IsPlain B) (W : AllFields τ L) : ∀ᶠ x in generic W n, Set.InjOn x.site (h.inside x.g) := by
  simpa [inside] using Far.eventually_injOn W h.compact

theorem IsPlain.rational_box (h : IsPlain B) (s t : ℝ) : Rational W w fun x =>
    box (first W w x) ((first W w x).move (second W n w)) (fun u : h.inside x.g => x.site u) (s / (w * density x.g)) (t / (w * density x.g)) :=
  .of_eventually fun δ p => by
    obtain ⟨l, a⟩ := h.exists_near W w s (half_pos p); obtain ⟨l', b⟩ := h.exists_near W w t (half_pos p)
    refine ⟨_, (Rational.left l).sup (.right l'), ?_⟩
    filter_upwards [a, b, h.eventually_injOn W] with x a b i
    rw [box_eq (both W w x) i]; simp only [Ordinary.Frame.move, Acts.map_model]
    grw [dist_sup_sup, Emb.dist_eq, a, b, add_halves]

theorem IsPlain.rational_order (h : IsPlain B) (z : 0 < t) :
    Rational W w fun x => order (both W w x) (fun u : h.inside x.g => x.site u) (t / (w * density x.g)) := .of_eventually fun δ p => by
  obtain ⟨C, _, card⟩ := exists_card_le h.compact
  obtain ⟨M, m, small⟩ := ((eventually_ge_atTop 2).and ((tendsto_const_div_atTop_nhds_zero_nat ((C * t / w) ^ 2 * 2)).eventually_le_const p)).exists
  refine ⟨_, .finsetInf (range (M + 1)) fun k => h.rational_box (t * (k / M)) (t * (1 - k / M)), ?_⟩
  filter_upwards [(tendsto_lattice W).eventually (card.and (((tendsto_density.const_mul_atTop w.2).const_div_atTop t).eventually_le_const one_pos))] with x ⟨card, l⟩
  have := w.2; have := density_pos x.g
  simp only [mul_div_right_comm t]
  grw [dist_order_le _ (scale_pos ..) (by positivity) l m, Fintype.card_coe, card 0 _ (by simp), ← small]
  apply le_of_eq; field_simp

end Grand.Tangent
