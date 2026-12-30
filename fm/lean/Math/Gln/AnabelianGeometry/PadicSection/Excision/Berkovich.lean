import Gln.AnabelianGeometry.PadicSection.Excision.TypeTwo

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Excision
open SectionsAndComplements.FunctionField₂ Curve Filter Topology
open scoped Pointwise IntermediateField ENNReal NNReal

variable {p : ℕ} [Fact p.Prime] {X : Curve p} {W : X.Cover} {v w : ValuationSubring X.Ω}
  {σ : X.Galois} {f g : X.Ω}

namespace BerkovichPoint
variable (x y : BerkovichPoint X)

theorem map_mul_of_ne (h0 : x f ≠ 0) (ht : x f ≠ ∞) (g : X.Ω) : x (f * g) = x f * x g := by
  by_cases hg : x g = ∞
  · have hf : f ≠ 0 := by rintro rfl; exact h0 x.map_zero
    have hi : x f⁻¹ ≠ ∞ := by simpa [x.map_inv hf] using h0
    rw [hg, ENNReal.mul_top h0]
    by_contra h
    rw [← inv_mul_cancel_left₀ hf g, x.map_mul hi h] at hg
    exact ENNReal.mul_ne_top hi h hg
  · exact x.map_mul ht hg

protected theorem map_pow (f : X.Ω) (n : ℕ) : x (f ^ n) = x f ^ n := by
  have key {g : X.Ω} (hg : x g ≠ ∞) : x (g ^ n) = x g ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, x.map_mul (ih ▸ ENNReal.pow_ne_top hg) hg, ih, pow_succ]
  by_cases h : x f = ∞
  · have hf : f ≠ 0 := by rintro rfl; simp at h
    have := key (g := f⁻¹) (by simp [x.map_inv hf, h])
    rwa [inv_pow, x.map_inv hf, x.map_inv (pow_ne_zero n hf), ← ENNReal.inv_pow, inv_inj] at this
  · exact key h

theorem map_sub_le (f g : X.Ω) : x (f - g) ≤ max (x f) (x g) := by
  simpa only [sub_eq_add_neg, x.map_neg] using x.map_add_le f (-g)

theorem map_sub_comm (f g : X.Ω) : x (f - g) = x (g - f) := by rw [← neg_sub, x.map_neg]

theorem map_add_eq_of_lt (h : x g < x f) : x (f + g) = x f := by
  refine ((x.map_add_le f g).trans (max_le le_rfl h.le)).antisymm ?_
  simpa [h.not_ge] using x.map_sub_le (f + g) g

theorem map_prime : x (p : X.Ω) = (p : ℝ≥0∞)⁻¹ := by
  have := x.map_padic p
  rwa [map_natCast, map_natCast, ← ofReal_norm, Padic.norm_p,
    ENNReal.ofReal_inv_of_pos (mod_cast (Fact.out : p.Prime).pos), ENNReal.ofReal_natCast] at this

theorem valuation_lt_one_iff : x.ring.valuation f < 1 ↔ x f < 1 := by
  by_cases hf : f = 0
  · simp [hf]
  · rw [← x.ring.mem_nonunits_iff, x.ring.mem_nonunits_iff_or]
    simp [hf, x.map_inv hf]

theorem valuation_eq_one_iff : x.ring.valuation f = 1 ↔ x f = 1 := by
  rw [eq_iff_le_not_lt, valuation_lt_one_iff, x.ring.valuation_le_one_iff, mem_ring,
    ← eq_iff_le_not_lt]

theorem isPadic_ring : X.IsPadic x.ring := fun a => by
  rw [mem_ring, x.map_padic, ← ofReal_norm, ENNReal.ofReal_le_one]

theorem ring_smul (σ : X.Galois) : (σ • x).ring = σ • x.ring := by
  ext f
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
  rfl

variable (p) in
private theorem exists_radius {a b : ℝ≥0∞} (h : a < b) :
    ∃ (s : ℝ≥0) (n : ℕ) (m : ℤ), a < s ∧ s < b ∧ n ≠ 0 ∧ s ^ n = ‖(p : ℚ_[p]) ^ m‖₊ := by
  obtain ⟨a', ha, h⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h
  obtain ⟨b', h, hb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h
  have hp : (1 : ℝ) < p := mod_cast (Fact.out : p.Prime).one_lt
  have h0 : (0 : ℝ) < a' := ENNReal.coe_pos.1 (pos_of_gt ha)
  have h1 : (a' : ℝ) < b' := mod_cast h
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (Real.logb_lt_logb hp h0 h1)
  rw [Real.logb_lt_iff_lt_rpow hp h0] at hq
  rw [Real.lt_logb_iff_rpow_lt hp (h0.trans h1)] at hq'
  refine ⟨(p : ℝ≥0) ^ (q : ℝ), q.den, -q.num, ha.trans (ENNReal.coe_lt_coe.2 hq),
    lt_trans (ENNReal.coe_lt_coe.2 hq') hb, q.den_nz, NNReal.eq ?_⟩
  have : (q : ℝ) * q.den = q.num := mod_cast q.mul_den_eq_num
  rw [← NNReal.rpow_mul_natCast, this]
  simp

theorem apply_eq_of_le {E : Subfield X.Ω} (hx : ∀ f ∈ E, f ∈ w → x f ≤ 1)
    (hy : ∀ f ∈ E, f ∈ w → y f ≤ 1) (hf : f ∈ E) : x f = y f := by
  by_contra hne
  wlog h : x f < y f generalizing x y
  · exact this y x hy hx (Ne.symm hne) ((not_lt.1 h).lt_of_ne' hne)
  obtain ⟨s, n, m, hxs, hsy, hn, hs⟩ := exists_radius p h
  have h0 : (s : ℝ≥0∞) ^ n ≠ 0 := pow_ne_zero n (pos_of_gt hxs).ne'
  have hp : (p : X.Ω) ^ m ≠ 0 := zpow_ne_zero m (mod_cast (Fact.out : p.Prime).ne_zero)
  have hE : f ^ n / (p : X.Ω) ^ m ∈ E := div_mem (pow_mem hf n) (zpow_mem (natCast_mem E p) m)
  have key (z : BerkovichPoint X) : z f ^ n = s ^ n * z (f ^ n / (p : X.Ω) ^ m) := by
    have := z.map_padic ((p : ℚ_[p]) ^ m)
    rw [map_zpow₀, map_zpow₀, map_natCast, map_natCast, enorm_eq_nnnorm, ← hs,
      ENNReal.coe_pow] at this
    rw [← this, ← z.map_mul_of_ne (this ▸ h0) (by simp [this]), mul_div_cancel₀ _ hp, z.map_pow]
  have hw : f ^ n / (p : X.Ω) ^ m ∉ w := fun hw => (ENNReal.pow_lt_pow_left hn hsy).not_ge <|
    (key y).trans_le (mul_le_of_le_one_right' (hy _ hE hw))
  have := hx _ (inv_mem hE) ((w.mem_or_inv_mem _).resolve_left hw)
  rw [x.map_inv (ne_of_mem_of_not_mem w.zero_mem hw).symm, ENNReal.inv_le_one] at this
  exact (ENNReal.pow_lt_pow_left hn hxs).not_ge ((le_mul_of_one_le_right' this).trans (key x).ge)

theorem eq_of_le (hx : w ≤ x.ring) (hy : w ≤ y.ring) : x = y :=
  BerkovichPoint.ext <| funext fun _ =>
    apply_eq_of_le x y (E := ⊤) (fun _ _ h => hx h) (fun _ _ h => hy h) trivial

theorem ring_injective : Function.Injective (ring (X := X)) := fun x y h => eq_of_le x y le_rfl h.le

theorem apply_eq_of_isAlgebraic (hf : IsAlgebraic X.k f) : x f = y f :=
  apply_eq_of_le x y (E := X.constants.toSubfield) (w := x.ring) (fun _ _ h => h)
    (fun _ h => (x.isPadic_ring.mem_iff y.isPadic_ring (mem_algebraicClosure_iff.1 h)).1)
    (mem_algebraicClosure_iff.2 hf)

theorem ne_zero_of_isAlgebraic (hf : IsAlgebraic X.k f) (h0 : f ≠ 0) : x f ≠ 0 := by
  intro h
  let _ : Algebra ℚ_[p] X.Ω := ((algebraMap X.k X.Ω).comp (algebraMap ℚ_[p] X.k)).toAlgebra
  have : IsScalarTower ℚ_[p] X.k X.Ω := .of_algebraMap_eq' rfl
  have key (g : X.Ω) (hg : g ∈ Algebra.adjoin ℚ_[p] {f}) : x g ≠ ∞ := by
    induction hg using Algebra.adjoin_induction with
    | mem g hg => simp [Set.mem_singleton_iff.1 hg, h]
    | algebraMap a => exact (x.map_padic a).trans_ne enorm_ne_top
    | add a b _ _ ha hb => exact ne_top_of_le_ne_top (by simp [ha, hb]) (x.map_add_le a b)
    | mul a b _ _ ha hb => exact (x.map_mul ha hb).trans_ne (ENNReal.mul_ne_top ha hb)
  exact key _ (isIntegral_trans f hf.isIntegral).inv_mem_adjoin (by simp [x.map_inv h0, h])

theorem ne_top_of_isAlgebraic (hf : IsAlgebraic X.k f) : x f ≠ ∞ := by
  by_cases h0 : f = 0
  · simp [h0]
  · simpa [x.map_inv h0] using x.ne_zero_of_isAlgebraic hf.inv (inv_ne_zero h0)

section Construction
variable {a b : w.ValueGroup} {s t : ℝ≥0}

private def HasSize (a : w.ValueGroup) (s : ℝ≥0) : Prop :=
  ∃ (n : ℕ) (c : ℚ_[p]), n ≠ 0 ∧ a ^ n = w.valuation (algebraMap X.k X.Ω (algebraMap ℚ_[p] X.k c)) ∧
    s ^ n = ‖c‖₊

private theorem HasSize.mul (ha : HasSize a s) (hb : HasSize b t) : HasSize (a * b) (s * t) := by
  obtain ⟨n, c, hn, ha, hs⟩ := ha
  obtain ⟨m, d, hm, hb, ht⟩ := hb
  refine ⟨n * m, c ^ m * d ^ n, mul_ne_zero hn hm, ?_, ?_⟩ <;> rw [mul_pow, pow_mul, pow_mul']
  · simp only [ha, hb, _root_.map_mul, map_pow]
  · simp only [hs, ht, nnnorm_mul, nnnorm_pow]

private theorem HasSize.inv (ha : HasSize a s) : HasSize a⁻¹ s⁻¹ := by
  obtain ⟨n, c, hn, ha, hs⟩ := ha
  exact ⟨n, c⁻¹, hn, by simp [ha], by simp [hs]⟩

private theorem HasSize.eq_zero_iff (ha : HasSize a s) : a = 0 ↔ s = 0 := by
  obtain ⟨n, c, hn, ha, hs⟩ := ha
  rw [← pow_eq_zero_iff hn, ha, ← pow_eq_zero_iff (a := s) hn, hs]
  simp

private theorem HasSize.le (ha : HasSize a s) (hb : HasSize b t) (hw : X.IsPadic w) (h : a ≤ b) :
    s ≤ t := by
  by_cases h0 : t = 0
  · simp [ha.eq_zero_iff.1 (by simpa [hb.eq_zero_iff.2 h0] using h)]
  obtain ⟨n, c, hn, hab, hst⟩ := ha.mul hb.inv
  rw [← div_le_one (pos_iff_ne_zero.2 h0), div_eq_mul_inv, ← pow_le_one_iff hn, hst]
  refine (hw c).1 (w.mem_of_valuation_le_one _ ?_)
  rw [← hab]
  exact pow_le_one' (mul_inv_le_one_of_le₀ h (by simp)) n

variable (w) in
private theorem exists_hasSize {r r' : ℝ≥0∞} (h : r < r') :
    ∃ (a : w.ValueGroup) (s : ℝ≥0), HasSize a s ∧ r < s ∧ s < r' := by
  obtain ⟨s, n, m, hr, hr', hn, hs⟩ := exists_radius p h
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq
    (algebraMap X.k X.Ω (algebraMap ℚ_[p] X.k ((p : ℚ_[p]) ^ m))) hn.bot_lt
  exact ⟨w.valuation c, s, ⟨n, _, hn, by rw [← hc, map_pow], hs⟩, hr, hr'⟩

private def size (a : w.ValueGroup) : ℝ≥0∞ := ⨅ (s : ℝ≥0) (_ : ∃ b, HasSize b s ∧ a ≤ b), s

private theorem HasSize.size_le (hb : HasSize b s) (h : a ≤ b) : size a ≤ s := iInf₂_le s ⟨b, hb, h⟩

private theorem HasSize.le_size (hb : HasSize b s) (hw : X.IsPadic w) (h : b ≤ a) : s ≤ size a :=
  le_iInf₂ fun _ ⟨_, hc, h'⟩ => ENNReal.coe_le_coe.2 (hb.le hc hw (h.trans h'))

private theorem HasSize.le_of_size_lt (hb : HasSize b s) (hw : X.IsPadic w) (h : size a < s) : a ≤ b :=
  le_of_not_ge fun h' => (hb.le_size hw h').not_gt h

private theorem HasSize.le_of_lt_size (hb : HasSize b s) (h : s < size a) : b ≤ a :=
  le_of_not_ge fun h' => (hb.size_le h').not_gt h

private theorem size_mono : Monotone (size (w := w)) := fun _ _ h =>
  le_iInf₂ fun _ ⟨_, hc, h'⟩ => hc.size_le (h.trans h')

private theorem size_inv (hw : X.IsPadic w) (ha : a ≠ 0) : size a⁻¹ = (size a)⁻¹ := by
  refine le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_) <;>
    obtain ⟨b, s, hb, h₁, h₂⟩ := exists_hasSize w h <;>
    have hs : s ≠ 0 := mod_cast (pos_of_gt h₁).ne'
  · have := hb.inv.size_le (le_inv_of_le_inv₀ (zero_lt_iff.2 (hb.eq_zero_iff.not.2 hs))
      (hb.le_of_lt_size h₂))
    rw [ENNReal.coe_inv hs, ENNReal.le_inv_iff_le_inv] at this
    exact this.not_gt h₁
  · have := hb.inv.le_size hw (inv_le_of_inv_le₀ (zero_lt_iff.2 ha) (hb.le_of_size_lt hw h₁))
    rw [ENNReal.coe_inv hs, ENNReal.inv_le_iff_inv_le] at this
    exact this.not_gt h₂

private theorem size_mul (hw : X.IsPadic w) (ha : size a ≠ ∞) (hb : size b ≠ ∞) :
    size (a * b) = size a * size b := by
  refine le_antisymm (ENNReal.le_mul_of_forall_lt (.inr hb) (.inl ha) fun r h r' h' => ?_)
    (ENNReal.mul_le_of_forall_lt fun r h r' h' => ?_) <;>
    obtain ⟨c, s, hc, s₁, s₂⟩ := exists_hasSize w h <;>
    obtain ⟨d, t, hd, t₁, t₂⟩ := exists_hasSize w h'
  · exact ((hc.mul hd).size_le (mul_le_mul' (hc.le_of_size_lt hw s₁) (hd.le_of_size_lt hw t₁))).trans
      (mul_le_mul' s₂.le t₂.le)
  · exact (mul_le_mul' s₁.le t₁.le).trans
      ((hc.mul hd).le_size hw (mul_le_mul' (hc.le_of_lt_size s₂) (hd.le_of_lt_size t₂)))

end Construction

theorem exists_le_ring (hw : X.IsPadic w) : ∃ x : BerkovichPoint X, w ≤ x.ring := by
  have h (c : ℚ_[p]) : HasSize (w.valuation (algebraMap X.k X.Ω (algebraMap ℚ_[p] X.k c))) ‖c‖₊ :=
    ⟨1, c, one_ne_zero, pow_one _, pow_one _⟩
  refine ⟨{
    toFun f := size (w.valuation f)
    map_padic c := ((h c).size_le le_rfl).antisymm ((h c).le_size hw le_rfl)
    map_inv hf := by rw [map_inv₀, size_inv hw (by simpa using hf)]
    map_add_le f g := (size_mono (w.valuation.map_add f g)).trans size_mono.map_max.le
    map_mul hf hg := by rw [_root_.map_mul, size_mul hw hf hg] }, fun f hf => ?_⟩
  simpa using (h 1).size_le (a := w.valuation f) (by simpa using (w.valuation_le_one_iff f).2 hf)

theorem exists_ring_eq (hv : X.IsTypeTwo v) : ∃ x : BerkovichPoint X, x.ring = v := by
  obtain ⟨x, hx⟩ := exists_le_ring hv.isPadic
  refine ⟨x, le_antisymm (fun f hf => ?_) hx⟩
  obtain ⟨c, hc, h⟩ := exists_constant_valuation_eq hv f
  obtain ⟨u, hu⟩ := (v.valuation_le_iff _ _).1 h.ge
  rw [← v.valuation_le_one_iff, h, v.valuation_le_one_iff, hv.isPadic.mem_iff x.isPadic_ring hc, ← hu]
  exact mul_mem (hx u.2) hf

theorem ne_top_of_isTypeTwo (hx : X.IsTypeTwo x.ring) (f : X.Ω) : x f ≠ ∞ := by
  obtain ⟨c, hc, h⟩ := exists_constant_valuation_eq hx f
  obtain ⟨u, rfl⟩ := (x.ring.valuation_le_iff _ _).1 h.le
  have hu : x u ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top u.2
  have hc := x.ne_top_of_isAlgebraic hc
  exact (x.map_mul hu hc).trans_ne (ENNReal.mul_ne_top hu hc)

theorem exists_of_isPlace (hw : IsPlace X.k w) :
    ∃ x : BerkovichPoint X, (∀ f, f ∈ w ↔ x f ≠ ∞) ∧ ∀ σ : X.Galois, Inertial w σ → σ • x = x := by
  classical
  obtain ⟨v, hv⟩ := exists_isPadic X
  obtain ⟨y, -⟩ := exists_le_ring hv
  choose! c hc hfc using fun f (hf : f ∈ w) => exists_value hw hf
  have const {a : X.Ω} (ha : IsAlgebraic X.k a) : a ∈ w := by
    by_cases h0 : a = 0
    · exact h0 ▸ w.zero_mem
    · exact w.mem_of_valuation_le_one _ (valuation_eq_one_of_isAlgebraic hw ha h0).le
  have ideal {f g : X.Ω} (hf : f ∈ w.nonunits) (hg : g ∈ w) : f * g ∈ w.nonunits := by
    rw [w.mem_nonunits_iff, _root_.map_mul]
    exact mul_lt_one_of_lt_of_le hf ((w.valuation_le_one_iff g).2 hg)
  let N (f : X.Ω) : ℝ≥0∞ := if f ∈ w then y (c f) else ∞
  have top {f : X.Ω} (hf : f ∉ w) : N f = ∞ := by simp [N, hf]
  have fin {f : X.Ω} (hf : f ∈ w) : N f = y (c f) := by simp [N, hf]
  have val {f a : X.Ω} (ha : IsAlgebraic X.k a) (h : f - a ∈ w.nonunits) : N f = y a := by
    have hf : f ∈ w := by simpa using add_mem (w.nonunits_subset h) (const ha)
    rw [fin hf, value_unique hw (hc f hf) ha (hfc f hf) h]
  have mem (f : X.Ω) : f ∈ w ↔ N f ≠ ∞ :=
    ⟨fun hf => (fin hf).trans_ne (y.ne_top_of_isAlgebraic (hc f hf)), not_imp_comm.1 top⟩
  have zero {f : X.Ω} (hf : f⁻¹ ∉ w) : N f = 0 :=
    (val isAlgebraic_zero (by simpa using w.mem_nonunits_iff_or.2 (.inr hf))).trans y.map_zero
  have mul {f g : X.Ω} (hf : f ∈ w) (hg : g ∈ w) : N (f * g) = N f * N g := by
    rw [fin hf, fin hg,
      ← y.map_mul (y.ne_top_of_isAlgebraic (hc f hf)) (y.ne_top_of_isAlgebraic (hc g hg))]
    refine val ((hc f hf).mul (hc g hg)) ?_
    convert add_mem (ideal (hfc f hf) hg) (ideal (hfc g hg) (const (hc f hf))) using 1
    ring
  refine ⟨⟨N, fun a => ?_, fun {f} h0 => ?_, fun f g => ?_,
    fun hf hg => mul ((mem _).2 hf) ((mem _).2 hg)⟩, mem, fun σ hσ => ?_⟩
  · exact (val (isAlgebraic_algebraMap _) (by rw [sub_self]; exact zero_mem _)).trans (y.map_padic a)
  · by_cases hf : f ∈ w
    · by_cases hi : f⁻¹ ∈ w
      · refine ENNReal.eq_inv_of_mul_eq_one_left ?_
        rw [← mul hi hf, val isAlgebraic_one (by simp [h0]), y.map_one]
      · rw [top hi, zero hi, ENNReal.inv_zero]
    · rw [top hf, zero (by rwa [inv_inv]), ENNReal.inv_top]
  · by_cases h : f ∈ w ∧ g ∈ w
    · rw [fin h.1, fin h.2, val ((hc f h.1).add (hc g h.2))
        (add_sub_add_comm f g _ _ ▸ add_mem (hfc f h.1) (hfc g h.2))]
      exact y.map_add_le _ _
    · rcases not_and_or.1 h with h | h <;> simp [top h]
  · refine (inv_smul_eq_iff.1 (BerkovichPoint.ext (funext fun f => ?_))).symm
    show N (σ f) = N f
    by_cases hf : f ∈ w
    · rw [fin hf, val (hc f hf) (by simpa using add_mem (hσ.2 f hf) (hfc f hf))]
    · rw [top hf, top ((hσ.1 f).not.2 hf)]

protected theorem continuous_apply (f : X.Ω) : Continuous fun x : BerkovichPoint X => x f :=
  (continuous_apply f).comp continuous_induced_dom

instance instT2Space : T2Space (BerkovichPoint X) :=
  .of_injective_continuous (f := toFun) (fun _ _ => BerkovichPoint.ext) continuous_induced_dom

instance instCompactSpace : CompactSpace (BerkovichPoint X) := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.2 fun u _ => ?_⟩
  have limit (f : X.Ω) : ∃ a, Tendsto (fun x : BerkovichPoint X => x f) u (𝓝 a) :=
    ⟨_, (u.map _).le_nhds_lim⟩
  choose N h using limit
  refine ⟨⟨N, fun a => ?_, fun {f} hf => ?_, fun f g => ?_, fun {f g} hf hg => ?_⟩, trivial, ?_⟩
  · exact tendsto_nhds_unique (h _) (tendsto_const_nhds.congr fun x => (x.map_padic a).symm)
  · exact tendsto_nhds_unique (h _) ((h f).inv.congr fun x => (x.map_inv hf).symm)
  · exact le_of_tendsto_of_tendsto' (h _) ((h f).max (h g)) fun x => x.map_add_le f g
  · refine tendsto_nhds_unique (h _) ((ENNReal.Tendsto.mul (h f) (.inr hg) (h g) (.inr hf)).congr' ?_)
    filter_upwards [(h f).eventually_ne hf, (h g).eventually_ne hg] with x hf hg
    exact (x.map_mul hf hg).symm
  · rw [nhds_induced]
    exact (tendsto_pi_nhds.2 h).le_comap

instance instContinuousSMulGalois : ContinuousSMul X.Galois (BerkovichPoint X) := by
  refine ⟨continuous_induced_rng.2 <| continuous_pi fun f => continuous_iff_continuousAt.2 fun q => ?_⟩
  refine ((BerkovichPoint.continuous_apply (q.1⁻¹ f)).comp continuous_snd).continuousAt.congr ?_
  have : IsOpen {r : X.Galois × BerkovichPoint X | q.1 * r.1⁻¹ ∈ MulAction.stabilizer X.Galois f} :=
    (stabilizer_isOpen_of_isIntegral f).preimage (continuous_const.mul continuous_fst.inv)
  filter_upwards [this.mem_nhds (x := q) (by simp)] with r hr
  exact congrArg r.2.toFun (q.1.symm_apply_eq.2 hr.symm)

end BerkovichPoint

theorem isClosed_pointsOver (W : X.Cover) (v : ValuationSubring X.Ω) : IsClosed (pointsOver W v) := by
  rw [show pointsOver W v = ⋂ (f) (_ : f ∈ W) (_ : f ∈ v), {x : BerkovichPoint X | x f ≤ 1} by
    ext; simp [pointsOver]]
  exact isClosed_iInter fun f => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le (BerkovichPoint.continuous_apply f) continuous_const

theorem smul_mem_pointsOver (hσ : σ ∈ W.fixingSubgroup) {x : BerkovichPoint X} :
    σ • x ∈ pointsOver W v ↔ x ∈ pointsOver W v :=
  forall₂_congr fun f hf => by rw [x.smul_apply, mem_iff_forall_fixed.1 hf _ (inv_mem hσ)]

theorem smul_mem_pointsOver_of_smul_eq {Z : X.Cover} (hσ : σ ∈ Z.fixingSubgroup) (hv : σ • v = v)
    {x : BerkovichPoint X} :
    σ • x ∈ pointsOver (Z ⊔ X.geometric) v ↔ x ∈ pointsOver (Z ⊔ X.geometric) v := by
  refine ⟨fun h f hf hfv => ?_, fun h f hf hfv => ?_⟩
  · simpa [x.smul_apply] using h _ (apply_mem_sup hσ hf) ((smul_eq_iff_forall.1 hv f).2 hfv)
  · exact h _ (apply_mem_sup (inv_mem hσ) hf) ((smul_eq_iff_forall.1 hv _).1 (by simpa using hfv))

theorem mem_pointsOver_iff {x₀ x : BerkovichPoint X} :
    x ∈ pointsOver W x₀.ring ↔ ∃ σ ∈ W.fixingSubgroup, σ • x₀ = x := by
  refine ⟨fun h => ?_, fun ⟨σ, hσ, h⟩ => h ▸ (smul_mem_pointsOver hσ).2 fun _ _ h => h⟩
  have : x.ring ∈ X.fibre W x₀.ring := fun f hf => by
    rw [x.mem_ring, x.apply_eq_of_le x₀ (E := W.toSubfield) h (fun _ _ h => h) hf, x₀.mem_ring]
  obtain ⟨σ, hσ, h⟩ := mem_fibre_iff_smul.1 this
  exact ⟨σ, hσ, BerkovichPoint.ring_injective ((x₀.ring_smul σ).trans h)⟩

theorem exists_fixed_notMem_pointsOver (hv : X.IsTypeTwo v) (W : X.Cover) (hw : IsPlace X.k w) :
    ∃ x ∉ pointsOver W v, ∀ σ : X.Galois, Inertial w σ → σ • x = x := by
  obtain ⟨x₀, rfl⟩ := BerkovichPoint.exists_ring_eq hv
  obtain ⟨x, hx, hfix⟩ := BerkovichPoint.exists_of_isPlace hw
  refine ⟨x, fun h => ?_, hfix⟩
  obtain ⟨σ, -, rfl⟩ := mem_pointsOver_iff.1 h
  exact hw.ne (top_unique fun f _ => (hx f).2 (x₀.ne_top_of_isTypeTwo hv _))

end MainClauses.AnabelianReciprocity.PadicSection.Excision
