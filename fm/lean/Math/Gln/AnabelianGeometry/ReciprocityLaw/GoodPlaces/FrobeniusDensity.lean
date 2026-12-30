import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.Density
import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.Chebotarev

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.GoodPlaces
open NumberField Filter Topology Asymptotics Matrix Galois Galois.Density

variable {K : Type} [Field K] [NumberField K]

variable (K) in
def placesBelow (x : ℝ) : Finset (Place K) := (finite_below (placeNorm K) .univ ⌊x⌋₊).toFinset

theorem mem_placesBelow {x : ℝ} {v : Place K} : v ∈ placesBelow K x ↔ (placeNorm K v : ℝ) ≤ x := by
  simp only [placesBelow, Set.Finite.mem_toFinset, Set.mem_univ, true_and]
  exact Nat.le_floor_iff' (placeNorm_pos K v).ne'

def theta (a : Place K → ℝ) (x : ℝ) : ℝ := ∑ v ∈ placesBelow K x, a v * Real.log (placeNorm K v)

def HasLogMean (a : Place K → ℝ) (m : ℝ) : Prop := Tendsto (fun x => theta a x / x) atTop (𝓝 m)

variable {a b : Place K → ℝ} {m m' : ℝ}

theorem hasLogMean_zero : HasLogMean (fun _ : Place K => 0) 0 := by simp [HasLogMean, theta]

theorem HasLogMean.add (h : HasLogMean a m) (h' : HasLogMean b m') :
    HasLogMean (fun v => a v + b v) (m + m') := by
  simpa only [HasLogMean, theta, add_mul, Finset.sum_add_distrib, add_div] using Tendsto.add h h'

theorem HasLogMean.const_mul (h : HasLogMean a m) (c : ℝ) :
    HasLogMean (fun v => c * a v) (c * m) := by
  simpa only [HasLogMean, theta, mul_assoc, ← Finset.mul_sum, mul_div_assoc]
    using Tendsto.const_mul c h

theorem HasLogMean.of_eventuallyEq (h : HasLogMean a m) (hab : a =ᶠ[cofinite] b) :
    HasLogMean b m := by
  suffices HasLogMean (fun v => b v - a v) 0 by simpa using h.add this
  have fin := eventually_cofinite.1 hab
  refine (tendsto_id.const_div_atTop
    (∑ v ∈ fin.toFinset, (b v - a v) * Real.log (placeNorm K v))).congr' ?_
  filter_upwards [(eventually_all_finset fin.toFinset).2 fun v _ =>
    eventually_ge_atTop (placeNorm K v : ℝ)] with x hx
  exact congrArg (· / x) (Finset.sum_subset (fun v hv => mem_placesBelow.2 (hx v hv))
    fun v _ hv => by simp_all)

theorem count_eq_sum (B : Set (Place K)) (x : ℕ) :
    count (placeNorm K) B x = ∑ v ∈ placesBelow K x, B.indicator 1 v := by
  classical
  simp only [Set.indicator_apply, Pi.one_apply, Finset.sum_boole, count, ← Set.ncard_coe_finset]
  congr 2
  ext v
  simp [mem_placesBelow, and_comm]

theorem count_mul_log_le (B : Set (Place K)) (x : ℕ) : count (placeNorm K) B x * Real.log x ≤
    2 * theta (B.indicator 1) x + theta (fun _ : Place K => 1) √x * (Real.log x / Real.log 2) := by
  classical
  have sub : placesBelow K √x ⊆ placesBelow K x := fun v hv => mem_placesBelow.2
    ((mem_placesBelow.1 hv).trans (Real.sqrt_le_iff.2 ⟨by positivity,
      mod_cast Nat.le_self_pow two_ne_zero x⟩))
  rw [count_eq_sum, theta, theta, ← Finset.inter_eq_right.2 sub, ← Finset.sum_ite_mem,
    Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v hv => ?_
  have two : (2 : ℝ) ≤ placeNorm K v := PrimeSums.two_le_absNorm v
  have hx : (0 : ℝ) < x := by linarith [mem_placesBelow.1 hv]
  have l2 := Real.log_pos one_lt_two
  have lv := Real.log_le_log two_pos two
  have lx := Real.log_natCast_nonneg x
  by_cases hB : v ∈ B
  · simp only [Set.indicator_of_mem hB, Pi.one_apply, one_mul]
    split_ifs with h
    · have := mul_le_mul_of_nonneg_right lv (div_nonneg lx l2.le)
      rw [mul_div_cancel₀ _ l2.ne'] at this
      linarith
    · have := Real.log_le_log (Real.sqrt_pos.2 hx) (not_le.1 (mt mem_placesBelow.2 h)).le
      rw [Real.log_sqrt hx.le] at this
      linarith
  · simp only [Set.indicator_of_notMem hB, zero_mul]
    split_ifs <;> positivity

theorem naturalDensityOne_of_hasLogMean (h : IntegralRep.Main)
    (one : HasLogMean (fun _ : Place K => 1) 1) {S : Set (Place K)}
    (hS : ∀ ε > 0, ∃ B m, Sᶜ ⊆ B ∧ m < ε ∧ HasLogMean (B.indicator 1) m) : NaturalDensityOne S := by
  refine (naturalDensityOne_iff h S).2 (.of_bound fun ε hε => ?_)
  obtain ⟨B, m, hB, hm, mean⟩ := hS _ (half_pos hε)
  have small : Tendsto (fun x => Real.log x / √x) atTop (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow] using
      (isLittleO_log_rpow_atTop one_half_pos).tendsto_div_nhds_zero
  have lt := ((Tendsto.const_mul 2 mean).add (((one.comp Real.tendsto_sqrt_atTop).mul
    small).div_const (Real.log 2))).eventually_lt (Tendsto.const_mul ε one) (by simp; linarith)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (lt.and (eventually_gt_atTop 1))]
    with x ⟨lt, hx⟩
  simp only [Real.norm_eq_abs, abs_count]
  refine (count_mono _ hB le_rfl).trans (le_of_mul_le_mul_right ?_ (Real.log_pos hx))
  have le : theta (fun _ : Place K => 1) x ≤ count (placeNorm K) .univ x * Real.log x := by
    rw [count_eq_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun v hv => by
      simpa using Real.log_le_log (Nat.cast_pos.2 (placeNorm_pos K v)) (mem_placesBelow.1 hv)
  rw [mul_assoc]
  refine (count_mul_log_le B x).trans (le_trans ?_ (mul_le_mul_of_nonneg_left le hε.le))
  rw [Function.comp, div_mul_div_comm, Real.mul_self_sqrt (by positivity)] at lt
  rw [← div_le_div_iff_of_pos_right (one_pos.trans hx)]
  linear_combination lt

variable {ℓ n : ℕ} [Fact ℓ.Prime]

omit [NumberField K] in
theorem count_eq_one {ρ : IntegralRep.Rep K ℓ n} (c : ρ.Series) {w : Fin n → PadicAlgCl ℓ}
    (h0 : w ≠ 0) (hw : ∀ σ, ρ.mat σ *ᵥ w = w) {I : Type} [Fintype I] [Nonempty I]
    (s : I → GaloisGroup K) (hs : ∀ x, ∃ t : PadicAlgCl ℓ, ∑ i, ρ.mat (s i) *ᵥ x = t • w) :
    c.count 0 = 1 := by
  classical
  have step (i) : (if ∀ σ, (c.factor i).mat σ = 1 then 1 else 0) +
      (if w ∈ c.V i.castSucc then 1 else 0) = if w ∈ c.V i.succ then 1 else 0 := by
    obtain ⟨π, hπ, hker⟩ := c.quotient i
    suffices (∀ σ, (c.factor i).mat σ = 1) ↔ w ∈ c.V i.succ ∧ π w ≠ 0 by
      simp only [this, ← hker, Submodule.mem_inf, LinearMap.mem_ker]
      grind
    refine ⟨fun h => ?_, fun ⟨hV, hπw⟩ σ => ?_⟩
    · have : NeZero (c.dim i) := ⟨(c.irreducible i).1.ne'⟩
      obtain ⟨x, hx, h1⟩ := hπ.onto.ge (Submodule.mem_top (x := 1))
      obtain ⟨t, ht⟩ := hs x
      have ne : t • π w ≠ 0 := by
        rw [← map_smul, ← ht]
        simp [hπ.comm _ x hx, h, h1, funext_iff]
      exact ⟨(Submodule.smul_mem_iff _ (left_ne_zero_of_smul ne)).1
        (ht ▸ sum_mem fun _ _ => hπ.stable _ x hx), right_ne_zero_of_smul ne⟩
    · have fix (σ x) (hx : x ∈ Submodule.span (PadicAlgCl ℓ) {π w}) :
          (c.factor i).mat σ *ᵥ x = x := by
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hx
        rw [mulVec_smul, ← hπ.comm σ w hV, hw]
      have top := ((c.irreducible i).2 (.span _ {π w}) fun σ x hx => by
        rwa [fix σ x hx]).resolve_left (by simpa)
      exact ext_iff_mulVec.2 fun x => by rw [fix σ x (top.ge trivial), one_mulVec]
  have := (Fin.sum_univ_succ fun i => if w ∈ c.V i then 1 else 0).symm.trans
    (Fin.sum_univ_castSucc _)
  simp only [← step, Finset.sum_add_distrib, c.first, c.last, Submodule.mem_bot, h0,
    Submodule.mem_top, reduceIte] at this
  simp only [IntegralRep.Rep.Series.count, pow_zero, one_smul, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Finset.card_filter]
  omega

theorem hasLogMean_trace (H : IntegralRep.Theorems K ℓ) {ρ : IntegralRep.Rep K ℓ n} (hn : 0 < n)
    (c : ρ.Series) {t : GaloisGroup K → ℕ} (ht : ∀ σ, (ρ.mat σ).trace = t σ) (hle : ∀ σ, t σ ≤ n)
    {φ : Place K → GaloisGroup K} (hφ : ∀ v, IsFrobenius v (φ v)) :
    HasLogMean (fun v => t (φ v)) (c.count 0) := by
  classical
  have he : ρ.HasExponent 0 :=
    ⟨n, Chebotarev.densityOne_of_forall fun v σ _ => ⟨t σ, by simp [ht, hle]⟩⟩
  obtain ⟨w, hw⟩ := H.purity n ρ ⟨_, he⟩ c
  obtain ⟨a, ha, hO⟩ := (H.riemann n ρ 0 ⟨by simpa using he,
    fun θ hθ => le_trans (by gcongr; omega) ((hw.exponent hn).2 hθ)⟩ c).primeSum
  refine HasLogMean.of_eventuallyEq (a := fun v => if ρ.IsGood v then a v else 0) ?_ ?_
  · have ho := hO.trans_isLittleO (k := fun x : ℝ => x) <|
      ((isBigO_refl (fun x : ℝ => x ^ (2⁻¹ : ℝ)) atTop).mul_isLittleO
        (isLittleO_log_rpow_rpow_atTop 2 (s := 2⁻¹) (by norm_num))).congr' (by simp) <| by
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [← Real.rpow_add hx]
      norm_num
    refine tendsto_sub_nhds_zero_iff.1 (ho.tendsto_div_nhds_zero.congr' ?_)
    filter_upwards [eventually_ne_atTop 0] with x hx
    rw [sub_div]
    congr 1
    · simp only [theta, ite_mul, zero_mul, ← Finset.sum_filter]
      rw [← finsum_mem_coe_finset]
      exact congrArg (· / x) (finsum_mem_congr (s := {v | _})
        (by ext; simp [mem_placesBelow, IntegralRep.norm, and_comm]) fun _ _ => rfl)
    · simp [hx]
  · filter_upwards [eventually_cofinite.2 (H.basics.good ρ)] with v hv
    have : a v = t (φ v) :=
      mod_cast (ha v _ hv (Chebotarev.isFrobenius_iff.2 (hφ v))).symm.trans (ht _)
    simp [hv, this]

variable (h : IntegralRep.Main) {G : Type} [Group G] [Fintype G] {p : GaloisGroup K →* G}
  (hp : Function.Surjective p) (hcont : IsLocallyConstant p)
  (hunr : ∀ᶠ v in cofinite, ∀ σ, IsInertia v σ → p σ = 1)
  {φ : Place K → GaloisGroup K} (hφ : ∀ v, IsFrobenius v (φ v))
include h hp hcont hunr hφ

theorem hasLogMean_fixedPoints (T : Type) [Fintype T] [DecidableEq T] [Nonempty T] [MulAction G T]
    [MulAction.IsPretransitive G T] :
    HasLogMean (fun v => ∑ x : T, if p (φ v) • x = x then 1 else 0) 1 := by
  let e := Fintype.equivFin T
  let t : G →* GL _ (PadicAlgCl 2) :=
    (permMatrixHom.comp (e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom G T))).toHomUnits
  obtain ⟨ρ, hρ⟩ : ∃ ρ : IntegralRep.Rep K 2 (Fintype.card T), ∀ σ, ρ.mat σ = t (p σ) :=
    ⟨⟨⟨t.comp p, (hcont.comp t).continuous⟩, hunr.mono fun v hv 𝔓 h𝔓 σ hσ =>
      (congrArg t (hv σ ⟨𝔓, h𝔓.1, h𝔓.2, hσ⟩)).trans t.map_one⟩, fun _ => rfl⟩
  have act (σ x) : ρ.mat σ *ᵥ x = fun i => x (e ((p σ)⁻¹ • e.symm i)) :=
    hρ σ ▸ permMatrix_mulVec _
  obtain ⟨c⟩ := (h K 2).basics.series ρ
  obtain ⟨y⟩ := id ‹Nonempty T›
  choose s hs using hp
  have one : c.count 0 = 1 := by
    refine count_eq_one c (w := 1) one_ne_zero (fun σ => act σ 1) (fun g => s g⁻¹)
      fun x => ⟨∑ g : G, x (e (g • y)), funext fun i => ?_⟩
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G y (e.symm i)
    simpa [act, hs, ← hg, mul_smul] using
      Equiv.sum_comp (.mulRight g) fun g : G => x (e (g • y))
  simpa [one] using hasLogMean_trace (h K 2) Fintype.card_pos c
    (t := fun σ => Finset.card {x : T | p σ • x = x}) (fun σ => by
      rw [trace, ← e.sum_comp, ← Finset.sum_boole]
      refine Finset.sum_congr rfl fun x _ => ?_
      have := congr($(act σ (Pi.single (e x) 1)) (e x))
      simpa [Pi.single_apply, inv_smul_eq_iff, eq_comm (a := x)] using this)
    (fun _ => Finset.card_le_univ _) hφ

theorem hasLogMean_indicator {C : Set G} (conj : ∀ g ∈ C, ∀ y, y * g * y⁻¹ ∈ C)
    (pow : ∀ g ∈ C, ∀ n ≠ 0, g ^ n ∈ C) :
    HasLogMean ({v | p (φ v) ∈ C}.indicator 1) (C.ncard / Fintype.card G) := by
  classical
  let M : Submonoid (G → ℝ) :=
    { carrier := Set.range fun H : Subgroup G => (H : Set G).indicator 1
      one_mem' := ⟨⊤, by simp⟩
      mul_mem' := by rintro _ _ ⟨H, rfl⟩ ⟨H', rfl⟩; exact ⟨H ⊓ H', Set.inter_indicator_one⟩ }
  have mean (f) (hf : f ∈ Submodule.span ℝ (M : Set (G → ℝ))) :
      HasLogMean (fun v => ∑ y, f (y⁻¹ * p (φ v) * y)) (∑ y, f y) := by
    induction hf using Submodule.span_induction with
    | zero => simpa using hasLogMean_zero
    | add _ _ _ _ h h' => simpa [Finset.sum_add_distrib] using h.add h'
    | smul c _ _ h => simpa [Finset.mul_sum] using h.const_mul c
    | mem f hf =>
      obtain ⟨H, rfl⟩ := hf
      convert (hasLogMean_fixedPoints h hp hcont hunr hφ (G ⧸ H)).const_mul (Nat.card H) with v
      · have := QuotientGroup.card_preimage_mk H {x | x = p (φ v) • x}
        simp only [Nat.card_eq_fintype_card, Fintype.card_subtype] at this ⊢
        simpa [Set.indicator_apply, QuotientGroup.eq, mul_assoc, eq_comm (a := p (φ v) • _)]
          using congrArg (Nat.cast (R := ℝ)) this
      · simp [Set.indicator_apply, Fintype.card_subtype]
  have union : C.indicator 1 =
      (1 - ∏ g ∈ C.toFinset, (1 - (Subgroup.zpowers g : Set G).indicator 1) : G → ℝ) := by
    ext x
    by_cases hx : x ∈ C <;> simp only [Pi.sub_apply, Finset.prod_apply]
    · rw [Finset.prod_eq_zero (Set.mem_toFinset.2 hx) (by simp)]
      simp [hx]
    · rw [Finset.prod_eq_one fun g hg => ?_]
      · simp [hx]
      rw [Set.indicator_of_notMem fun hxg => ?_, sub_zero, Pi.one_apply]
      obtain ⟨n, rfl⟩ := mem_powers_iff_mem_zpowers.2 hxg
      exact hx (by simpa [pow_add] using pow g (Set.mem_toFinset.1 hg) (n + Fintype.card G) (by simp))
  have mem : C.indicator 1 ∈ (Algebra.adjoin ℝ (M : Set (G → ℝ))).toSubmodule := union ▸
    Subalgebra.sub_mem _ (one_mem _)
      (prod_mem fun g _ => sub_mem (one_mem _) (Algebra.subset_adjoin ⟨_, rfl⟩))
  rw [Algebra.adjoin_eq_span, M.closure_eq] at mem
  have iff (g y : G) : y⁻¹ * g * y ∈ C ↔ g ∈ C :=
    ⟨fun h => by simpa [mul_assoc] using conj _ h y, fun h => by simpa using conj _ h y⁻¹⟩
  convert (mean _ mem).const_mul (Fintype.card G : ℝ)⁻¹ using 1
  · ext v
    simp [Set.indicator_apply, iff]
  · simp [Set.indicator_apply, div_eq_inv_mul, ← Set.ncard_coe_finset]

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.GoodPlaces
