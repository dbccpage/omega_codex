import Gln.AnabelianGeometry.PadicSection.Excision.Berkovich

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Excision
open SectionsAndComplements.FunctionField₂ Curve Filter Topology
open scoped Pointwise IntermediateField ENNReal NNReal
open Polynomial (aeval)

variable {p : ℕ} [Fact p.Prime] {X : Curve p} {t : X.Ω} {w : ValuationSubring X.Ω}

namespace Connected

theorem valuation_aeval (hw : IsPlace X.k w) (ht : t ∉ w) {P : Polynomial X.k} (hP : P ≠ 0) :
    w.valuation (aeval t P) = w.valuation t ^ P.natDegree :=
  have := Valuation.IsTrivialOn.of_le_one w.valuation fun a =>
    (w.valuation_le_one_iff _).2 (hw.mem a)
  Polynomial.valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X t
    (not_le.1 (mt (w.valuation_le_one_iff t).1 ht)) hP

theorem div_mem_of_degree_lt (hw : IsPlace X.k w) (ht : t ∉ w) {P Q : Polynomial X.k}
    (h : P.degree < Q.degree) : aeval t P / aeval t Q ∈ w := by
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  rw [← w.valuation_le_one_iff, map_div₀, valuation_aeval hw ht hP,
    valuation_aeval hw ht (Polynomial.ne_zero_of_degree_gt h)]
  exact div_le_one_of_le₀ (pow_le_pow_right₀ (not_le.1 (mt (w.valuation_le_one_iff t).1 ht)).le
    (Polynomial.natDegree_le_natDegree h.le)) zero_le

theorem exists_denominator (ht : Transcendental X.k t) (b : X.Ω) :
    ∃ Q : Polynomial X.k, aeval t Q ≠ 0 ∧ ∀ w, IsPlace X.k w → t ∈ w → aeval t Q * b ∈ w := by
  obtain ⟨q, h0, hq⟩ := (IntermediateField.isAlgebraic_adjoin_iff.1
    ((X.isCurve.isAlgebraic_adjoin ht).isAlgebraic b)).exists_integral_multiple
  obtain ⟨Q, hQ⟩ := Algebra.adjoin_mem_exists_aeval X.k t q.2
  refine ⟨Q, by simpa [hQ] using h0, fun w hw htw => ?_⟩
  have hle (a : Algebra.adjoin X.k {t}) : (a : X.Ω) ∈ w.valuation.integer := by
    obtain ⟨P, hP⟩ := Algebra.adjoin_mem_exists_aeval X.k t a.2
    exact (w.valuation_le_one_iff _).2 (hP ▸ hw.aeval_mem htw P)
  rw [hQ, ← w.valuation_le_one_iff]
  exact (Valuation.integer.integers w.valuation).mem_of_integral
    (hq.map_of_comp_eq ((algebraMap (Algebra.adjoin X.k {t}) X.Ω).codRestrict _ hle) (.id _) rfl)

variable (X) in
def regularOn (S : Set (ValuationSubring X.Ω)) : Submodule X.k X.Ω where
  carrier := {f | ∀ w ∈ S, IsPlace X.k w → f ∈ w}
  zero_mem' w _ _ := zero_mem w
  add_mem' hf hg w hS hw := add_mem (hf w hS hw) (hg w hS hw)
  smul_mem' a f hf w hS hw := Algebra.smul_def a f ▸ mul_mem (hw.mem a) (hf w hS hw)

def coboundaries (t : X.Ω) : Submodule X.k X.Ω := regularOn X {w | t ∈ w} ⊔ regularOn X {w | t ∉ w}

theorem exists_fg_line (ht : Transcendental X.k t) (b : X.Ω) :
    ∃ E : Submodule X.k X.Ω, E.FG ∧ ∀ r ∈ X.k⟮t⟯, r * b ∈ coboundaries t ⊔ E := by
  obtain ⟨S, hS0, hS⟩ := exists_denominator (t := t⁻¹) (mt IsAlgebraic.inv_iff.1 ht) b
  have hs : aeval t⁻¹ S ∈ X.k⟮t⟯ :=
    Algebra.adjoin_singleton_le (S := X.k⟮t⟯.toSubalgebra)
      (X.k⟮t⟯.inv_mem (IntermediateField.mem_adjoin_simple_self _ t))
      (Polynomial.aeval_mem_adjoin_singleton _ _)
  generalize aeval t⁻¹ S = s at hS0 hS hs
  obtain ⟨Q, hQ0, hQ⟩ := exists_denominator ht (s * b)
  have hQ' : Q ≠ 0 := fun h => hQ0 (by simp [h])
  refine ⟨(Polynomial.degreeLT X.k Q.natDegree).map
    (LinearMap.mulRight X.k (s * b) ∘ₗ (aeval t).toLinearMap),
    .map _ (Module.Finite.iff_fg.1 inferInstance), fun r hr => ?_⟩
  obtain ⟨N, D, h⟩ := (IntermediateField.mem_adjoin_simple_iff _ _).1 (div_mem hr hs)
  rw [div_eq_iff hS0] at h
  by_cases hD : aeval t D = 0
  · simp [h, hD]
  have e : r * b = aeval t (N / D / Q) * (aeval t Q * (s * b)) +
      aeval t (N % D) / aeval t D * (s * b) + aeval t (N / D % Q) * (s * b) := by
    simp only [h, EuclideanDomain.mod_eq_sub_mul_div, map_sub, map_mul]
    field_simp
    ring
  rw [e]
  refine Submodule.add_mem_sup (Submodule.add_mem_sup (fun w h hw => ?_) fun w h hw => ?_)
    ⟨N / D % Q, Polynomial.mem_degreeLT.2 ?_, rfl⟩
  · exact mul_mem (hw.aeval_mem h _) (hQ w hw h)
  · exact mul_mem (div_mem_of_degree_lt hw h (EuclideanDomain.mod_lt N fun h => hD (by simp [h])))
      (hS w hw ((w.mem_or_inv_mem t).resolve_left h))
  · exact lt_of_lt_of_le (EuclideanDomain.mod_lt (N / D) hQ') Polynomial.degree_le_natDegree

theorem exists_aeval_mem {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra K L]
    [Algebra k L] [IsScalarTower k K L] {N : Submodule k L} {g : L} (hg : IsAlgebraic K g)
    (h : ∀ b : L, ∃ E : Submodule k L, E.FG ∧ ∀ r : K, r • b ∈ N ⊔ E) :
    ∃ P : Polynomial k, P.natDegree ≠ 0 ∧ aeval g P ∈ N := by
  choose E hE hmem using h
  obtain ⟨B, hB⟩ := hg.isIntegral.fg_adjoin_singleton
  have hφ (P : Polynomial k) : aeval g P ∈ ((B.sup E).map N.mkQ).comap N.mkQ := by
    have : aeval g P ∈ Submodule.span K (B : Set L) := by
      rw [hB, ← Polynomial.aeval_map_algebraMap K, Subalgebra.mem_toSubmodule]
      exact Polynomial.aeval_mem_adjoin_singleton K g
    obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.1 this
    rw [Submodule.comap_map_mkQ, ← hc]
    exact Submodule.sum_mem _ fun b hb => sup_le_sup_left (Finset.le_sup (f := E) hb) N (hmem b _)
  have := Module.Finite.iff_fg.2 ((Submodule.fg_finset_sup B E fun b _ => hE b).map N.mkQ)
  obtain ⟨φ, hker⟩ : ∃ φ : Polynomial k →ₗ[k] (B.sup E).map N.mkQ, ∀ P, φ P = 0 → aeval g P ∈ N :=
    ⟨(N.mkQ ∘ₗ (aeval g).toLinearMap).codRestrict _ fun P => by
      simpa only [Submodule.mem_comap, LinearMap.comp_apply, AlgHom.toLinearMap_apply] using hφ P,
      by simp [Subtype.ext_iff]⟩
  by_contra! h
  refine Polynomial.not_finite (.of_injective (φ ∘ₗ LinearMap.mulLeft k (.X : Polynomial k)) ?_)
  refine (injective_iff_map_eq_zero _).2 fun P hP => by_contra fun h0 => ?_
  rw [LinearMap.comp_apply, LinearMap.mulLeft_apply] at hP
  exact h _ ((Polynomial.natDegree_X_mul h0).trans_ne (Nat.succ_ne_zero _)) (hker _ hP)

theorem exists_common_poles (ht : Transcendental X.k t) (g : X.Ω) :
    ∃ h : X.Ω, ∀ w, IsPlace X.k w → (h ∈ w ↔ t ∈ w ∨ g ∈ w) := by
  obtain ⟨P, hP, hmem⟩ := exists_aeval_mem (N := coboundaries t)
    ((X.isCurve.isAlgebraic_adjoin ht).isAlgebraic g) fun b =>
      (exists_fg_line ht b).imp fun _ h => ⟨h.1, fun r => h.2 r r.2⟩
  obtain ⟨h, hh, h', hh', e⟩ := Submodule.mem_sup.1 hmem
  refine ⟨h, fun w hw => ?_⟩
  by_cases htw : t ∈ w
  · simpa [htw] using hh w htw hw
  rw [or_iff_right htw, ← add_mem_cancel_right (hh' w htw hw), e]
  refine ⟨fun hg => by_contra fun hg' => hg' ?_, fun hg => hw.aeval_mem hg P⟩
  rwa [← w.valuation_le_one_iff, valuation_aeval hw hg' fun h => hP (by simp [h]),
    pow_le_one_iff hP, w.valuation_le_one_iff] at hg

theorem apply_eq_of_sub_eq_zero {x : BerkovichPoint X} {f g : X.Ω} (h : x (f - g) = 0) : x f = x g :=
  le_antisymm (by simpa [h] using x.map_add_le (f - g) g) (by simpa [h] using x.map_sub_le f (f - g))

theorem exists_isPlace_of_pole {x : BerkovichPoint X} (ht : x t = ∞) :
    ∃ w, IsPlace X.k w ∧ ∀ f, f ∈ w ↔ x f ≠ ∞ := by
  let w : ValuationSubring X.Ω := x.ring.ofLE
    { carrier := {f | x f ≠ ∞}
      zero_mem' := by simp
      one_mem' := by simp
      neg_mem' := by simp
      add_mem' hf hg := ne_top_of_le_ne_top (max_ne_top hf hg) (x.map_add_le _ _)
      mul_mem' hf hg := (x.map_mul hf hg).trans_ne (ENNReal.mul_ne_top hf hg) }
    fun _ hf => ne_top_of_le_ne_top ENNReal.one_ne_top hf
  exact ⟨w, ⟨fun h => (h ▸ ValuationSubring.mem_top t : t ∈ w) ht,
    fun a => x.ne_top_of_isAlgebraic (isAlgebraic_algebraMap a)⟩, fun _ => .rfl⟩

theorem eq_of_poles (hw : IsPlace X.k w) {x y : BerkovichPoint X} (hx : ∀ f ∉ w, x f = ∞)
    (hy : ∀ f ∉ w, y f = ∞) : x = y := by
  ext f
  by_cases hf : f ∈ w
  · obtain ⟨a, ha, h⟩ := exists_value hw hf
    have key (z : BerkovichPoint X) (hz : ∀ f ∉ w, z f = ∞) : z f = z a := by
      refine apply_eq_of_sub_eq_zero ?_
      by_cases h0 : f - a = 0
      · simp [h0]
      · simpa [z.map_inv h0] using hz _ ((w.mem_nonunits_iff_or.1 h).resolve_left h0)
    rw [key x hx, key y hy, x.apply_eq_of_isAlgebraic y ha]
  · rw [hx f hf, hy f hf]

theorem exists_poles_subset (hw : IsPlace X.k w) {x : BerkovichPoint X} (hx : ∀ f ∉ w, x f = ∞)
    {U : Set (BerkovichPoint X)} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ t, Transcendental X.k t ∧ {y : BerkovichPoint X | y t = ∞} ⊆ U := by
  have : Nonempty {f // f ∉ w} :=
    nonempty_subtype.2 (not_forall.1 fun h => hw.ne (eq_top_iff.2 fun f _ => h f))
  have hd : Directed (· ⊇ ·) fun f : {f // f ∉ w} => {y : BerkovichPoint X | y f = ∞} := by
    intro f g
    obtain ⟨h, hh⟩ := exists_common_poles (mt hw.mem_of_isAlgebraic f.2) g
    refine ⟨⟨h, by simp [hh w hw, f.2, g.2]⟩, Set.subset_inter_iff.1 fun y hy => ?_⟩
    obtain ⟨z, hz, hyz⟩ := exists_isPlace_of_pole hy
    simpa [hyz, show y h = ∞ from hy] using hh z hz
  by_contra! h
  have hc (f : {f // f ∉ w}) : IsClosed ({y : BerkovichPoint X | y f = ∞} \ U) :=
    (isClosed_eq (BerkovichPoint.continuous_apply _) continuous_const).sdiff hU
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _
    (hd.mono_comp (g := (· \ U)) _ fun _ _ h => sdiff_le_sdiff_right h)
    (fun f => Set.not_subset.1 (h f (mt hw.mem_of_isAlgebraic f.2))) (fun f => (hc f).isCompact) hc
  rw [Set.mem_iInter] at hy
  obtain rfl : x = y := eq_of_poles hw hx fun f hf => (hy ⟨f, hf⟩).1
  exact (hy this.some).2 hxU

def distances (t : X.Ω) (x : BerkovichPoint X) (a : {a : X.Ω // IsAlgebraic X.k a}) : ℝ≥0∞ := x (t - a)

theorem isClosed_image_distances (t : X.Ω) {S : Set (BerkovichPoint X)} (hS : IsClosed S) :
    IsClosed (distances t '' S) :=
  (hS.isCompact.image (continuous_pi fun _ => BerkovichPoint.continuous_apply _)).isClosed

theorem exists_constant_between (x : BerkovichPoint X) {r s : ℝ≥0∞} (h : r < s) :
    ∃ c, IsAlgebraic X.k c ∧ r < x c ∧ x c < s := by
  obtain ⟨a, hra, has⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h
  obtain ⟨b, hab, hbs⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 has
  rw [ENNReal.coe_lt_coe] at hab
  have hb := hab.pos
  obtain ⟨π, h0, h1⟩ := NormedField.exists_nnnorm_lt_one ℚ_[p]
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one h0 ((div_lt_one hb).2 hab)
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h => h1.not_gt (by simpa [h] using hn)
  rw [div_pow, div_lt_iff₀' (pow_pos hb n)] at hn
  obtain ⟨m, ham, hmb⟩ := exists_zpow_btwn_of_lt_mul hn (pow_pos hb n) h0 h1
  obtain ⟨c, hc⟩ :=
    IsAlgClosed.exists_pow_nat_eq (algebraMap X.k X.Ω (algebraMap ℚ_[p] X.k (π ^ m))) hn0
  have e : x c ^ n = (‖π‖₊ ^ m : ℝ≥0) := by rw [← x.map_pow, hc, x.map_padic, ← nnnorm_zpow]; rfl
  refine ⟨c, .of_pow hn0 (hc ▸ isAlgebraic_algebraMap _), hra.trans (lt_of_pow_lt_pow_left' n ?_),
    lt_trans (lt_of_pow_lt_pow_left' n ?_) hbs⟩ <;>
  rwa [e, ← ENNReal.coe_pow, ENNReal.coe_lt_coe]

theorem exists_zero (ht : Transcendental X.k t) : ∃ x : BerkovichPoint X, x t = 0 := by
  by_contra! h
  refine ht (IsAlgebraic.inv_iff.1 (isAlgebraic_of_forall_mem fun w hw => ?_))
  obtain ⟨x, hx, -⟩ := BerkovichPoint.exists_of_isPlace hw
  simpa [hx, x.map_inv fun h0 : t = 0 => ht (h0 ▸ isAlgebraic_zero)] using h x

theorem max_mem_range_distances (ht : Transcendental X.k t) (x : BerkovichPoint X) (s : ℝ≥0∞) :
    (fun a => max (distances t x a) s) ∈ Set.range (distances t) := by
  by_cases! h : ∀ a, s ≤ distances t x a
  · exact ⟨x, funext fun a => (max_eq_left (h a)).symm⟩
  obtain ⟨b, hb⟩ := h
  have hy (c : {c : X.Ω // IsAlgebraic X.k c}) : ∃ y, ∀ a, distances t y a = x (b - a + c) := by
    obtain ⟨y, hy⟩ :=
      exists_zero (t := t - (b.1 + c.1)) fun h => ht (by simpa using h.add (b.2.add c.2))
    refine ⟨y, fun a => (apply_eq_of_sub_eq_zero ?_).trans
      (y.apply_eq_of_isAlgebraic x ((b.2.sub a.2).add c.2))⟩
    rw [← hy]
    congr 1
    ring
  choose y hy using hy
  let L := (𝓝[<] s).comap fun c : {c : X.Ω // IsAlgebraic X.k c} => x c
  have : L.NeBot := ((nhdsLT_basis_of_exists_lt ⟨_, hb⟩).comap _).neBot_iff.2 fun hr =>
    let ⟨c, hc, h⟩ := exists_constant_between x hr
    ⟨⟨c, hc⟩, h⟩
  obtain ⟨hlim, hlt⟩ := tendsto_nhdsWithin_iff.1 (tendsto_comap : Tendsto _ L _)
  rw [← Set.image_univ]
  refine (isClosed_image_distances t isClosed_univ).mem_of_tendsto (b := L)
    (f := fun c => distances t (y c)) (tendsto_pi_nhds.2 fun a => ?_) (by simp)
  have e : distances t x a = x (b - a + (t - b)) := by simp [distances]
  simp only [hy, e]
  rcases le_or_gt s (x (b - a)) with ha | ha
  · rw [x.map_add_eq_of_lt (hb.trans_le ha), max_eq_left ha]
    exact tendsto_nhds_of_eventually_eq (hlt.mono fun c hc => x.map_add_eq_of_lt (ha.trans_lt' hc))
  · rw [max_eq_right ((x.map_add_le _ _).trans (max_le ha.le hb.le))]
    refine hlim.congr' ((hlim.eventually_const_lt ha).mono fun c hc => ?_)
    exact (x.map_add_eq_of_lt hc).symm.trans (congrArg _ (add_comm _ _))

theorem apply_aeval_eq {x y : BerkovichPoint X} (hx : x t ≠ ∞) (h : distances t y = distances t x)
    (P : Polynomial X.k) : x (aeval t P) ≠ ∞ ∧ y (aeval t P) = x (aeval t P) := by
  have mul (f g : X.Ω) (hf : x f ≠ ∞ ∧ y f = x f) (hg : x g ≠ ∞ ∧ y g = x g) :
      x (f * g) ≠ ∞ ∧ y (f * g) = x (f * g) := by
    rw [x.map_mul hf.1 hg.1, y.map_mul (hf.2 ▸ hf.1) (hg.2 ▸ hg.1), hf.2, hg.2]
    exact ⟨ENNReal.mul_ne_top hf.1 hg.1, rfl⟩
  rw [(IsAlgClosed.splits _).aeval_eq_prod_aroots]
  refine mul _ _ ⟨x.ne_top_of_isAlgebraic (isAlgebraic_algebraMap _),
    y.apply_eq_of_isAlgebraic x (isAlgebraic_algebraMap _)⟩ (Multiset.prod_induction _ _ mul (by simp)
      (Multiset.forall_mem_map_iff.2 fun a ha => ?_))
  have ha : IsAlgebraic X.k a := ⟨P, Polynomial.mem_aroots.1 ha⟩
  exact ⟨ne_top_of_le_ne_top (max_ne_top hx (x.ne_top_of_isAlgebraic ha)) (x.map_sub_le _ _),
    congrFun h ⟨a, ha⟩⟩

theorem apply_eq_of_distances (ht : Transcendental X.k t) {x y : BerkovichPoint X} (hx : x t ≠ ∞)
    (h : distances t y = distances t x) {f : X.Ω} (hf : f ∈ X.k⟮t⟯) : y f = x f := by
  have hP := apply_aeval_eq hx h
  have div (P Q : Polynomial X.k) (hQ : x (aeval t Q) ≠ 0) :
      y (aeval t P / aeval t Q) = x (aeval t P / aeval t Q) := by
    have h0 : aeval t Q ≠ 0 := fun h => hQ (by simp [h])
    rw [div_eq_mul_inv, x.map_mul, y.map_mul] <;> simp [BerkovichPoint.map_inv _ h0, hP, hQ]
  obtain ⟨P, Q, ⟨A, B, hAB⟩, rfl⟩ : ∃ P Q : Polynomial X.k, IsCoprime P Q ∧
      aeval t P / aeval t Q = f := by
    obtain ⟨r, hr⟩ := (RatFunc.algEquivOfTranscendental t ht).surjective ⟨f, hf⟩
    exact ⟨_, _, r.isCoprime_num_denom, by rw [← RatFunc.algEquivOfTranscendental_apply t ht, hr]⟩
  by_cases! hQ : x (aeval t Q) ≠ 0
  · exact div P Q hQ
  by_cases h0 : aeval t P / aeval t Q = 0
  · simp [h0]
  rw [← inv_inj, ← x.map_inv h0, ← y.map_inv h0, inv_div]
  refine div Q P fun hP0 => ?_
  have := x.map_add_le (aeval t (A * P)) (aeval t (B * Q))
  rw [← map_add, hAB] at this
  simp [x.map_mul (hP _).1 (hP _).1, hQ, hP0] at this

def pullback (σ : X.Ω ≃ₐ[X.k⟮t⟯] X.Ω) (x : BerkovichPoint X) : BerkovichPoint X where
  toFun f := x (σ f)
  map_padic a := (congrArg _ ((σ.restrictScalars X.k).commutes _)).trans (x.map_padic a)
  map_inv h := by rw [map_inv₀, x.map_inv (by simpa using h)]
  map_add_le f g := by rw [map_add]; exact x.map_add_le _ _
  map_mul hf hg := by rw [map_mul, x.map_mul hf hg]

theorem exists_pole (ht : Transcendental X.k t) {U : Set (BerkovichPoint X)} (hU : IsClopen U)
    {x : BerkovichPoint X} (hx : x ∈ U) : ∃ y ∈ U, y t = ∞ := by
  by_contra! h
  have : Normal X.k⟮t⟯ X.Ω := normal_iff.2 fun f =>
    ⟨((X.isCurve.isAlgebraic_adjoin ht).isAlgebraic f).isIntegral, IsAlgClosed.splits _⟩
  let S := ⋃ σ : X.Ω ≃ₐ[X.k⟮t⟯] X.Ω, pullback σ ⁻¹' U
  let res (y : BerkovichPoint X) (f : X.k⟮t⟯) := y f
  have hres : Continuous res := continuous_pi fun _ => BerkovichPoint.continuous_apply _
  have hS : S = res ⁻¹' (res '' U) := by
    refine Set.ext fun y => Set.mem_iUnion.trans ⟨fun ⟨σ, hσ⟩ => ?_, fun ⟨z, hz, e⟩ => ?_⟩
    · exact ⟨_, hσ, funext fun f => congrArg y (σ.commutes f)⟩
    · obtain ⟨σ, hσ⟩ := exists_conj (F := X.k⟮t⟯) (w := z.ring) (w' := y.ring) fun f =>
        Iff.of_eq (congrArg (· ≤ 1) (congrFun e f))
      have : pullback σ y = z := BerkovichPoint.ring_injective (SetLike.ext hσ)
      exact ⟨σ, by rwa [Set.mem_preimage, this]⟩
  have hopen : IsOpen S := isOpen_iUnion fun σ => hU.2.preimage
    (continuous_induced_rng.2 (continuous_pi fun f => BerkovichPoint.continuous_apply (σ f)))
  have hclosed : IsClosed S := hS ▸ (hU.1.isCompact.image hres).isClosed.preimage hres
  have hfin (y) (hy : y ∈ S) : y t ≠ ∞ := by
    obtain ⟨z, hz, e⟩ := hS ▸ hy
    exact (congrFun e (IntermediateField.AdjoinSimple.gen X.k t)).symm.trans_ne (h z hz)
  have hsat (y) : distances t y ∈ distances t '' S ↔ y ∈ S := by
    refine ⟨fun ⟨z, hz, e⟩ => ?_, Set.mem_image_of_mem _⟩
    have : res y = res z := funext fun f => apply_eq_of_distances ht (hfin z hz) e.symm f.2
    rwa [hS, Set.mem_preimage, this, ← Set.mem_preimage, ← hS]
  let path (s : ℝ≥0∞) (a) := max (distances t x a) s
  have hpath : Continuous path := continuous_pi fun _ => continuous_const.max continuous_id
  have hcompl : (path ⁻¹' (distances t '' S))ᶜ = path ⁻¹' (distances t '' Sᶜ) := by
    refine Set.ext fun s => ⟨fun hs => ?_, fun ⟨y, hy, e⟩ hs => hy ((hsat y).1 (e ▸ hs))⟩
    obtain ⟨y, e⟩ := max_mem_range_distances ht x s
    exact ⟨y, fun hy => hs ⟨y, hy, e⟩, e⟩
  have hJ : IsClopen (path ⁻¹' (distances t '' S)) :=
    ⟨(isClosed_image_distances t hclosed).preimage hpath, isClosed_compl_iff.1
      (hcompl ▸ (isClosed_image_distances t hopen.isClosed_compl).preimage hpath)⟩
  obtain ⟨y, hy, e⟩ := Set.eq_univ_iff_forall.1
    (hJ.eq_univ ⟨0, x, Set.mem_iUnion.2 ⟨1, hx⟩, by simp [path]⟩) ∞
  exact hfin y hy (by simpa [distances, path] using congrFun e ⟨0, isAlgebraic_zero⟩)

end Connected

instance BerkovichPoint.connectedSpace : ConnectedSpace (BerkovichPoint X) := by
  obtain ⟨w, hw⟩ := X.exists_isPlace
  obtain ⟨x, hx, -⟩ := BerkovichPoint.exists_of_isPlace hw
  have key {U : Set (BerkovichPoint X)} (hU : IsClopen U) (h : x ∈ U) : U = .univ := by
    obtain ⟨t, ht, hsub⟩ := Connected.exists_poles_subset hw (by simp [hx]) hU.2 h
    refine Set.eq_univ_of_forall fun y => by_contra fun hy => ?_
    obtain ⟨z, hz, hpole⟩ := Connected.exists_pole ht hU.compl hy
    exact hz (hsub hpole)
  refine connectedSpace_iff_clopen.2 ⟨⟨x⟩, fun U hU => ?_⟩
  by_cases h : x ∈ U
  · exact .inr (key hU h)
  · exact .inl (Set.compl_univ_iff.1 (key hU.compl h))

end MainClauses.AnabelianReciprocity.PadicSection.Excision
