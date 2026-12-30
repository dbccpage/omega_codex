import Gln.AnabelianGeometry.ReciprocityLaw.Jacobians.AffinePlaces

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Reduction.Kummer
open ProPGrothendieck.FW Jacobians.AffinePlaces Polynomial

variable {κ F Ω : Type} [Field κ] [Field F] [Algebra κ F] [Field Ω]

def HasDivisor (f : F) (D : Pl κ F →₀ ℤ) : Prop :=
  f ≠ 0 ∧ ∀ V t, Un V t → V.1.valuation f = V.1.valuation t ^ D V

namespace HasDivisor
variable {f g : F} {D E : Pl κ F →₀ ℤ}

theorem uniformizer_pos {V : Pl κ F} {t : F} (h : Un V t) : 0 < V.1.valuation t := by
  obtain ⟨y, hy⟩ : ∃ y, y ∉ V.1 := not_forall.mp fun h => V.2.2 (top_unique fun x _ => h x)
  rw [← V.1.valuation_le_one_iff, not_le] at hy
  refine lt_of_lt_of_le ?_ (h.2 y⁻¹ ?_) <;> rw [map_inv₀]
  exacts [inv_pos.2 (one_pos.trans hy), inv_lt_one_of_one_lt₀ hy]

theorem one : HasDivisor (1 : F) (0 : Pl κ F →₀ ℤ) := ⟨one_ne_zero, by simp⟩

theorem mul (hf : HasDivisor f D) (hg : HasDivisor g E) : HasDivisor (f * g) (D + E) :=
  ⟨mul_ne_zero hf.1 hg.1, fun V t h => by
    rw [map_mul, hf.2 V t h, hg.2 V t h, Finsupp.add_apply, zpow_add₀ (uniformizer_pos h).ne']⟩

theorem inv (hf : HasDivisor f D) : HasDivisor f⁻¹ (-D) :=
  ⟨inv_ne_zero hf.1, fun V t h => by rw [map_inv₀, hf.2 V t h, Finsupp.neg_apply, zpow_neg]⟩

theorem pow_iff {n : ℕ} (hn : n ≠ 0) : HasDivisor (f ^ n) (n • D) ↔ HasDivisor f D :=
  and_congr (pow_ne_zero_iff hn) <| forall₃_congr fun V t _ => by
    rw [map_pow, Finsupp.smul_apply, nsmul_eq_mul, zpow_mul', zpow_natCast,
      pow_left_inj₀ zero_le zero_le hn]

theorem class_eq_zero_iff : (D : Pic κ F) = 0 ↔ ∃ f, HasDivisor f D := by
  rw [QuotientAddGroup.eq_zero_iff]
  refine ⟨fun h => ?_, fun h => AddSubgroup.subset_closure h⟩
  induction h using AddSubgroup.closure_induction with
  | mem _ h => exact h
  | zero => exact ⟨1, one⟩
  | add _ _ _ _ h h' => exact ⟨_, h.choose_spec.mul h'.choose_spec⟩
  | neg _ _ h => exact ⟨_, h.choose_spec.inv⟩

theorem map (hf : HasDivisor f D) (t : RingAut F)
    (ht : ∀ c, t (algebraMap κ F c) ∈ Set.range (algebraMap κ F)) {r : Pl κ F → Pl κ F}
    (hr : ∀ W, (r W).1 = W.1.comap t.symm.toRingHom) : HasDivisor (t f) (D.mapDomain r) := by
  have hmem (W z) : t z ∈ (r W).1 ↔ z ∈ W.1 := by simp [hr]
  have hinj : r.Injective := fun W W' h => Subtype.ext <| SetLike.ext fun z => by
    rw [← hmem, h, hmem]
  refine ⟨(map_ne_zero t).2 hf.1, fun V u hu => ?_⟩
  obtain ⟨W, rfl⟩ : ∃ W, r W = V := by
    refine ⟨⟨V.1.comap t.toRingHom, fun c => ?_, fun h => V.2.2 (top_unique fun z _ => ?_)⟩,
      Subtype.ext ((hr _).trans (by ext; simp))⟩
    · obtain ⟨d, hd⟩ := ht c
      exact show t _ ∈ V.1 from hd ▸ V.2.1 d
    · simpa using h.ge (ValuationSubring.mem_top (t.symm z))
  obtain ⟨u, rfl⟩ := t.surjective u
  have e : W.1.valuation.IsEquiv ((r W).1.valuation.comap t.toRingHom) :=
    Valuation.isEquiv_of_val_le_one fun z => by
      simp [ValuationSubring.valuation_le_one_iff, hmem]
  have h := hf.2 W u ⟨e.lt_one_iff_lt_one.2 hu.1,
    fun a ha => e.le_iff_le.2 (hu.2 _ (e.lt_one_iff_lt_one.1 ha))⟩
  rw [← map_zpow₀, e.eq_iff, map_zpow₀] at h
  have hD := Finsupp.embDomain_apply_self ⟨r, hinj⟩ D W
  rw [Finsupp.embDomain_eq_mapDomain] at hD
  rw [← hD] at h
  exact h

variable [CharZero κ] (hF : Fn κ F)
include hF

theorem exists_uniformizer (V : Pl κ F) : ∃ t, Un V t := by
  obtain ⟨A, _, _, _, _, _, _, _, p, rfl⟩ := exists_affine hF V
  simpa only [uniformizer_place_iff_valuation_eq] using p.valuation_exists_uniformizer F

theorem exists_order (V : Pl κ F) (hf : f ≠ 0) :
    ∃ n : ℤ, ∀ t, Un V t → V.1.valuation f = V.1.valuation t ^ n := by
  obtain ⟨A, _, _, _, _, _, _, _, p, rfl⟩ := exists_affine hF V
  refine ⟨-(p.valuation F f).log, (order_place_iff p f _).2 ?_⟩
  rw [neg_neg, WithZero.exp_log ((p.valuation F).ne_zero_iff.2 hf)]

theorem finite_zeros (hf : f ≠ 0) : {V : Pl κ F | V.1.valuation f < 1}.Finite := by
  by_cases ht : IsAlgebraic κ f
  · exact Set.finite_empty.subset fun V hV =>
      (V.1.mem_nonunits_iff_or.1 hV).resolve_left hf (mem_of_isIntegral V.2.1 ht.inv.isIntegral)
  let : Algebra κ[X] F := (aeval f).toRingHom.toAlgebra
  have : IsScalarTower κ κ[X] F := .of_algHom (aeval f)
  have : FaithfulSMul κ[X] F :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (transcendental_iff_injective.mp ht)
  have : Algebra.IsAlgebraic κ[X] F := isAlgebraic_of_trdeg Polynomial.trdeg_of_isDomain hF
  let := FractionRing.liftAlgebra κ[X] F
  have : IsScalarTower κ (FractionRing κ[X]) F := .to₁₃₄ κ κ[X] _ _
  have : Algebra.IsAlgebraic (FractionRing κ[X]) F :=
    .extendScalars (IsFractionRing.injective κ[X] _)
  have := finite_of_isAlgebraic (FractionRing κ[X]) hF
  have := integralClosure.isDedekindDomain κ[X] (FractionRing κ[X]) F
  have := IsIntegralClosure.isFractionRing_of_finite_extension κ[X] (FractionRing κ[X]) F
    (integralClosure κ[X] F)
  obtain ⟨a, ha⟩ : ∃ a : integralClosure κ[X] F, algebraMap _ F a = f :=
    ⟨algebraMap κ[X] _ X, aeval_X f⟩
  have ha0 : a ≠ 0 := fun h => hf (by rw [← ha, h, map_zero])
  refine ((Ideal.finite_factors (I := .span {a}) (by simpa using ha0)).image (place κ F)).subset
    fun V hV => ?_
  have hP (P : κ[X]) : algebraMap κ[X] F P ∈ V.1 := by
    change aeval f P ∈ V.1
    rw [aeval_eq_sum_range]
    refine sum_mem fun j _ => ?_
    rw [Algebra.smul_def]
    exact mul_mem (V.2.1 _) (pow_mem (V.1.mem_of_valuation_le_one _ (le_of_lt hV)) _)
  obtain ⟨p, rfl⟩ := exists_place_eq (A := integralClosure κ[X] F) V fun a => mem_of_isIntegral hP a.2
  refine ⟨p, Ideal.dvd_span_singleton.2 ?_, rfl⟩
  rw [← mem_nonunits_place (k := κ) (F := F), ha]
  exact hV

theorem isIntegral (hf : HasDivisor f (0 : Pl κ F →₀ ℤ)) : IsIntegral κ f := by
  by_contra h
  obtain ⟨V, hV, hfV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
    (R := (integralClosure κ F).toSubring) h
  obtain ⟨t, ht⟩ := exists_uniformizer hF
    ⟨V, fun _ => hV isIntegral_algebraMap, fun h => hfV (h ▸ ValuationSubring.mem_top f)⟩
  exact hfV (V.mem_of_valuation_le_one _ ((hf.2 _ t ht).trans (zpow_zero _)).le)

end HasDivisor

def Represents (i : F →+* Ω) (y : Ω) (x : To κ F) : Prop :=
  ∃ (n : ℕ) (f : F) (D : Pl κ F →₀ ℤ), n ≠ 0 ∧ y ^ n = i f ∧ HasDivisor f (n • D) ∧ x.1 = D

variable {i : F →+* Ω} {y y' : Ω} {x x' : To κ F}

theorem Represents.ne_zero (h : Represents i y x) : y ≠ 0 := by
  obtain ⟨n, f, D, hn, hy, hf, -⟩ := h
  exact (pow_ne_zero_iff hn).1 (hy ▸ (map_ne_zero i).2 hf.1)

theorem Represents.mul (h : Represents i y x) (h' : Represents i y' x') :
    Represents i (y * y') (x + x') := by
  obtain ⟨n, f, D, hn, hy, hf, hx⟩ := h
  obtain ⟨m, g, E, hm, hy', hg, hx'⟩ := h'
  refine ⟨n * m, f ^ m * g ^ n, D + E, mul_ne_zero hn hm, ?_, ?_, by simp [hx, hx']⟩
  · rw [map_mul, map_pow, map_pow, ← hy, ← hy']
    ring
  · rw [smul_add, mul_nsmul D, mul_nsmul' E]
    exact ((HasDivisor.pow_iff hm).2 hf).mul ((HasDivisor.pow_iff hn).2 hg)

theorem Represents.inv (h : Represents i y x) : Represents i y⁻¹ (-x) := by
  obtain ⟨n, f, D, hn, hy, hf, hx⟩ := h
  exact ⟨n, f⁻¹, -D, hn, by simp [hy], by simpa using hf.inv, by simp [hx]⟩

theorem exists_represents [IsAlgClosed Ω] (i : F →+* Ω) (x : To κ F) : ∃ y, Represents i y x := by
  obtain ⟨n, hn, hx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 x.2
  obtain ⟨D, hD⟩ := QuotientAddGroup.mk_surjective x.1
  rw [← hD, ← QuotientAddGroup.mk_nsmul] at hx
  obtain ⟨f, hf⟩ := HasDivisor.class_eq_zero_iff.1 hx
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (i f) hn
  exact ⟨y, n, f, D, hn.ne', hy, hf, hD.symm⟩

theorem Represents.map (h : Represents i y x) (s : Ω →+* Ω) (t : RingAut F)
    (hs : ∀ z, i (t z) = s (i z)) (ht : ∀ c, t (algebraMap κ F c) ∈ Set.range (algebraMap κ F))
    (hx : Ph t.symm.toRingHom x x') : Represents i (s y) x' := by
  obtain ⟨n, f, D, hn, hy, hf, hD⟩ := h
  obtain ⟨E, r, hr, hE, hE'⟩ := hx
  obtain ⟨g, hg⟩ : ∃ g, HasDivisor g (E - D) :=
    HasDivisor.class_eq_zero_iff.1 (by rw [QuotientAddGroup.mk_sub, ← hD, ← hE, sub_self])
  refine ⟨n, t f, D.mapDomain r, hn, by rw [hs, ← hy, map_pow], ?_, ?_⟩
  · rw [← Finsupp.mapDomain_smul]
    exact hf.map t ht hr
  · rw [hE', ← sub_eq_zero, ← QuotientAddGroup.mk_sub, ← Finsupp.mapDomain_sub]
    exact HasDivisor.class_eq_zero_iff.2 ⟨_, hg.map t ht hr⟩

variable [CharZero κ]

theorem Represents.eq_zero_iff [IsAlgClosed κ] (hF : Fn κ F) (h : Represents i y x) :
    x = 0 ↔ ∃ f, i f = y := by
  obtain ⟨n, f, D, hn, hy, hf, hD⟩ := h
  rw [← ZeroMemClass.coe_eq_zero, hD, HasDivisor.class_eq_zero_iff]
  constructor
  · rintro ⟨g, hg⟩
    let : Algebra κ Ω := (i.comp (algebraMap κ F)).toAlgebra
    have h0 := hf.mul ((HasDivisor.pow_iff hn).2 hg).inv
    rw [add_neg_cancel] at h0
    have h1 : IsIntegral κ (i (f * (g ^ n)⁻¹)) := (h0.isIntegral hF).map_of_comp_eq (.id κ) i rfl
    rw [← div_eq_mul_inv, map_div₀, map_pow, ← hy, ← div_pow] at h1
    obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one κ _
      (IsAlgClosed.degree_eq_one_of_irreducible κ (minpoly.irreducible (h1.of_pow hn.bot_lt)))
    exact ⟨algebraMap κ F c * g, (map_mul ..).trans ((eq_div_iff ((map_ne_zero i).2 hg.1)).1 hc)⟩
  · rintro ⟨g, rfl⟩
    obtain rfl : g ^ n = f := i.injective (by rw [map_pow, hy])
    exact ⟨g, (HasDivisor.pow_iff hn).1 hf⟩

theorem exists_represents_iff (hF : Fn κ F) {n : ℕ} {f : F} (hn : n ≠ 0) (hf : f ≠ 0)
    (hy : y ^ n = i f) :
    (∃ x : To κ F, Represents i y x) ↔ ∀ V : Pl κ F, ∃ g, V.1.valuation f = V.1.valuation g ^ n := by
  constructor
  · rintro ⟨x, m, g, D, hm, hy', hg, -⟩ V
    have he : g ^ n = f ^ m := i.injective (by rw [map_pow, map_pow, ← hy, ← hy', pow_right_comm])
    rw [← HasDivisor.pow_iff hn, he, smul_comm, HasDivisor.pow_iff hm] at hg
    obtain ⟨t, ht⟩ := HasDivisor.exists_uniformizer hF V
    refine ⟨t ^ D V, ?_⟩
    rw [hg.2 V t ht, map_zpow₀, Finsupp.smul_apply, nsmul_eq_mul, zpow_mul', zpow_natCast]
  · intro h
    have hd (V : Pl κ F) : ∃ d : ℤ, ∀ t, Un V t → V.1.valuation f = V.1.valuation t ^ (n • d) := by
      obtain ⟨g, hg⟩ := h V
      obtain ⟨d, hd⟩ := HasDivisor.exists_order (f := g) hF V (by rintro rfl; simp [hn, hf] at hg)
      exact ⟨d, fun t ht => by rw [hg, hd t ht, nsmul_eq_mul, zpow_mul', zpow_natCast]⟩
    choose d hd using hd
    have hfin : (Function.support d).Finite := by
      refine ((HasDivisor.finite_zeros hF hf).union
        (HasDivisor.finite_zeros hF (inv_ne_zero hf))).subset fun V hV => ?_
      obtain ⟨t, ht⟩ := HasDivisor.exists_uniformizer hF V
      have : V.1.valuation f ≠ 1 := by
        rw [hd V t ht, Ne, zpow_eq_one_iff_right₀ zero_le ht.1.ne]
        exact smul_ne_zero hn hV
      exact this.lt_or_gt.imp_right fun h => (map_inv₀ _ f).trans_lt (inv_lt_one_of_one_lt₀ h)
    have hD : HasDivisor f (n • Finsupp.ofSupportFinite d hfin) := ⟨hf, hd⟩
    exact ⟨⟨(Finsupp.ofSupportFinite d hfin : Pic κ F), isOfFinAddOrder_iff_nsmul_eq_zero.2
      ⟨n, hn.bot_lt, HasDivisor.class_eq_zero_iff.2 ⟨f, hD⟩⟩⟩, n, f, _, hn, hy, hD, rfl⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Reduction.Kummer
