import Gln.AnabelianGeometry.SectionConjecture.OpenCurves.FunctionFieldDefs
import Gln.AnabelianGeometry.SectionConjecture.UnramifiedOutsideS.Places
import Gln.AnabelianGeometry.SectionConjecture.FundamentalGroups.SurfaceGroups
import Gln.AnabelianGeometry.SectionConjecture.UnramifiedOutsideS.MaximalUnramified

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂
namespace DecompositionSplitting
open scoped IntermediateField Topology
open Polynomial

section valuation
variable {T E : Type} [Field T] [Field E] [Algebra T E] (w : ValuationSubring E)

theorem term_le {y : E} {n : ℕ} (h : ∀ i, 0 < i → i < n → ∀ t : T, w.valuation (y ^ i) ≠ w.valuation (algebraMap T E t))
    (c : ℕ → T) {i : ℕ} (hi : i < n) :
    w.valuation (algebraMap T E (c i) * y ^ i) ≤ w.valuation (∑ i ∈ Finset.range n, algebraMap T E (c i) * y ^ i) := by
  classical
  have key (i j : ℕ) (hij : i < j) (hj : j < n) (h0 : w.valuation (algebraMap T E (c j) * y ^ j) ≠ 0) :
      w.valuation (algebraMap T E (c i) * y ^ i) ≠ w.valuation (algebraMap T E (c j) * y ^ j) := fun e => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij.le
    refine h d (by omega) (by omega) (c i / c (i + d)) ?_
    simp only [pow_add, map_mul, ne_eq, mul_eq_zero, not_or] at h0 e
    rw [map_div₀, map_div₀, eq_div_iff h0.1]
    exact mul_right_cancel₀ h0.2.1 (by rw [e]; ac_rfl)
  obtain ⟨j, hj, hmax⟩ := (Finset.range n).exists_max_image (fun i => w.valuation (algebraMap T E (c i) * y ^ i))
    ⟨i, Finset.mem_range.2 hi⟩
  refine (hmax i (Finset.mem_range.2 hi)).trans ?_
  by_cases h0 : w.valuation (algebraMap T E (c j) * y ^ j) = 0
  · rw [h0]; exact zero_le
  refine (w.valuation.map_sum_eq_of_lt hj fun l hl => ?_).ge
  obtain ⟨hl, hlj⟩ := Finset.mem_sdiff.1 hl
  refine (hmax l hl).lt_of_ne fun e => ?_
  rcases lt_or_gt_of_ne (Finset.notMem_singleton.1 hlj) with h1 | h1
  · exact key l j h1 (Finset.mem_range.1 hj) h0 e
  · exact key j l h1 (Finset.mem_range.1 hl) (e ▸ h0) e.symm

theorem aeval_eq_sum (y : E) {p : T[X]} {n : ℕ} (h : p.natDegree < n) :
    aeval y p = ∑ i ∈ Finset.range n, algebraMap T E (p.coeff i) * y ^ i := by
  simp only [aeval_eq_sum_range' h, Algebra.smul_def]

theorem exists_pow {x : E} (hx : IsIntegral T x) : ∃ n, 0 < n ∧ ∃ t : T, w.valuation (x ^ n) = w.valuation (algebraMap T E t) := by
  by_contra! h
  have := term_le w (n := (minpoly T x).natDegree + 1) (fun i hi _ => h i hi) (minpoly T x).coeff (Nat.lt_succ_self _)
  rw [← aeval_eq_sum x (Nat.lt_succ_self _), minpoly.aeval, (minpoly.monic hx).coeff_natDegree, map_one, one_mul, map_zero] at this
  exact h _ (minpoly.natDegree_pos hx) 0 (by rw [map_zero, map_zero]; exact le_zero_iff.1 this)

theorem exists_root [IsAlgClosed E] {x : E} (hx : IsIntegral T x) : ∃ y : E, w.valuation x = w.valuation y ∧
    ∀ z ∈ T⟮y⟯, z ∈ w → ∃ t : T, algebraMap T E t ∈ w ∧ z - algebraMap T E t ∈ w.nonunits := by
  classical
  have H := exists_pow w hx
  obtain ⟨hn, t, ht⟩ := Nat.find_spec H
  set n := Nat.find H
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap T E t) hn
  have hxy : w.valuation x = w.valuation y := by
    rw [← hy, map_pow, map_pow] at ht
    exact (pow_left_inj₀ zero_le zero_le hn.ne').1 ht
  have h (i) (h0 : 0 < i) (hi : i < n) (t : T) : w.valuation (y ^ i) ≠ w.valuation (algebraMap T E t) := fun e =>
    Nat.find_min H hi ⟨h0, t, by rw [← e, map_pow, map_pow, hxy]⟩
  refine ⟨y, hxy, fun z hz hw => ?_⟩
  have hm : (X ^ n - C t).Monic := monic_X_pow_sub_C t hn.ne'
  have hr : aeval y (X ^ n - C t) = 0 := by simp [hy]
  have hi : IsIntegral T y := ⟨_, hm, hr⟩
  replace hz : z ∈ T⟮y⟯.toSubalgebra := hz
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hi.isAlgebraic, Algebra.adjoin_singleton_eq_range_aeval] at hz
  obtain ⟨p, rfl⟩ := hz
  have hd : (p %ₘ (X ^ n - C t)).natDegree < n := by
    have := natDegree_modByMonic_lt p hm (fun e => by
      have := congrArg natDegree e
      rw [natDegree_X_pow_sub_C, natDegree_one] at this
      omega)
    rwa [natDegree_X_pow_sub_C] at this
  change aeval y p ∈ w at hw
  change ∃ t : T, _ ∧ aeval y p - _ ∈ _
  rw [← aeval_modByMonic_eq_self_of_root hr, aeval_eq_sum y hd] at hw ⊢
  set c := (p %ₘ (X ^ n - C t)).coeff
  have hle (i) (hi : i < n) := (term_le w h c hi).trans ((w.valuation_le_one_iff _).2 hw)
  refine ⟨c 0, (w.valuation_le_one_iff _).1 (by simpa using hle 0 hn), ?_⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [hm, Finset.sum_range_succ', pow_zero, mul_one, add_sub_cancel_right, ValuationSubring.mem_nonunits_iff]
  refine w.valuation.map_sum_lt one_ne_zero fun i hi => ?_
  have hi' : i + 1 < n := by have := Finset.mem_range.1 hi; omega
  refine (hle _ hi').lt_of_ne fun e => h _ (by omega) hi' (c (i + 1))⁻¹ ?_
  rw [map_inv₀, map_inv₀]
  exact eq_inv_of_mul_eq_one_right (by rw [← map_mul, e])
end valuation

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra F E] [Algebra k E] [IsScalarTower k F E]
  {w : ValuationSubring E}

theorem exists_field [IsAlgClosed E] [Algebra.IsAlgebraic F E] (h : IsRational k (w.comap (algebraMap F E))) :
    ∃ T : IntermediateField F E, (∀ x ∈ T, x ∈ w → ∃ a : k, x - algebraMap k E a ∈ w.nonunits) ∧
      ∀ x : E, ∃ y ∈ T, w.valuation x = w.valuation y := by
  obtain ⟨T, -, hT⟩ := zorn_le_nonempty₀
    {T : IntermediateField F E | ∀ x ∈ T, x ∈ w → ∃ a : k, x - algebraMap k E a ∈ w.nonunits}
    (fun c hc hch T hT => by
      have : Nonempty c := ⟨⟨T, hT⟩⟩
      refine ⟨⨆ T : c, T.1, fun x hx => ?_, fun T hT => le_iSup (fun T : c => T.1) ⟨T, hT⟩⟩
      rw [← SetLike.mem_coe, IntermediateField.coe_iSup_of_directed hch.directedOn.directed_val] at hx
      obtain ⟨T, hx⟩ := Set.mem_iUnion.1 hx
      exact hc T.2 x hx) ⊥
    (by
      rintro x hx hw
      obtain ⟨x, rfl⟩ := IntermediateField.mem_bot.1 hx
      obtain ⟨a, ha⟩ := h x hw
      rw [BU.nonunits_comap, map_sub, ← IsScalarTower.algebraMap_apply] at ha
      exact ⟨a, ha⟩)
  refine ⟨T, hT.prop, fun x => ?_⟩
  obtain ⟨y, hxy, hy⟩ := exists_root (T := T) w (Algebra.IsIntegral.isIntegral (R := F) x).tower_top
  refine ⟨y, hT.le_of_ge (y := T⟮y⟯.restrictScalars F) (fun z hz hw => ?_) (fun z hz => T⟮y⟯.algebraMap_mem ⟨z, hz⟩)
    (IntermediateField.mem_adjoin_simple_self T y), hxy⟩
  obtain ⟨t, ht, h1⟩ := hy z hz hw
  obtain ⟨a, h2⟩ := hT.prop t t.2 ht
  refine ⟨a, ?_⟩
  rw [ValuationSubring.mem_nonunits_iff] at h1 h2 ⊢
  rw [← sub_add_sub_cancel z t]
  exact w.valuation.map_add_lt h1 h2

theorem eq_one [CharZero k] [Algebra.IsAlgebraic F E] (hw : IsPlace k w) {σ : E ≃ₐ[F] E} (hσ : Inertial w σ)
    (h : ∀ x : E, ∃ y, σ y = y ∧ w.valuation x = w.valuation y) : σ = 1 := by
  refine AlgEquiv.ext fun x => ?_
  by_contra hx
  replace hx : σ x - x ≠ 0 := sub_ne_zero.2 hx
  obtain ⟨y, hy, e⟩ := h (σ x - x)
  have hy0 : w.valuation y ≠ 0 := e ▸ w.valuation.ne_zero_iff.2 hx
  have hy1 : y ≠ 0 := w.valuation.ne_zero_iff.1 hy0
  set u := (σ x - x) / y with hu
  have hu1 : w.valuation u = 1 := by rw [hu, map_div₀, e, div_self hy0]
  have huw : u ∈ w := (w.valuation_le_one_iff _).1 hu1.le
  have key (n : ℕ) : ((σ ^ n) x - x) / y - n * u ∈ w.nonunits := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := (Carries.nonunits (g := σ) hσ.1 _).2 ih
      have h2 := hσ.2 _ (mul_mem (natCast_mem w n) huw)
      rw [ValuationSubring.mem_nonunits_iff] at h1 h2 ⊢
      convert w.valuation.map_add_lt h1 h2 using 2
      rw [pow_succ', AlgEquiv.mul_apply, map_sub, map_div₀, map_sub, hy, Nat.cast_succ, add_mul, one_mul]
      nth_rewrite 2 [hu]
      ring
  have hi : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  obtain ⟨i, j, hij, e'⟩ := ((minpoly F x).rootSet_finite E).exists_lt_map_eq_of_forall_mem (f := fun n : ℕ => (σ ^ n) x) fun n =>
    mem_rootSet.2 ⟨minpoly.ne_zero hi, by rw [aeval_algHom_apply, minpoly.aeval, map_zero]⟩
  have h3 := w.valuation.map_sub_lt (ValuationSubring.mem_nonunits_iff _ |>.1 (key i)) (ValuationSubring.mem_nonunits_iff _ |>.1 (key j))
  have h4 : ((j : k) - i) ≠ 0 := sub_ne_zero.2 (Nat.cast_injective.ne hij.ne')
  rw [show (σ ^ i) x = (σ ^ j) x from e', sub_sub_sub_cancel_left, ← sub_mul, map_mul, hu1, mul_one,
    ← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, ← map_natCast (algebraMap k E), ← map_natCast (algebraMap k E),
    ← map_sub, ← map_inv₀, map_eq_zero] at h3
  exact h3.elim h4 fun h5 => h5 (hw.mem _)

theorem isClosed_stab [Algebra.IsAlgebraic F E] : IsClosed (stab F w : Set (E ≃ₐ[F] E)) := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun σ hσ => ?_)
  obtain ⟨x, hx⟩ := not_forall.1 hσ
  have h : Filter.Tendsto (fun τ => σ⁻¹ * τ) (𝓝 σ) (𝓝 1) := (continuous_const_mul σ⁻¹).tendsto' _ _ (inv_mul_cancel σ)
  refine (h.eventually (SurfaceGroups₃.eventually_fix x)).mono fun τ hτ hs => hx ?_
  have : τ x = σ x := by simpa using congrArg σ hτ
  exact this ▸ hs x

theorem split_closed [CharZero k] [IsAlgClosed E] [IsGalois F E] (ι : AlgebraicClosure k →ₐ[k] E) (hF : IsCurve k F) (hw : IsPlace k w)
    (h : IsRational k (w.comap (algebraMap F E))) :
    ∃ s : Gal k →ₜ* (E ≃ₐ[F] E), (∀ σ a, s σ (ι a) = ι (σ a)) ∧ ∀ σ x, s σ x ∈ w ↔ x ∈ w := by
  obtain ⟨T, hT, hv⟩ := exists_field h
  let H := stab F w ⊓ T.fixingSubgroup
  have : CompactSpace H := isCompact_iff_compactSpace.1 (isClosed_stab.inter (InfiniteGalois.fixingSubgroup_isClosed T)).isCompact
  let φ : H →* Gal k := (pr F ι).toMonoidHom.comp H.subtype
  have hc : Continuous φ := (pr F ι).continuous.comp continuous_subtype_val
  have hinj : Function.Injective φ := (injective_iff_map_eq_one φ).2 fun σ hσ => Subtype.ext (eq_one hw ⟨σ.2.1, fun x hx => by
      have h1 := red_carries hF ι hw hw σ.2.1 ⟨x, hx⟩
      rw [show pr F ι σ.1 = 1 from hσ, AlgEquiv.one_apply, ← sub_eq_zero, ← map_sub, red_eq_zero_iff] at h1
      exact h1⟩
    fun x => let ⟨y, hy, e⟩ := hv x; ⟨y, σ.2.2 ⟨y, hy⟩, e⟩)
  have hsur : Function.Surjective φ := fun σ => by
    obtain ⟨g, hg, hg'⟩ := exists_conj_residue (F := T) (fun _ => Iff.rfl)
      ((σ : AlgebraicClosure k →+* AlgebraicClosure k).comp (red hF ι hw)) (red hF ι hw) fun a ha => by
        obtain ⟨b, hb⟩ := hT a a.2 ha
        have : red hF ι hw ⟨_, ha⟩ = algebraMap k _ b := (red_eq_iff hF ι hw _ _).2 (by rw [ι.commutes]; exact hb)
        rw [RingHom.comp_apply, this]
        exact σ.commutes b
    refine ⟨⟨g.restrictScalars F, hg, fun x => g.commutes x⟩, AlgEquiv.ext fun a => ?_⟩
    have h1 := red_carries hF ι hw hw (g := g.restrictScalars F) hg ⟨ι a, hw.ι_mem ι a⟩
    have h2 := hg' ⟨ι a, hw.ι_mem ι a⟩
    rw [RingHom.comp_apply] at h2
    rw [red_ι] at h1 h2
    exact h1.symm.trans h2
  let e := MulEquiv.ofBijective φ ⟨hinj, hsur⟩
  have he : Continuous e.symm := (Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv) hc).symm.continuous
  exact ⟨⟨H.subtype.comp e.symm.toMonoidHom, continuous_subtype_val.comp he⟩,
    fun σ => (constantProjection_eq_iff ι _ _).1 (e.apply_symm_apply σ), fun σ => (e.symm σ).2.1⟩

end DecompositionSplitting

theorem split : Split := fun k F E _ _ _ _ _ _ _ _ _ ι w hF hw h => by
  have : CharZero F := (RingHom.charZero_iff (algebraMap k F).injective).1 inferInstance
  have : IsAlgClosure F (AlgebraicClosure E) := .ofAlgebraic F E _
  have : IsGalois F (AlgebraicClosure E) := {}
  obtain ⟨W, rfl⟩ := exists_comap_eq (E := AlgebraicClosure E) w
  obtain ⟨s, hs, hs'⟩ := DecompositionSplitting.split_closed ((IsScalarTower.toAlgHom k E (AlgebraicClosure E)).comp ι) hF ((isPlace_comap_iff W).1 hw)
    (by rwa [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq] at h)
  let t : Gal k →* (E ≃ₐ[F] E) := (AlgEquiv.restrictNormalHom E).comp s.toMonoidHom
  have ht (σ x) : algebraMap E (AlgebraicClosure E) (t σ x) = s σ (algebraMap E _ x) := (s σ).restrictNormal_commutes E x
  have inj := (algebraMap E (AlgebraicClosure E)).injective
  refine ⟨⟨t, SurfaceGroups₃.continuous_gal t fun x => ?_⟩, fun σ a => inj ((ht _ _).trans (hs σ a)), fun σ x => ?_⟩
  · exact ((s.continuous.tendsto' _ _ (map_one s)).eventually (SurfaceGroups₃.eventually_fix (algebraMap E _ x))).mono fun σ hσ =>
      inj ((ht _ _).trans hσ)
  · change algebraMap E _ (t σ x) ∈ W ↔ algebraMap E _ x ∈ W
    rw [ht, hs']

end SectionsAndComplements.FunctionField₂
