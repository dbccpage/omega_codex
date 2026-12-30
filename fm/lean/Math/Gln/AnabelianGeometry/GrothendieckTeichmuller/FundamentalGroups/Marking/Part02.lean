import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.Marking.Statement

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.MarkingUniqueness
open Polynomial

theorem zp_hat_of_ofAdd (g : F2) (k : ℤ) : zp g (Hat.of (Multiplicative.ofAdd k)) = g ^ k := by
  unfold zp
  rw [Hat.lift_of]
  simp

theorem geometricGalois_mul_apply (a b : GeometricGaloisGroup₂) (r : RatFuncClosure₂) : (a * b).1 r = a.1 (b.1 r) := rfl

theorem geometricGalois_zpow_apply_of_eq_mul (a : GeometricGaloisGroup₂) (r : RatFuncClosure₂) (z : Qb) (hz : z ≠ 0) (h : a.1 r = z * r) (k : ℤ) :
    (a ^ k).1 r = (z : RatFuncClosure₂) ^ k * r := by
  have hz' : (z : RatFuncClosure₂) ≠ 0 := fun e => hz (Subtype.ext e)
  have s : ∀ k : ℤ, (a ^ (k + 1)).1 r = z * (a ^ k).1 r := fun k => by
    rw [zpow_add_one, geometricGalois_mul_apply, h, map_mul, (a ^ k).2 z]
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih => rw [s, ih, zpow_add_one₀ hz']; ring
  | pred n ih =>
    have := s (-(n : ℤ) - 1)
    rw [sub_add_cancel, ih] at this
    apply mul_left_cancel₀ hz'
    rw [← this, zpow_sub_one₀ hz']
    field_simp

theorem isOpen_setOf_geometricGalois_apply_eq (a : GeometricGaloisGroup₂) (r : RatFuncClosure₂) : IsOpen {b : GeometricGaloisGroup₂ | b.1 r = a.1 r} := by
  have h : IsOpen (MulAction.stabilizer RatFuncAbsoluteGaloisGroup r : Set RatFuncAbsoluteGaloisGroup) := stabilizer_isOpen_of_isIntegral r
  have c : Continuous fun b : GeometricGaloisGroup₂ => (a⁻¹ * b).1 := by fun_prop
  convert h.preimage c using 1
  ext b
  change b.1 r = a.1 r ↔ a.1.symm (b.1 r) = r
  rw [AlgEquiv.symm_apply_eq]

theorem exists_isPrimitiveRoot_map_eq_exp (j : Qb →+* ℂ) (hj : Set.range j = GaloisActionOnCovers.kk) (N : ℕ) (hN : 0 < N) :
    ∃ z : Qb, j z = Complex.exp (2 * Real.pi * Complex.I / N) ∧ IsPrimitiveRoot (z : RatFuncClosure₂) N := by
  have p := Complex.isPrimitiveRoot_exp N hN.ne'
  have : Complex.exp (2 * Real.pi * Complex.I / N) ∈ Set.range j := by
    rw [hj]
    exact mem_algebraicClosure_iff'.2 (p.isIntegral hN).tower_top
  obtain ⟨z, hz⟩ := this
  refine ⟨z, hz, ?_⟩
  rw [← hz] at p
  exact (p.of_map_of_injective j.injective).map_of_injective
    (f := (algebraicClosure ℚ RatFuncClosure₂).val) Subtype.val_injective

theorem kummer_image_eq_of_same_action_on_roots [CompactSpace GeometricGaloisGroup₂] (j : Qb →+* ℂ) (hj : Set.range j = GaloisActionOnCovers.kk) (π : GeometricGaloisGroup₂ →ₜ* F2)
    (hs : Function.Surjective π) (u : RatFuncClosure₂) (hu : u ≠ 0) (g : F2) (hG : Gen j π u g) (a : GeometricGaloisGroup₂)
    (ha : ∀ (N : ℕ) (r : RatFuncClosure₂) (z : Qb), 0 < N → r ^ N = u →
      j z = Complex.exp (2 * Real.pi * Complex.I / N) → a.1 r = z * r)
    (n : ProfiniteInt₃) (hn : zp g n = π a) : π a = g := by
  by_contra hne
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (G := F2) (U := {(π a)⁻¹ * g}ᶜ) isOpen_compl_singleton
    (fun e => hne (inv_mul_eq_one.1 (Eq.symm e)))
  have hfin : Finite (F2 ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
  have hN : 0 < U.toSubgroup.index := Nat.card_pos
  have hg : g ^ U.toSubgroup.index ∈ U.toSubgroup := Subgroup.pow_index_mem _ g
  generalize U.toSubgroup.index = N at hN hg
  obtain ⟨z, hz, pz⟩ := exists_isPrimitiveRoot_map_eq_exp j hj N hN
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq u hN
  have hr0 : r ≠ 0 := fun e => hu (by rw [← hr, e, zero_pow hN.ne'])
  have hz0 : (z : RatFuncClosure₂) ≠ 0 := pz.ne_zero hN.ne'
  obtain ⟨a', ha'⟩ := hs g
  have h1 := hG.2 a' ha' N r z hN hr hz
  have hc : IsClosed (π '' {b : GeometricGaloisGroup₂ | b.1 r = a.1 r}ᶜ) :=
    ((isOpen_setOf_geometricGalois_apply_eq a r).isClosed_compl.isCompact.image π.continuous).isClosed
  have hm : π a ∉ π '' {b : GeometricGaloisGroup₂ | b.1 r = a.1 r}ᶜ := by
    rintro ⟨b, hb, e⟩
    apply hb
    have h2 := hG.2 (a' * (a⁻¹ * b)) (by simp [ha', e]) N r z hN hr hz
    rw [geometricGalois_mul_apply, ← h1] at h2
    exact (AlgEquiv.symm_apply_eq a.1).1 (a'.1.injective h2)
  have cz : Continuous (zp g) := (Hat.lift (zpowersHom F2 g)).continuous
  have o2 : IsOpen {w : F2 | (π a)⁻¹ * w ∈ U.toSubgroup} :=
    U.isOpen.preimage (continuous_const.mul continuous_id)
  obtain ⟨k, hk1, hk2⟩ := (Hat.dense (G := Multiplicative ℤ)).exists_mem_open
    ((hc.isOpen_compl.inter o2).preimage cz) ⟨n, by
      rw [Set.mem_preimage, hn]; exact ⟨hm, by simp⟩⟩
  have ek : zp g (Hat.of k) = g ^ k.toAdd := zp_hat_of_ofAdd g k.toAdd
  rw [ek] at hk1 hk2
  generalize k.toAdd = k at hk1 hk2
  have h3 : (a' ^ k).1 r = a.1 r := by
    by_contra e
    exact hk1 ⟨a' ^ k, e, by rw [map_zpow, ha']⟩
  rw [geometricGalois_zpow_apply_of_eq_mul a' r z (fun e => hz0 (by rw [e]; rfl)) h1, ha N r z hN hr hz] at h3
  have h4 : (z : RatFuncClosure₂) ^ (1 - k) = 1 := by
    rw [zpow_sub₀ hz0, mul_right_cancel₀ hr0 h3, zpow_one, div_self hz0]
  obtain ⟨q, hq⟩ := (pz.zpow_eq_one_iff_dvd _).1 h4
  have h5 : g ^ (1 - k) ∈ U.toSubgroup := by
    rw [hq, zpow_mul, zpow_natCast]; exact zpow_mem hg q
  have h6 := U.toSubgroup.mul_mem hk2 h5
  rw [mul_assoc, ← zpow_add, add_sub_cancel, zpow_one] at h6
  exact hU h6 rfl

theorem inertia_generator_isConj (av : GaloisActionOnCovers.AV) (tr : GaloisActionOnCovers.GaloisAlgebraStatementA) (vl : GaloisActionOnCovers.ValuationStatement₂) (t0 : RingMapsConjugate) (j : Qb →+* ℂ)
    (π π' : GeometricGaloisGroup₂ →ₜ* F2) (α : F2 →ₜ* F2) (hα : ∀ a, π' a = α (π a)) (hs : Function.Surjective π')
    (u : RatFuncClosure₂) (hu : u ≠ 0) (hf : ∀ a : RatFuncAbsoluteGaloisGroup, a u = u) (b : Qb)
    (hb : ∀ V : ValuationSubring RatFuncClosure₂, V.valuation (tt - b) = V.valuation u) (g : F2)
    (hG : Gen j π u g) (hG' : Gen j π' u g) : IsConj g (α g) := by
  haveI := tr.1
  obtain ⟨V, hV, hv, hI⟩ := hG.1
  obtain ⟨V', hV', hv', hI'⟩ := hG'.1
  obtain ⟨L, hL, hl, hD⟩ := vl.2.2 j V b hV (by rw [hb]; exact hv)
  obtain ⟨L', hL', hl', hD'⟩ := vl.2.2 j V' b hV' (by rw [hb]; exact hv')
  obtain ⟨c, hc⟩ := t0 j L L' hL hL' (hl.trans hl'.symm)
  have : g ∈ π '' Ine V := by
    rw [hI]; exact ⟨_, (zp_hat_of_ofAdd g 1).trans (zpow_one g)⟩
  obtain ⟨a, ha, hag⟩ := this
  rw [hD] at ha
  have h1 : c⁻¹ * a * c ∈ Ine V' := by
    rw [hD']
    intro w hw
    rw [hc _ (av.2.2.1 _ w hw), hc w hw, ← geometricGalois_mul_apply, show c * (c⁻¹ * a * c) = a * c by group,
      geometricGalois_mul_apply]
    exact ha _ (av.2.2.1 _ w hw)
  have h2 : π' (c⁻¹ * a * c) ∈ Set.range (zp g) := hI' ▸ Set.mem_image_of_mem _ h1
  obtain ⟨n, hn⟩ := h2
  have h3 := kummer_image_eq_of_same_action_on_roots j (av.2.2.2.2.2.1 j).1 π' hs u hu g hG' _ (fun N r z hN hr hz => by
    rw [geometricGalois_mul_apply, geometricGalois_mul_apply, hG.2 a hag N (c.1 r) z hN (by rw [← map_pow, hr, hf]) hz, map_mul,
      (c⁻¹).2 z, ← geometricGalois_mul_apply, inv_mul_cancel]
    rfl) n hn
  rw [map_mul, map_mul, map_inv, hα a, hag] at h3
  refine isConj_iff.2 ⟨π' c, ?_⟩
  generalize α g = x at h3
  rw [← h3]; group

theorem mk_l2 : l2 := by
  intro av tr vl t0 j π π' α h h' hα
  have ft : ∀ a : RatFuncAbsoluteGaloisGroup, a tt = tt := fun a => a.commutes _
  have inj := (algebraMap (RatFunc ℚ) RatFuncClosure₂).injective
  have n0 : tt ≠ 0 := (map_ne_zero_iff _ inj).2 RatFunc.X_ne_zero
  have n1 : 1 - tt ≠ 0 := by
    intro e
    have : (RatFunc.X : RatFunc ℚ) = 1 := inj (by rw [map_one]; exact (sub_eq_zero.1 e).symm)
    have := congrArg RatFunc.intDegree this
    simp at this
  exact ⟨inertia_generator_isConj av tr vl t0 j π π' α hα h'.onto tt n0 ft 0 (fun V => by simp) fx h.zero h'.zero,
    inertia_generator_isConj av tr vl t0 j π π' α hα h'.onto (1 - tt) n1 (fun a => by rw [map_sub, map_one, ft]) 1
      (fun V => V.valuation.map_sub_swap _ _) fy h.one h'.one⟩

end PadicSections.GrothendieckTeichmullerTheory.MarkingUniqueness
