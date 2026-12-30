import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Mochizuki.Parameters
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Descent

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Rigidity.MochizukiProPIsomorphism
open IntermediateField Module
open scoped Pointwise

section
variable {k F : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F] [IsFunctionField k F]
  {t r : F}

theorem exists_isCanonicalPencil (hg : 2 ≤ genus k F) : ∃ t r : F, IsCanonicalPencil k t r := by
  obtain ⟨x, hx, -⟩ := IsFunctionField.exists_transcendental (k := k) (F := F)
  set K := canonicalDivisor k x with hK
  obtain ⟨b, hb, b0⟩ := (sections K).ne_bot_iff.1 <| Submodule.one_le_finrank_iff.1 <| by
    rw [finrank_sections_canonicalDivisor hx]; omega
  let D := K + principalDivisor k b
  obtain ⟨⟨a, ha⟩, away⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun v : D.support => (sections (K - .single v.1 1)).comap (sections K).subtype) fun v h => by
      obtain ⟨f, hf, e⟩ := exists_mem_sections_canonicalDivisor (by omega) hx v.1
      have := Submodule.comap_subtype_eq_top.1 h hf v.1
      rw [e, WithZero.exp_le_exp] at this
      simp [hK] at this
  replace away (v : Place k F) (hv : K v + v.ord b ≠ 0) : a ∉ sections (K - .single v 1) :=
    away ⟨v, Finsupp.mem_support_iff.2 hv⟩
  obtain ⟨v, hv⟩ : ∃ v, D v ≠ 0 := Finsupp.ne_iff.1 fun h : D = 0 => by
    have := congrArg Finsupp.degree h
    rw [map_add, degree_principalDivisor, degree_canonicalDivisor hx, map_zero] at this
    omega
  have a0 : a ≠ 0 := fun h => away v hv (h ▸ zero_mem _)
  simp only [mem_sections, a0, b0, false_or, not_forall] at ha hb away
  have poles (v : Place k F) : max (-v.ord (a * b⁻¹)) 0 = K v + v.ord b := by
    classical
    rw [v.ord_mul a0 (inv_ne_zero b0), v.ord_inv]
    have := away v
    simp only [Finsupp.sub_apply, Finsupp.single_apply] at this
    grind
  have ht : Transcendental k (a * b⁻¹) :=
    v.transcendental_of_ord_ne_zero fun h => hv ((poles v).symm.trans (by simp [h]))
  have d0 := (derivative_ne_zero_iff hx).2 ht
  refine ⟨_, _, ht, mul_ne_zero d0 (inv_ne_zero b0), Finsupp.ext fun v => ?_⟩
  simp only [canonicalDivisor_eq hx ht, Finsupp.add_apply, negPart_principalDivisor_apply, poles,
    principalDivisor_apply, v.ord_mul d0 (inv_ne_zero b0), v.ord_inv]
  ring

theorem genus_eq_zero_of_degree_lt {D : Divisor k F} (hD : 0 < D) (h : D.degree < finrank k (sections D)) :
    genus k F = 0 := by
  obtain ⟨x, hx, -⟩ := IsFunctionField.exists_transcendental (k := k) (F := F)
  obtain ⟨v, hv⟩ := (Finsupp.lt_def.1 hD).2
  by_contra hg
  obtain ⟨f, hf, e⟩ := exists_mem_sections_canonicalDivisor (by omega) hx v
  have := riemannRoch hx D
  have := (Submodule.eq_of_le_of_finrank_le (sections_mono (sub_le_self (canonicalDivisor k x) hD.le))
    (by rw [finrank_sections_canonicalDivisor hx]; omega)).ge hf v
  rw [e, WithZero.exp_le_exp] at this
  exact hv.not_ge (by simpa using this)

theorem surjective_of_genus_eq {L : Type} [Field L] [Algebra k L] [IsFunctionField k L] (φ : F →ₐ[k] L)
    (hg : 2 ≤ genus k F) (h : genus k L = genus k F) : Function.Surjective φ := by
  algebraize [φ.toRingHom]
  have := IsFunctionField.finiteDimensional k F L
  obtain ⟨R, hR, e⟩ := riemannHurwitz k F L
  have : 0 ≤ R.degree := Divisor.degree_nonneg fun w => by
    have := w.ramificationIndex_pos (IsScalarTower.toAlgHom k F L)
    rw [hR, Finsupp.zero_apply]; omega
  exact (Algebra.finrank_eq_one_iff_bijective_algebraMap.1 <|
    le_antisymm (by rw [h] at e; zify at hg ⊢; nlinarith) (finrank_pos (R := F) (M := L))).2

omit [CharZero k] in
theorem finrank_dvd_degree {L : Type} [Field L] [Algebra k L] [IsFunctionField k L] [Algebra F L]
    [IsScalarTower k F L] [IsGalois F L]
    (hL : ∀ w : Place k L, w.ramificationIndex (IsScalarTower.toAlgHom k F L) = 1) {R : Divisor k L}
    (hR : ∀ (γ : L ≃ₐ[F] L) w, R (γ • w) ≤ R w) : (finrank F L : ℤ) ∣ R.degree := by
  obtain ⟨s, hs⟩ := (Place.comap_surjective (IsScalarTower.toAlgHom k F L)).hasRightInverse
  refine ⟨_, .trans (congrArg _ (Finsupp.ext fun w => ?_))
    (Divisor.degree_pullback (R.comapDomain s hs.injective.injOn))⟩
  obtain ⟨γ, hγ⟩ := exists_smul_eq_of_comap_eq (L ≃ₐ[F] L) (hs (w.comap _)).symm
  rw [Divisor.pullback_apply, hL, Finsupp.comapDomain_apply, ← Place.ext ((w.ring_smul γ).trans hγ), Nat.cast_one, one_mul]
  exact le_antisymm (by simpa using hR γ⁻¹ (γ • w)) (hR γ w)

namespace IsCanonicalPencil

theorem apply_eq (h : IsCanonicalPencil k t r) (v : Place k F) :
    canonicalDivisor k t v = max (-v.ord t) 0 + v.ord r := by
  rw [h.divisor_eq, Finsupp.add_apply, negPart_principalDivisor_apply, principalDivisor_apply]

theorem inv (h : IsCanonicalPencil k t r) : IsCanonicalPencil k t⁻¹ (-r / t ^ 3) := by
  have t0 : t ≠ 0 := fun e => h.1 (e ▸ isAlgebraic_zero)
  have ht : Transcendental k t⁻¹ := mt IsAlgebraic.inv_iff.1 h.1
  refine ⟨ht, by simp [h.2, t0], Finsupp.ext fun v => ?_⟩
  have neg (f : F) : v.ord (-f) = v.ord f := by simp [Place.ord]
  simp only [canonicalDivisor_eq h.1 ht, Finsupp.add_apply, negPart_principalDivisor_apply, h.apply_eq,
    principalDivisor_apply, Derivation.leibniz_inv, derivative_self h.1, smul_eq_mul, mul_one, div_eq_mul_inv,
    neg_mul, neg, v.ord_mul h.2 (inv_ne_zero (pow_ne_zero 3 t0)), v.ord_inv, v.ord_pow]
  omega

theorem map (h : IsCanonicalPencil k t r) {L : Type} [Field L] [Algebra k L] [IsFunctionField k L]
    (φ : F →ₐ[k] L) (hφ : ∀ w : Place k L, w.ramificationIndex φ = 1) :
    IsCanonicalPencil k (φ t) (φ r) := by
  refine ⟨mt (isAlgebraic_algHom_iff φ φ.injective).1 h.1, (map_ne_zero φ).2 h.2, Finsupp.ext fun w => ?_⟩
  simpa [negPart_principalDivisor_apply, w.ord_map φ, hφ, h.apply_eq] using canonicalDivisor_map φ h.1 w

theorem finrank_polar (h : IsCanonicalPencil k t r) : finrank k (polar k t) = genus k F := by
  have := IsParameter.of_transcendental h.1
  rw [polar_eq_sections, ← finrank_sections_add_principalDivisor _ r, ← h.3,
    finrank_sections_canonicalDivisor h.1]

theorem valuation_derivative (h : IsCanonicalPencil k t r) {v : Place k F} (hv : t ∈ v.ring) {s : F}
    (hs : v.ord s = 1) : v.valuation (r * derivative k t s) = 1 := by
  have hs' : Transcendental k s := v.transcendental_of_ord_ne_zero (by omega)
  have e := h.apply_eq v
  rw [canonicalDivisor_apply t hs, max_eq_right (neg_nonpos.2 (v.ord_nonneg_iff.2 hv)), zero_add] at e
  rw [map_mul, v.valuation_eq_exp h.2, ← e, ← v.valuation_eq_exp ((derivative_ne_zero_iff hs').2 h.1), ← map_mul,
    derivative_mul_derivative hs', derivative_self h.1, map_one]

theorem finrank_eq_one_or (h : IsCanonicalPencil k t r) {K : Type} [Field K] [Algebra k K] [IsFunctionField k K]
    [Algebra K F] [IsScalarTower k K F] (hK : (polar k t : Set F) ⊆ Set.range (algebraMap K F)) :
    finrank K F = 1 ∨ finrank K F = 2 ∧ genus k K = 0 := by
  have := IsParameter.of_transcendental h.1
  have := IsFunctionField.finiteDimensional k K F
  let φ := IsScalarTower.toAlgHom k K F
  obtain ⟨s, rfl : φ s = t⟩ := hK ((polar_eq_sections (t := t)).ge (mem_sections_negPart t))
  have hs : Transcendental k s := mt (.algHom φ) h.1
  have := IsParameter.of_transcendental hs
  have := IsFunctionField.finiteDimensional_adjoin hs
  let D := (principalDivisor k s)⁻
  have pos : 0 < D.degree := degree_negPart_principalDivisor hs ▸ Int.natCast_pos.2 finrank_pos
  have degree : finrank K F * D.degree = 2 * genus k F - 2 := by
    rw [← Divisor.degree_pullback, ← degree_canonicalDivisor h.1, h.3, map_add, degree_principalDivisor, add_zero]
    congr 1
    ext w
    simp only [D, Divisor.pullback_apply, negPart_principalDivisor_apply, w.ord_map φ]
    rw [mul_max_of_nonneg _ _ (Int.natCast_nonneg _), mul_neg, mul_zero]
  have lower : genus k F ≤ finrank k (sections D) := by
    refine h.finrank_polar.ge.trans <| (Submodule.finrank_mono fun x hx => ?_).trans
      (Submodule.finrank_map_le φ.toLinearMap _)
    obtain ⟨y, rfl⟩ := hK hx
    exact ⟨y, polar_eq_sections.le ((map_mem_polar_iff φ).1 hx), rfl⟩
  have upper := finrank_sections_le (show 0 ≤ D from negPart_nonneg _)
  rw [finrank_sections_zero, sub_zero] at upper
  have := finrank_pos (R := K) (M := F)
  have : finrank K F ≤ 2 := by zify at lower upper ⊢; nlinarith
  interval_cases finrank K F
  · exact .inl rfl
  · exact .inr ⟨rfl, genus_eq_zero_of_degree_lt (D := D)
      (lt_of_le_of_ne (negPart_nonneg _) fun e => by simp [← e] at pos) (by omega)⟩

theorem adjoin_polar (h : IsCanonicalPencil k t r) {L : Type} [Field L] [Algebra k L] [IsFunctionField k L]
    [Algebra F L] [IsScalarTower k F L] [IsGalois F L] (hn : 4 < finrank F L)
    (hL : ∀ w : Place k L, w.ramificationIndex (IsScalarTower.toAlgHom k F L) = 1) :
    adjoin k (polar k (algebraMap F L t) : Set L) = ⊤ := by
  have h' : IsCanonicalPencil k (algebraMap F L t) _ := h.map _ hL
  have := IsParameter.of_transcendental h'.1
  set K := adjoin k (polar k (algebraMap F L t) : Set L)
  have le : k⟮algebraMap F L t⟯ ≤ K :=
    adjoin_simple_le_iff.2 (subset_adjoin _ _ (polar_eq_sections.ge (mem_sections_negPart _)))
  have : Algebra.IsAlgebraic K L :=
    ⟨fun x => (this.2.1 x).tower_top_of_subalgebra_le (show _ ≤ K.toSubalgebra from le)⟩
  have := IsFunctionField.of_isAlgebraic k K L
  obtain one | ⟨two, line⟩ := h'.finrank_eq_one_or (K := K) fun x hx => ⟨⟨x, subset_adjoin _ _ hx⟩, rfl⟩
  · exact finrank_eq_one_iff_eq_top.1 one
  have stable (γ : L ≃ₐ[F] L) : K ≤ K.comap (γ.toAlgHom.restrictScalars k) := adjoin_le_iff.2 fun x hx =>
    subset_adjoin k _ (by simpa using (map_mem_polar_iff (γ.toAlgHom.restrictScalars k)).2 hx)
  obtain ⟨R, hR, e⟩ := riemannHurwitz k K L
  obtain ⟨m, hm⟩ := finrank_dvd_degree hL (R := R) fun γ w => by
    obtain ⟨f, hf⟩ := (w.comap (IsScalarTower.toAlgHom k K L)).exists_ord_eq_one
    have : (γ • w).ord (algebraMap K L ⟨γ • f.1, stable γ f.2⟩) = w.ord (algebraMap K L f) :=
      (w.smul_ord γ _).trans (congrArg _ (inv_smul_smul γ f.1))
    rw [Place.ord_algebraMap_eq_mul, Place.ord_algebraMap_eq_mul, hf, mul_one] at this
    rw [hR, hR]
    exact sub_le_sub_right (Int.le_of_dvd (Int.natCast_pos.2 (w.ramificationIndex_pos _)) ⟨_, this.symm⟩) 1
  obtain ⟨R', hR', e'⟩ := riemannHurwitz k F L
  obtain rfl : R' = 0 := by ext w; simp [hR', hL]
  rw [e', two, line, hm, map_zero] at e
  have : (finrank F L : ℤ) ≤ 4 :=
    Int.le_of_dvd (by simp) ⟨m - (2 * genus k F - 2), by push_cast at e; linarith⟩
  omega

end IsCanonicalPencil
end

variable {p g : ℕ} [Fact p.Prime] {P : ProfiniteGrp.{0}}

theorem exists_isDualBasis_range {G : ProfiniteGrp.{0}} {a b : Fin g → G} (h : IsProPresentation p a b)
    (hP : IsProPGroup p P) (f : G →ₜ* P) (hf : ∀ (χ : G →ₜ* Multiplicative ℤ_[p]) x, f x = 1 → χ x = 1) :
    ∃ (e : Fin (2 * g) → P) (β : _ → P → ℤ_[p]), IsDualBasis f.toMonoidHom.range e β := by
  classical
  let ε : Fin (2 * g) ≃ Fin g ⊕ Fin g := (finCongr (two_mul g)).trans finSumFinEquiv.symm
  let M := f.toMonoidHom.range
  have : TotallyDisconnectedSpace (Multiplicative ℤ_[p]) := inferInstanceAs (TotallyDisconnectedSpace ℤ_[p])
  have proP : IsProPGroup p (Multiplicative ℤ_[p]) := isProPGroup_of_tendsto fun x =>
    show Filter.Tendsto (fun n => p ^ n • x.toAdd) .atTop (nhds (0 : ℤ_[p])) by
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
        ((PadicInt.norm_lt_one_iff_dvd (p : ℤ_[p])).2 dvd_rfl)).mul_const x.toAdd
  have dual (c : Fin g ⊕ Fin g → ℤ_[p]) : ∃ β, IsCharacter M β ∧ ∀ j, β (f (Sum.elim a b j)) = c j := by
    obtain ⟨χ, ha, hb⟩ : ∃ χ : G →ₜ* Multiplicative ℤ_[p], χ ∘ a = (fun i => .ofAdd (c (.inl i))) ∧
        χ ∘ b = fun i => .ofAdd (c (.inr i)) :=
      h.exists_lift (P := .of (Multiplicative ℤ_[p])) proP <|
        show AnabelianReciprocityLaw.surfaceWord (G := Multiplicative ℤ_[p]) _ _ ![] = 1 by simp [AnabelianReciprocityLaw.surfaceWord]
    obtain ⟨ψ, rfl⟩ := exists_factor_of_ker_le (π := ⟨f.toMonoidHom.rangeRestrict, (map_continuous f).subtype_mk _⟩)
      f.toMonoidHom.rangeRestrict_surjective χ fun x hx => hf χ x (congrArg Subtype.val hx)
    obtain ⟨β, hβ⟩ : ∃ β : P → ℤ_[p], ∀ x : M, β x = (ψ x).toAdd :=
      ⟨_, Subtype.val_injective.extend_apply (fun x : M => (ψ x).toAdd) fun _ => 0⟩
    refine ⟨β, ⟨continuousOn_iff_continuous_domRestrict.2
      ((continuous_toAdd.comp (map_continuous ψ)).congr fun x => (hβ x).symm), fun x hx y hy => ?_⟩,
      fun j => (hβ ⟨_, _, rfl⟩).trans (j.casesOn (congrFun ha) (congrFun hb))⟩
    rw [hβ ⟨x, hx⟩, hβ ⟨y, hy⟩, ← toAdd_mul, ← map_mul, ← hβ]
    rfl
  choose β hβ apply_eq using fun i => dual fun j => if ε i = j then 1 else 0
  refine ⟨(f ∘ Sum.elim a b) ∘ ε, β, ?_, hβ, by simp [apply_eq]⟩
  rw [ε.surjective.range_comp]
  refine (closure_minimal ((Subgroup.closure_le M).2 (Set.range_comp_subset_range ..))
    (isCompact_range (map_continuous f)).isClosed).antisymm ?_
  rintro _ ⟨x, rfl⟩
  refine mem_closure_iff.2 fun U hU hx => ?_
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hU.preimage (continuous_const_mul (f x))) (by simpa using hx)
  have := h.mem_closure (f := (QuotientGroup.mk' _).comp f.toMonoidHom) (hP N)
    ((isLocallyConstant_mk N).comp_continuous (map_continuous f)) x
  rw [← Set.Sum.elim_range, ← Sum.comp_elim, MonoidHom.coe_comp, Function.comp_assoc, Set.range_comp,
    ← MonoidHom.map_closure] at this
  obtain ⟨y, hy, e⟩ := this
  exact ⟨y, by simpa using hN (QuotientGroup.eq.1 e.symm), hy⟩

theorem eventually_adjoin_polar (hg : 2 ≤ g) (hP : IsProSurfaceGroup p g P) (X : MarkedCurve g P) {t r : X.F}
    (h : IsCanonicalPencil Qbar t r) : ∀ᶠ N : OpenNormalSubgroup P in Filter.atBot,
      adjoin Qbar (polar Qbar (algebraMap X.F (X.cover N.toSubgroup) t) : Set (X.cover N.toSubgroup)) = ⊤ := by
  obtain ⟨f, hf, onto⟩ := hP.exists_homology 1
  filter_upwards [Filter.eventually_le_atBot ⟨⟨f.ker, hf {1}⟩, f.normal_ker⟩] with N hN
  have : IsGalois X.F (X.cover N.toSubgroup) := by
    rw [← InfiniteGalois.normal_iff_isGalois, X.fixingSubgroup_cover N.isClosed]
    exact N.isNormal'.map _ X.toAlgAut_bijective.2
  refine h.adjoin_polar ?_ (X.ramificationIndex_cover _)
  have : N.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  calc 4 < 2 ^ (2 * 2) := by norm_num
    _ ≤ p ^ (2 * g) := by have := (Fact.out : p.Prime).two_le; gcongr; omega
    _ = f.ker.index := by rw [Subgroup.index_ker, f.range_eq_top.2 onto]; simp
    _ ≤ _ := (Subgroup.index_antitone (H := N.toSubgroup) hN).trans (X.finrank_cover _).ge

variable [RiemannExistence]

omit [Fact p.Prime] in
theorem exists_universal_projection (hP : IsProSurfaceGroup p g P) (X : MarkedCurve g P)
    (i : X.E →ₐ[X.F] AlgebraicClosure X.F) :
    ∃ π : AnabelianReciprocityLaw.GaloisGroup X.F →ₜ* P, Function.Surjective π ∧ (∀ σ y, i (π σ • y) = σ (i y)) ∧
      KillsInertia Qbar π ∧ ∀ (K : Subgroup (AnabelianReciprocityLaw.GaloisGroup X.F)) (n : ℕ), IsClosed K.carrier → K.FiniteIndex →
        (∀ σ, σ ^ p ^ n ∈ K) → (∀ w : Place Qbar (AlgebraicClosure X.F), MulAction.stabilizer _ w.ring ≤ K) →
        ∀ σ, π σ = 1 → σ ∈ K := by
  have := Algebra.charZero_of_charZero Qbar X.F
  obtain ⟨π, -, inertia, factor⟩ := X.exists_proPFundamentalGroup hP
  obtain ⟨r, onto, hi, hr⟩ := exists_galoisRestriction Qbar i
  obtain ⟨r, rfl⟩ := factor (.of _) (X.isProPGroup hP) r (hr _ X.isUnramifiedCover)
  obtain ⟨ψ, hψ⟩ := X.exists_galoisEquiv
  let α : P →ₜ* P := .comp ⟨ψ.symm.toMonoidHom, ψ.symm.continuous⟩ r
  replace onto : Function.Surjective (α ∘ π) := ψ.symm.surjective.comp onto
  refine ⟨α.comp π, onto, fun σ y => ?_, fun w σ h => by simp [inertia w σ h], fun K n hK _ pow hw σ hσ => ?_⟩
  · rw [← hψ, ← hi]
    exact congrArg (fun τ : X.E ≃ₐ[X.F] X.E => i (τ y)) (ψ.apply_symm_apply _)
  have := QuotientGroup.discreteTopology (K.normalCore.isOpen_of_isClosed_of_finiteIndex (K.normalCore_isClosed hK))
  have hQ : IsPGroup p (_ ⧸ K.normalCore) := QuotientGroup.forall_mk.2 fun σ =>
    ⟨n, (QuotientGroup.eq_one_iff (σ ^ p ^ n)).2 fun τ => conj_pow (a := τ) ▸ pow _⟩
  obtain ⟨f, hf⟩ := factor (.of (_ ⧸ K.normalCore)) (fun _ => hQ.to_quotient _)
    ⟨QuotientGroup.mk' _, continuous_quot_mk⟩ fun w σ h => (QuotientGroup.eq_one_iff σ).2 fun τ => by
      obtain ⟨w', hw'⟩ := w.exists_over (τ.toAlgHom.restrictScalars Qbar)
      have : τ • w.ring = w'.ring := smul_valuationSubring_eq_iff.2 fun x => (hw' x).symm
      exact hw w' (by simp [← this, mul_smul, h])
  have : π σ = 1 := (map_eq_one_iff α (hP.injective_of_surjective hP α onto.of_comp)).1 hσ
  exact K.normalCore_le <| (QuotientGroup.eq_one_iff σ).1 <|
    (DFunLike.congr_fun hf σ).symm.trans (by simp [this])

theorem exists_isDualBasis (hP : IsProSurfaceGroup p g P) (X : MarkedCurve g P) (M : OpenNormalSubgroup P) :
    ∃ (e : Fin (2 * genus Qbar (X.cover M.toSubgroup)) → P) (β : _ → P → ℤ_[p]),
      IsDualBasis M.toSubgroup e β := by
  let L := X.cover M.toSubgroup
  let Ω := AlgebraicClosure X.F
  let i : X.E →ₐ[X.F] Ω := IsAlgClosed.lift
  obtain ⟨π, hπ, hi, inertia, maximal⟩ := exists_universal_projection hP X i
  let _ : Algebra L Ω := (i.comp L.val).toAlgebra
  have := Algebra.charZero_of_charZero Qbar X.F
  have : IsScalarTower X.F L Ω := .of_algHom _
  have : IsScalarTower Qbar L Ω := .to₁₃₄ Qbar X.F L Ω
  have : IsAlgClosure L Ω := ⟨inferInstance, .tower_top (K := X.F) L⟩
  have : IsGalois L Ω := .tower_top_of_isGalois X.F L Ω
  obtain ⟨G, ρ, a, b, hρ, hab, ker⟩ := RiemannExistence.exists_presentation Qbar L Ω
  let j : (Ω ≃ₐ[L] Ω) →ₜ* AnabelianReciprocityLaw.GaloisGroup X.F := ⟨AlgEquiv.restrictScalarsHom X.F,
    continuous_of_isOpen_stabilizer _ fun y => stabilizer_isOpen_of_isIntegral (K := L) y⟩
  have range : j.toMonoidHom.range = M.toSubgroup.comap π.toMonoidHom := by
    refine le_antisymm ?_ fun σ hσ => ⟨⟨σ.toEquiv, map_mul σ, map_add σ, fun y => ?_⟩, rfl⟩
    · rintro _ ⟨σ, rfl⟩
      exact X.mem_of_smul_eq M.1 fun y hy => i.injective ((hi _ y).trans (σ.commutes ⟨y, hy⟩))
    · exact (hi σ y).symm.trans (congrArg i (MarkedCurve.mem_cover.1 y.2 _ hσ))
  obtain ⟨f, hf⟩ := exists_factor_of_ker_le hρ (π.comp j) <| ker.trans_le <|
    Subgroup.topologicalClosure_minimal (t := (π.comp j).toMonoidHom.ker) _
      (iSup_le fun w σ h => inertia w (j σ) h) (isClosed_singleton.preimage (map_continuous (π.comp j)))
  replace hf : ∀ σ, f (ρ σ) = π (j σ) := DFunLike.congr_fun hf
  have hM : f.toMonoidHom.range = M.toSubgroup := by
    rw [← Subgroup.map_comap_eq_self_of_surjective (f := π.toMonoidHom) hπ M.toSubgroup, ← range]
    ext γ
    simp [hρ.exists, hf]
  suffices ∀ (χ : G →ₜ* Multiplicative ℤ_[p]) x, f x = 1 → χ x = 1 by
    simpa only [hM] using exists_isDualBasis_range (.of_isSurfacePresentation p hab) hP.1 f this
  refine fun χ => hρ.forall.2 fun σ hσ => PadicInt.ext_of_toZModPow.1 fun n => ?_
  let q := (PadicInt.toZModPow n).toAddMonoidHom.toMultiplicative.comp (χ.comp ρ).toMonoidHom
  have injective : Function.Injective j.toMonoidHom := AlgEquiv.restrictScalarsHom_injective X.F
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.1 (hP.1 M)
  have closed : IsClosed (q.ker : Set (Ω ≃ₐ[L] Ω)) :=
    (IsNoetherianRing.isClosed_ideal (RingHom.ker (PadicInt.toZModPow n))).preimage
      (continuous_toAdd.comp (map_continuous (χ.comp ρ)))
  refine .trans ((Subgroup.mem_map_iff_mem injective).1 <| maximal (q.ker.map j.toMonoidHom) (m + n)
    (closed.isCompact.image (map_continuous j)).isClosed ⟨?_⟩ (fun τ => ?_)
    (fun w τ h => ?_) (j σ) (hf σ ▸ hσ)) (map_zero (PadicInt.toZModPow n)).symm
  · rw [Subgroup.index_map_of_injective _ injective, range, Subgroup.index_comap_of_surjective _ hπ]
    exact mul_ne_zero Subgroup.FiniteIndex.index_ne_zero Subgroup.index_ne_zero_of_finite
  · obtain ⟨τ', e⟩ := range.ge (show π (τ ^ p ^ m) ∈ M.toSubgroup by
      rw [map_pow, ← hm]; exact M.toSubgroup.pow_index_mem _)
    refine ⟨τ' ^ p ^ n, (map_pow q ..).trans ?_, by rw [map_pow, e, pow_add, pow_mul]⟩
    simpa using pow_card_eq_one (x := q τ')
  · obtain ⟨τ, rfl⟩ := range.ge (show π τ ∈ M.toSubgroup from inertia w τ h ▸ one_mem _)
    have : ρ τ = 1 := ker.ge (Subgroup.le_topologicalClosure _ (Subgroup.mem_iSup_of_mem w h))
    exact ⟨τ, by simp [q, this], rfl⟩

theorem eventually_isomorphic (hg : 2 ≤ g) (hP : IsProSurfaceGroup p g P) (X Y : MarkedCurve g P) :
    ∀ᶠ N : OpenNormalSubgroup P in Filter.atBot, ∀ θ : X.cover N.toSubgroup →ₐ[Qbar] Y.E,
      (∀ (γ : P) (x y : X.cover N.toSubgroup), γ • x.1 = y.1 → γ • θ x = θ y) → X.Isomorphic Y := by
  obtain ⟨N₀, separating⟩ := X.exists_separating_level hg hP Y
  filter_upwards [Filter.eventually_le_atBot N₀] with N hN θ hθ
  obtain ⟨e, he⟩ : ∃ e : X.F ≃ₐ[Qbar] Y.F, ∀ x, algebraMap Y.F Y.E (e x) = θ (algebraMap X.F _ x) := by
    let j := IsScalarTower.toAlgHom Qbar Y.F Y.E
    let φ := (AlgEquiv.ofInjectiveField j).symm.toAlgHom.comp <|
      (θ.comp (IsScalarTower.toAlgHom Qbar X.F _)).codRestrict j.range fun x =>
        Algebra.IsInvariant.isInvariant (A := Y.F) (G := P) _ fun γ => hθ γ _ _ (smul_algebraMap γ x)
    exact ⟨.ofBijective φ ⟨φ.injective,
      surjective_of_genus_eq φ (hg.trans X.genus_eq.ge) (Y.genus_eq.trans X.genus_eq.symm)⟩,
      fun x => congrArg Subtype.val ((AlgEquiv.ofInjectiveField j).apply_symm_apply _)⟩
  obtain ⟨ε, hε⟩ : ∃ ε : X.E ≃+* Y.E, ∀ x : X.cover N.toSubgroup, ε x = θ x := by
    obtain ⟨-, -, -, ε, hε, -⟩ := X.exists_induces hP Y e.toRingEquiv
    let φ : X.cover N.toSubgroup →ₐ[X.F] X.E :=
      ⟨ε.symm.toRingHom.comp θ.toRingHom, fun x => ε.symm_apply_eq.2 ((hε x).trans (he x)).symm⟩
    exact ⟨(RingEquiv.ofBijective _ (Algebra.IsAlgebraic.algHom_bijective (φ.liftNormal X.E))).trans ε,
      fun x => ε.eq_symm_apply.1 (φ.liftNormal_commutes X.E x)⟩
  have lifts (x : X.F) := (hε (algebraMap X.F _ x)).trans (he x).symm
  obtain ⟨α, hα⟩ := MarkedCurve.exists_equivariant (e := e.toRingEquiv) ε lifts
  refine ⟨_, separating e.toRingEquiv α ⟨e.commutes, ε, lifts, hα⟩ fun γ => hN ?_⟩
  refine X.mem_of_smul_eq N.1 fun y hy => ?_
  have mem : α γ • y ∈ X.cover N.toSubgroup := MarkedCurve.mem_cover.2 fun δ hδ => by
    simpa [mul_smul, inv_smul_eq_iff] using MarkedCurve.mem_cover.1 hy _ (N.isNormal'.conj_mem' δ hδ (α γ))
  rw [mul_smul, inv_smul_eq_iff, ← ε.injective.eq_iff, hα γ, hε ⟨y, hy⟩, hε ⟨_, mem⟩]
  exact (hθ _ _ _ rfl).symm

end MainClauses.AnabelianReciprocity.Forms.Rigidity.MochizukiProPIsomorphism
