import Gln.AnabelianGeometry.CoveringTowers.Example.DoubleCover

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Example

open Function Polynomial AnabelianReciprocity.Forms.HyperbolicCurveLGroup AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Markings AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Curves
open AnabelianReciprocity.Forms.HyperbolicCurveLGroup.SurfaceGroup (c)

namespace Hyperelliptic

section Kummer

variable {k Ω : Type} [Field k] [CharZero k] [Field Ω] [Algebra k[X] Ω] [Algebra (RatFunc k) Ω]
  [IsScalarTower k[X] (RatFunc k) Ω] {y : Ω} {f : k[X]}

omit [CharZero k] in
theorem apply_eq_or_eq_neg (hy : y ^ 2 = algebraMap _ _ f) (γ : Ω ≃ₐ[RatFunc k] Ω) : γ y = y ∨ γ y = -y :=
  sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [← map_pow, hy, apply_algebraMap])

theorem apply_eq_of_mem_inertiaAt (hy : y ^ 2 = algebraMap _ _ f) {z : k} (hz : f.eval z ≠ 0)
    {V : ValuationSubring Ω} (hV : LiesOver V (some z)) {γ} (hγ : γ ∈ inertiaAt k V) : γ y = y := by
  refine (apply_eq_or_eq_neg hy γ).resolve_right fun h => ?_
  have small := hγ y (hV.mem_of_isIntegral (.of_pow two_pos (hy ▸ isIntegral_algebraMap)))
  have square : (γ y - y) ^ 2 = algebraMap k[X] Ω (4 * f) := by rw [map_mul, map_ofNat, ← hy, h]; ring
  refine (pow_lt_one₀ zero_le small two_ne_zero).ne ?_
  rw [← map_pow, square]
  exact hV.valuation_eq_one (by simpa using hz)

variable [IsAlgClosure (RatFunc k) Ω]

theorem exists_apply_ne {z : k} (hy : y ^ 2 = algebraMap k[X] Ω (X - C z)) : ∃ γ : Ω ≃ₐ[RatFunc k] Ω, γ y ≠ y := by
  have : IsGalois (RatFunc k) Ω := {}
  by_contra! h
  obtain ⟨u, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed y).2 h
  rw [IsScalarTower.algebraMap_apply k[X] (RatFunc k), ← map_pow, (algebraMap (RatFunc k) Ω).injective.eq_iff] at hy
  have degree := congrArg RatFunc.intDegree hy
  rw [RatFunc.intDegree_polynomial, natDegree_X_sub_C] at degree
  have hu : u ≠ 0 := by rintro rfl; simp at degree
  rw [sq, RatFunc.intDegree_mul hu hu] at degree
  omega

variable [CharZero Ω]

theorem sign_injective (hy : y ≠ 0) {a b : ℤˣ} (h : (a : ℤ) * y = (b : ℤ) * y) : a = b :=
  Units.ext (Int.cast_injective (mul_right_cancel₀ hy h))

omit [CharZero k] in
theorem exists_kummerCharacter (hy : y ^ 2 = algebraMap _ _ f) (h₀ : y ≠ 0) :
    ∃ χ : (Ω ≃ₐ[RatFunc k] Ω) →ₜ* ℤˣ, ∀ γ, γ y = (χ γ : ℤ) * y := by
  have (γ : Ω ≃ₐ[RatFunc k] Ω) : ∃ a : ℤˣ, γ y = (a : ℤ) * y :=
    (apply_eq_or_eq_neg hy γ).elim (fun h => ⟨1, by simpa⟩) fun h => ⟨-1, by simpa⟩
  choose χ hχ using this
  refine ⟨⟨.mk' χ fun γ δ => sign_injective h₀ ?_, ?_⟩, hχ⟩
  · rw [← hχ, AlgEquiv.mul_apply, hχ δ, map_mul, map_intCast, hχ γ]
    push_cast
    ring
  · exact (IsLocallyConstant.desc χ (fun a => (a : ℤ) * y)
      (by simpa only [comp_def, hχ] using AnabelianReciprocityLaw.Layers.Places.isLocallyConstant_apply (F := RatFunc k) y)
      fun _ _ => sign_injective h₀).continuous

variable {r : ℕ} {S : Fin r → k} {μ : (Ω ≃ₐ[RatFunc k] Ω) →ₜ* ProSurface 0 (r + 1)}

theorem exists_character_of_point (hS : Injective S) (hμ : IsMarking (withInfinity S) μ) {i : Fin r}
    (hy : y ^ 2 = algebraMap k[X] Ω (X - C (S i))) : ∃ χ : ProSurface 0 (r + 1) →ₜ* ℤˣ,
      (∀ γ, γ y = (χ (μ γ) : ℤ) * y) ∧ χ (η (c 0)) = -1 ∧ ∀ j : Fin r, χ (η (c j.succ)) = if j = i then -1 else 1 := by
  have : IsGalois (RatFunc k) Ω := {}
  obtain ⟨δ, hδ⟩ := exists_apply_ne hy
  have h₀ : y ≠ 0 := by rintro rfl; exact hδ (map_zero δ)
  obtain ⟨ψ, hψ⟩ := exists_kummerCharacter hy h₀
  have unramified {z V γ} (hz : z ≠ S i) (hV : LiesOver V (some z)) (hγ : γ ∈ inertiaAt k V) : ψ γ = 1 :=
    sign_injective h₀ (by simpa [← hψ] using apply_eq_of_mem_inertiaAt hy (by simpa [sub_eq_zero]) hV hγ)
  obtain ⟨χ, hχ : ∀ γ, χ (μ γ) = ψ γ⟩ := DoubleCover.exists_factorisation μ.1 μ.continuous hμ.surjective ψ.1 ψ.continuous <|
    hμ.ker.trans_le <| inertiaOff_le (isClosed_singleton.preimage ψ.continuous) fun
      | none, hz => (hz ⟨0, rfl⟩).elim
      | some z, hz => fun V hV γ => unramified (z := z) (fun h => hz ⟨i.succ, congrArg some h.symm⟩) hV
  have other (j) (hj : j ≠ i) : χ (η (c j.succ)) = 1 := by
    obtain ⟨V, hV⟩ := exists_liesOver (Ω := Ω) (some (S j))
    obtain ⟨d, hd⟩ := hμ.cusp j.succ V hV
    obtain ⟨γ, hγ, e⟩ := hd.ge ⟨_, subset_closure (Subgroup.mem_zpowers _), rfl⟩
    rw [← unramified (hS.ne hj) hV hγ, ← hχ, e, innerAut_apply, map_mul, map_mul, map_inv, mul_inv_cancel_comm]
  have relation : ∏ j, χ (η (c j)) = 1 := by
    have := congrArg (χ.1.comp η) (AnabelianReciprocity.Forms.HyperbolicCurveLGroup.SurfaceGroup.relation (g := 0))
    rwa [AnabelianReciprocity.Forms.HyperbolicCurveLGroup.SurfaceGroup.map_surfaceWord, AnabelianReciprocityLaw.surfaceWord, List.ofFn_zero, List.prod_nil, one_mul,
      List.prod_ofFn, map_one] at this
  rw [Fin.prod_univ_succ, Fintype.prod_eq_single i other, mul_eq_one_iff_eq_inv, Int.units_inv_eq_self] at relation
  have own : χ (η (c i.succ)) = -1 := (Int.units_eq_one_or _).resolve_left fun h => hδ <| by
    have : χ = 1 := ProSurface.hom_ext (·.elim0) (·.elim0)
      (Fin.cases (relation.trans h) fun j => (eq_or_ne j i).elim (· ▸ h) (other j))
    simp [hψ, ← hχ, this]
  exact ⟨χ, fun γ => hχ γ ▸ hψ γ, relation.trans own, fun j => by split_ifs with h; exacts [h ▸ own, other j h]⟩

variable [IsAlgClosed Ω]

theorem exists_character (hr : Odd r) (hS : Injective S) (hμ : IsMarking (withInfinity S) μ) :
    ∃ (y : Ω) (ε : ProSurface 0 (r + 1) →ₜ* ℤˣ), y ^ 2 = algebraMap k[X] Ω (∏ i, (X - C (S i))) ∧
      (∀ i, ε (η (c i)) = -1) ∧ ∀ γ, γ y = y ↔ ε (μ γ) = 1 := by
  choose u hu using fun i => IsAlgClosed.exists_pow_nat_eq (algebraMap k[X] Ω (X - C (S i))) two_pos
  choose χ hχ infinite finite using fun i => exists_character_of_point hS hμ (hu i)
  obtain ⟨ε, hε⟩ : ∃ ε : ProSurface 0 (r + 1) →ₜ* ℤˣ, ∀ x, ε x = ∏ i, χ i x :=
    ⟨⟨.mk' (∏ i, χ i ·) (by simp [Finset.prod_mul_distrib]),
      show Continuous (∏ i, χ i ·) by fun_prop⟩, fun _ => rfl⟩
  have h₀ : ∏ i, u i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ h => by simpa [h] using exists_apply_ne (hu i)
  refine ⟨∏ i, u i, ε, by simp only [← Finset.prod_pow, hu, map_prod], fun i => ?_, fun γ => ?_⟩
  · cases i using Fin.cases with
    | zero => simpa only [hε, infinite, Fin.prod_const] using hr.neg_one_pow (α := ℤˣ)
    | succ i => simp [hε, finite]
  · have : γ (∏ i, u i) = (ε (μ γ) : ℤ) * ∏ i, u i := by simp [hχ, hε, Finset.prod_mul_distrib]
    rw [this, mul_eq_right₀ h₀, Int.cast_eq_one, Units.val_eq_one]

end Kummer

open IntermediateField

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k[X] Ω] {y : Ω}
  {σ : k ≃ₐ[K] k} {e : Ω ≃+* Ω}

theorem semilinear_apply {r : ℕ} {S : Fin r → K}
    (hy : y ^ 2 = algebraMap k[X] Ω (∏ i, (X - C (algebraMap K k (S i)))))
    (he : Semilinear (σ.toRingEquiv : k →+* k) (e : Ω →+* Ω)) : e y = y ∨ e y = -y := by
  rw [← sq_eq_sq_iff_eq_or_eq_neg, ← map_pow, hy]
  exact (he _).trans (congrArg _ (by simp [Polynomial.map_prod]))

variable [Algebra K Ω]

variable (K k y) in
noncomputable def functionField : IntermediateField K Ω := adjoin K {algebraMap k[X] Ω X, y}

variable [IsScalarTower K k[X] Ω]

theorem apply_eq_of_mem_functionField (he : Semilinear (σ.toRingEquiv : k →+* k) (e : Ω →+* Ω)) (hy : e y = y) :
    ∀ x ∈ functionField K k y, e x = x := by
  refine apply_eq_of_mem_adjoin (F := K) (.ofRingEquiv (f := e) fun a => ?_) ?_
  · simpa [IsScalarTower.algebraMap_apply K k[X] Ω] using he (C (algebraMap K k a))
  · rintro x (rfl | rfl)
    exacts [by simpa using he X, hy]

variable (K k Ω) in
noncomputable def constants : k →ₐ[K] Ω := (IsScalarTower.toAlgHom K k[X] Ω).comp CAlgHom

variable [IsGalois K k] [IsAlgClosed k]

theorem algebraicClosure_functionField
    (h : ∀ σ : k ≃ₐ[K] k, ∃ e : Ω ≃+* Ω, Semilinear (σ.toRingEquiv : k →+* k) (e : Ω →+* Ω) ∧ e y = y) :
    algebraicClosure K (functionField K k y) = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  obtain ⟨a, ha : constants K k Ω a = x⟩ := (isAlgebraic_iff.1 (mem_algebraicClosure_iff.1 hx)).isIntegral
    |>.mem_range_algHom_of_minpoly_splits (IsAlgClosed.splits _) (constants K k Ω)
  obtain ⟨b, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) a).2 fun σ => by
    obtain ⟨e, he, hy⟩ := h σ
    refine (constants K k Ω).injective (.trans ?_ (ha ▸ apply_eq_of_mem_functionField he hy x x.2))
    simpa [constants] using (he (C a)).symm
  exact mem_bot.2 ⟨b, Subtype.ext (by simpa using ha)⟩

variable [Algebra (RatFunc k) Ω] [IsScalarTower k[X] (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω]

omit [IsAlgClosed k] in
variable (K k y) in
theorem trdeg_functionField :
    Algebra.trdeg K (functionField K k y) = 1 ∧ Algebra.IsAlgebraic (functionField K k y) Ω := by
  have : FaithfulSMul k[X] Ω := (faithfulSMul_iff_algebraMap_injective ..).2 Markings.algebraMap_injective
  have : Algebra.IsAlgebraic k[X] Ω := (IsFractionRing.comap_isAlgebraic_iff (K := RatFunc k)).2 inferInstance
  have sum := (trdeg_add_eq K (functionField K k y) (A := Ω)).trans (trdeg_add_eq K k[X]).symm
  rw [← trdeg_add_eq K k (A := k[X]), trdeg_eq_zero (A := k), trdeg_eq_zero (R := k[X]),
    Polynomial.trdeg_of_isDomain, zero_add, add_zero] at sum
  have positive : Algebra.trdeg K (functionField K k y) ≠ 0 :=
    trdeg_ne_zero_iff.2 ⟨⟨algebraMap k[X] Ω X, subset_adjoin _ _ (.inl rfl)⟩, fun h => transcendental_X k <|
      ((isAlgebraic_algebraMap_iff Markings.algebraMap_injective).1 (isAlgebraic_iff.1 h)).tower_top k⟩
  have one := le_antisymm (le_self_add.trans sum.le) (Cardinal.one_le_iff_ne_zero.2 positive)
  rw [one, add_comm] at sum
  exact ⟨one, trdeg_eq_zero_iff.1 (Cardinal.add_one_inj.1 (sum.trans (zero_add 1).symm))⟩

variable [IsAlgClosed Ω]

noncomputable abbrev curve (h : algebraicClosure K (functionField K k y) = ⊥) : AnabelianReciprocityLaw.FieldCurve K where
  Ω := Ω
  F := functionField K k y
  fg := fg_adjoin_of_finite (Set.toFinite _)
  trdeg := (trdeg_functionField K k y).1
  constants := h
  algebraic := (trdeg_functionField K k y).2
  cusps := ∅
  finite := Set.finite_empty

variable (h : algebraicClosure K (functionField K k y) = ⊥)

omit [IsAlgClosed k] in
theorem isProjection : IsProjection (Y := curve h) (constants K k Ω) := ⟨fun _ => rfl, subset_adjoin _ _ (.inl rfl)⟩

theorem mem_range_toLine (γ : Ω ≃ₐ[RatFunc k] Ω) : γ ∈ (isProjection h).toLine.range ↔ γ y = y := by
  refine ⟨fun ⟨s, hs⟩ => hs ▸ s.1.commutes ⟨y, subset_adjoin _ _ (.inr rfl)⟩, fun hy => ?_⟩
  have fixed := apply_eq_of_mem_functionField (σ := (1 : k ≃ₐ[K] k)) (e := γ.toRingEquiv)
    (fun p => (apply_algebraMap γ p).trans (congrArg _ Polynomial.map_id.symm)) hy
  exact ⟨⟨.ofRingEquiv (f := γ.toRingEquiv) fun x => fixed x x.2, ((curve h).mem_geometric _).2 <|
    (forall_isAlgebraic (Y := curve h) (constants K k Ω)).2 fun a => apply_algebraMap γ (C a)⟩, rfl⟩

end Hyperelliptic

open Hyperelliptic in
theorem hyperellipticStep_of (models : ModelsExist) : HyperellipticStep := by
  intro K _ _ g S μ _ hS hμ
  obtain ⟨y, ε, hy, hε, fixed⟩ := exists_character (odd_two_mul_add_one g) ((algebraMap K _).injective.comp hS) hμ
  obtain ⟨δ, hδ⟩ := hμ.surjective (η (c 0))
  have involution : δ y = -y := (apply_eq_or_eq_neg hy δ).resolve_left (by rw [fixed, hδ, hε]; decide)
  have h := algebraicClosure_functionField (K := K) (k := AlgebraicClosure K) (y := y) fun σ => by
    obtain ⟨e, he⟩ := Line.exists_semilinear_equiv (LineField K) σ.toRingEquiv
    exact (semilinear_apply hy he).elim (⟨e, he, ·⟩) fun h => ⟨δ.toRingEquiv.trans e,
      fun p => (congrArg e (apply_algebraMap δ p)).trans (he p), by simp [involution, h]⟩
  obtain ⟨Y, M, hM⟩ := models K (curve h)
  obtain ⟨N, q, cover, action⟩ := DoubleCover.exists_isDoubleCover M hM (isProjection h) rfl hμ hε
    fun γ => (mem_range_toLine h γ).trans (fixed γ)
  refine ⟨Y, M, N, q, by rw [hM], cover, fun σ e β he =>
    action _ _ _ (he.mul he) (apply_eq_of_mem_functionField (σ := σ * σ) (he.mul he).semilinear ?_)⟩
  change e (e y) = y
  obtain h | h := semilinear_apply hy he.semilinear <;> simp [h]

end MainClauses.AnabelianReciprocity.Tower.Example
