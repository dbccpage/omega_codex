import Gln.AnabelianGeometry.ReciprocityLaw.FunctionField

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Layers.Places
open Polynomial
open scoped Pointwise

variable {F Ω : Type} [Field F] [Field Ω]

theorem valuation_lt_one_iff (V : ValuationSubring Ω) (x : Ω) :
    V.valuation x < 1 ↔ x = 0 ∨ x⁻¹ ∉ V :=
  V.mem_nonunits_iff.symm.trans V.mem_nonunits_iff_or

theorem valuation_mul_lt_one {V : ValuationSubring Ω} {x y : Ω} (hx : V.valuation x < 1)
    (hy : y ∈ V) : V.valuation (x * y) < 1 := by
  rw [map_mul]
  exact mul_lt_one_of_lt_of_le hx ((V.valuation_le_one_iff y).2 hy)

theorem valuation_comap_lt_one_iff (V : ValuationSubring Ω) (f : F →+* Ω) (x : F) :
    (V.comap f).valuation x < 1 ↔ V.valuation (f x) < 1 := by
  simp [valuation_lt_one_iff]

theorem exists_comap_eq (f : F →+* Ω) (v : ValuationSubring F) :
    ∃ V : ValuationSubring Ω, V.comap f = v := by
  obtain ⟨V, h, hV⟩ := IsLocalRing.exists_factor_valuationRing (f.comp v.subtype)
  refine ⟨V, le_antisymm (fun x hx => (v.mem_or_inv_mem x).elim id fun hi => ?_)
    fun x hx => h ⟨x, hx⟩⟩
  obtain rfl | h0 := eq_or_ne x 0
  · exact v.zero_mem
  have h1 : f x⁻¹ * f x = 1 := by simp [h0]
  obtain ⟨y, hy⟩ :=
    (hV.1 ⟨x⁻¹, hi⟩ (isUnit_iff_exists_inv.2 ⟨⟨f x, hx⟩, Subtype.ext h1⟩)).exists_right_inv
  have : x = y := (inv_mul_eq_one₀ h0).1 (congrArg Subtype.val hy)
  exact this ▸ y.2

variable [Algebra F Ω]

theorem mem_of_isAlgebraic {V : ValuationSubring Ω} (h : ∀ c, algebraMap F Ω c ∈ V) {x : Ω}
    (hx : IsAlgebraic F x) : x ∈ V := by
  obtain ⟨p, hp, hx⟩ := hx.isIntegral
  have : IsIntegral V x :=
    ⟨p.map ((algebraMap F Ω).codRestrict V h), hp.map _, by rw [eval₂_map]; exact hx⟩
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 this
  exact y.2

theorem exists_notMem {t : Ω} (ht : Transcendental F t) (S : Finset (ValuationSubring Ω)) :
    ∃ V ∉ S, V ≠ ⊤ ∧ ∀ c, algebraMap F Ω c ∈ V := by
  have h (V : ValuationSubring Ω) : ∃ p : F[X], p ≠ 0 ∧ ∀ q : F[X], q ≠ 0 →
      V.valuation (aeval t q) < 1 → V.valuation (aeval t p) < 1 := by
    by_cases h : ∃ p : F[X], p ≠ 0 ∧ V.valuation (aeval t p) < 1
    · exact h.imp fun p hp => ⟨hp.1, fun _ _ _ => hp.2⟩
    · exact ⟨1, one_ne_zero, fun q h0 hq => (h ⟨q, h0, hq⟩).elim⟩
  choose p hp0 hp using h
  set P : F[X] := (∏ V ∈ S, p V) * X + C 1 with hP
  have hd : 0 < P.natDegree := by
    rw [hP, natDegree_add_C, natDegree_mul_X (Finset.prod_ne_zero_iff.2 fun V _ => hp0 V)]
    exact Nat.succ_pos _
  have hP0 := ne_zero_of_natDegree_gt hd
  obtain ⟨V, hV, hm⟩ := Ideal.image_subset_nonunits_valuationSubring
    (A := (aeval (R := F) t).toRingHom.range) (Ideal.span {⟨aeval t P, P, rfl⟩}) (by
      rw [Ne, Ideal.span_singleton_eq_top, isUnit_iff_exists_inv]
      rintro ⟨⟨_, q, rfl⟩, hq⟩
      refine not_isUnit_of_natDegree_pos P hd
        (isUnit_iff_exists_inv.2 ⟨q, transcendental_iff_injective.1 ht ?_⟩)
      rw [map_mul, map_one]
      exact congrArg Subtype.val hq)
  have hm : V.valuation (aeval t P) < 1 := hm ⟨_, Ideal.mem_span_singleton_self _, rfl⟩
  refine ⟨V, fun hS => ?_, ?_, fun c => hV ⟨C c, aeval_C _ _⟩⟩
  · obtain ⟨q, hq⟩ := (Finset.dvd_prod_of_mem p hS).mul_right X
    have := V.valuation.map_sub_lt hm
      (valuation_mul_lt_one (y := aeval t q) (hp V P hP0 hm) (hV ⟨q, rfl⟩))
    simp [hP, hq] at this
  · rintro rfl
    exact ((valuation_lt_one_iff _ _).1 hm).elim (fun h => ht ⟨P, hP0, h⟩) fun h => h trivial

theorem mem_smul_iff (s : Ω ≃ₐ[F] Ω) (V : ValuationSubring Ω) (x : Ω) :
    x ∈ s • V ↔ s.symm x ∈ V := ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem

theorem valuation_smul_lt_one_iff (s : Ω ≃ₐ[F] Ω) (V : ValuationSubring Ω) (x : Ω) :
    (s • V).valuation x < 1 ↔ V.valuation (s.symm x) < 1 := by
  simp [valuation_lt_one_iff, mem_smul_iff]

theorem comap_smul_eq (s : Ω ≃ₐ[F] Ω) (V : ValuationSubring Ω) :
    (s • V).comap (algebraMap F Ω) = V.comap (algebraMap F Ω) := by
  ext x
  simp [mem_smul_iff]

variable (Ω) in
def integers (v : ValuationSubring F) : Subring Ω :=
  ⨅ (V : ValuationSubring Ω) (_ : V.comap (algebraMap F Ω) = v), V.toSubring

theorem mem_integers {v : ValuationSubring F} {x : Ω} :
    x ∈ integers Ω v ↔ ∀ V : ValuationSubring Ω, V.comap (algebraMap F Ω) = v → x ∈ V := by
  simp [integers, Subring.mem_iInf]

variable [Algebra.IsAlgebraic F Ω]

theorem isLocallyConstant_apply (x : Ω) : IsLocallyConstant fun s : Ω ≃ₐ[F] Ω => s x := by
  let _ : TopologicalSpace Ω := ⊥
  have : DiscreteTopology Ω := ⟨rfl⟩
  have : ContinuousSMul (Ω ≃ₐ[F] Ω) Ω :=
    continuousSMul_iff_stabilizer_isOpen.2 fun x => stabilizer_isOpen_of_isIntegral x
  exact (IsLocallyConstant.iff_continuous _).2
    (show Continuous fun s : Ω ≃ₐ[F] Ω => s • x from continuous_id.smul continuous_const)

theorem isClosed_setOf_forall_apply (P : Ω → Ω → Prop) :
    IsClosed {s : Ω ≃ₐ[F] Ω | ∀ x, P x (s x)} := by
  convert isClosed_iInter fun x =>
    (isLocallyConstant_apply (F := F) x {y | ¬P x y}).isClosed_compl using 1
  ext
  simp

theorem exists_denominator (v : ValuationSubring F) {V : ValuationSubring Ω} {x : Ω} (hx : x ∈ V) :
    ∃ b ∈ integers Ω v, b * x ∈ integers Ω v ∧ ¬V.valuation b < 1 := by
  by_contra! H
  have split (p : F[X]) : aeval x p = aeval x p.divX * x + algebraMap F Ω (p.coeff 0) := by
    simpa using congrArg (aeval x) p.divX_mul_X_add.symm
  have step (p : F[X]) (hp : ∀ i, p.coeff i ∈ v) (h : aeval x p ∈ integers Ω v) :
      aeval x p.divX ∈ integers Ω v ∧ V.valuation (aeval x p.divX) < 1 := by
    have h1 : aeval x p.divX * x ∈ integers Ω v := by
      rw [eq_sub_of_add_eq (split p).symm]
      exact sub_mem h (mem_integers.2 fun U hU => hU.ge (hp 0))
    have h2 : aeval x p.divX ∈ integers Ω v := mem_integers.2 fun U hU => by
      by_cases hx : x ∈ U
      · rw [aeval_def, eval₂_eq_sum_range]
        exact sum_mem fun i _ => mul_mem (hU.ge (coeff_divX (p := p) ▸ hp _)) (pow_mem hx _)
      · have h0 : x ≠ 0 := fun h => hx (h ▸ U.zero_mem)
        simpa [h0] using mul_mem (mem_integers.1 h1 U hU) ((U.mem_or_inv_mem x).resolve_left hx)
    exact ⟨h2, H _ h2 h1⟩
  have key (n : ℕ) (p : F[X]) (hp : ∀ i, p.coeff i ∈ v)
      (h : aeval x p ∈ integers Ω v ∧ V.valuation (aeval x p) < 1) :
      V.valuation (algebraMap F Ω (p.coeff n)) < 1 := by
    induction n generalizing p with
    | zero =>
      rw [eq_sub_of_add_eq' (split p).symm]
      exact V.valuation.map_sub_lt h.2 (valuation_mul_lt_one (step p hp h.1).2 hx)
    | succ n ih => simpa [coeff_divX] using ih p.divX (by simp [coeff_divX, hp]) (step p hp h.1)
  obtain ⟨p, h0, hp⟩ := Algebra.IsAlgebraic.isAlgebraic (R := F) x
  obtain ⟨n, hn, hmax⟩ := p.support.exists_max_image (fun i => v.valuation (p.coeff i))
    (support_nonempty.2 h0)
  have := key n (C (p.coeff n)⁻¹ * p) (fun i => by
    by_cases hi : p.coeff i = 0
    · simp [hi]
    · rw [coeff_C_mul, ← v.valuation_le_one_iff, map_mul, map_inv₀]
      exact inv_mul_le_one_of_le₀ (hmax i (mem_support_iff.2 hi)) zero_le) (by simp [hp])
  simp [mem_support_iff.1 hn] at this

theorem le_of_centre {v : ValuationSubring F} {V W : ValuationSubring Ω}
    (hW : W.comap (algebraMap F Ω) = v)
    (h : ∀ b ∈ integers Ω v, W.valuation b < 1 → V.valuation b < 1) : V ≤ W := fun x hx => by
  obtain ⟨b, hb, hbx, hu⟩ := exists_denominator v hx
  have := mt (h b hb) hu
  rw [valuation_lt_one_iff, not_or, not_not] at this
  simpa [this.1] using mul_mem this.2 (mem_integers.1 hbx W hW)

theorem exists_smul_eq_of_comap_eq [IsGalois F Ω] {v : ValuationSubring F}
    {V W : ValuationSubring Ω} (hV : V.comap (algebraMap F Ω) = v)
    (hW : W.comap (algebraMap F Ω) = v) : ∃ s : Ω ≃ₐ[F] Ω, s • V = W := by
  let B := integers Ω v
  have : IsInvariantSubring (Ω ≃ₐ[F] Ω) B := ⟨fun s x hx => mem_integers.2 fun U hU =>
    (mem_smul_iff s.symm U x).1 (mem_integers.1 hx _ ((comap_smul_eq _ _).trans hU))⟩
  let _ : TopologicalSpace B := ⊥
  have : DiscreteTopology B := ⟨rfl⟩
  have : ContinuousSMul (Ω ≃ₐ[F] Ω) B := continuousSMul_iff_stabilizer_isOpen.2 fun x =>
    Subgroup.isOpen_mono (fun s hs => Subtype.ext hs) (stabilizer_isOpen_of_isIntegral (x : Ω))
  let A := FixedPoints.subring B (Ω ≃ₐ[F] Ω)
  have : SMulCommClass (Ω ≃ₐ[F] Ω) A B :=
    ⟨fun s a b => (smul_mul' s (a : B) b).trans (congrArg (· * s • b) (a.2 s))⟩
  have : Algebra.IsInvariant A B (Ω ≃ₐ[F] Ω) := ⟨fun b hb => ⟨⟨b, hb⟩, rfl⟩⟩
  have centre (U : ValuationSubring Ω) (hU : U.comap (algebraMap F Ω) = v) :
      ∃ P : Ideal B, P.IsPrime ∧ ∀ b, b ∈ P ↔ U.valuation b < 1 :=
    ⟨(IsLocalRing.maximalIdeal U).comap (B.subtype.codRestrict U fun b => mem_integers.1 b.2 U hU),
      inferInstance, fun b => U.valuation_lt_one_iff _⟩
  obtain ⟨P, _, hP⟩ := centre V hV
  obtain ⟨Q, _, hQ⟩ := centre W hW
  obtain ⟨s, hs⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := A)
    (G := Ω ≃ₐ[F] Ω) P Q (by
      ext a
      obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) ((a : B) : Ω)).2
        fun s => congrArg Subtype.val (a.2 s)
      change (a : B) ∈ P ↔ (a : B) ∈ Q
      rw [hP, hQ, ← hy, ← valuation_comap_lt_one_iff, ← valuation_comap_lt_one_iff, hV, hW])
  have h (b : B) : W.valuation b < 1 ↔ (s • V).valuation b < 1 := by
    rw [← hQ, hs, Ideal.mem_pointwise_smul_iff_inv_smul_mem, hP, valuation_smul_lt_one_iff]
    rfl
  have hV' := (comap_smul_eq s V).trans hV
  exact ⟨s, (le_of_centre hW fun b hb => (h ⟨b, hb⟩).1).antisymm
    (le_of_centre hV' fun b hb => (h ⟨b, hb⟩).2)⟩

theorem exists_lift_of_algebraicClosure_eq_bot {k κ : Type} [Field k] [Field κ] [Algebra k κ]
    [IsGalois k κ] [Algebra k F] [Algebra k Ω] [IsScalarTower k F Ω] [IsGalois F Ω]
    (h : algebraicClosure k F = ⊥) (θ : κ →ₐ[k] Ω) (σ : κ ≃ₐ[k] κ) :
    ∃ s : Ω ≃ₐ[F] Ω, ∀ y, θ (σ y) = s (θ y) := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : (Ω ≃ₐ[F] Ω) →* κ ≃ₐ[k] κ, ∀ s y, θ (ρ s y) = s (θ y) := by
    let _ := θ.toRingHom.toAlgebra
    have : IsScalarTower k κ Ω := .of_algHom θ
    exact ⟨(AlgEquiv.restrictNormalHom κ).comp (MulSemiringAction.toAlgAut _ k Ω),
      fun s y => AlgEquiv.restrictNormal_commutes _ κ y⟩
  have hc : Continuous ρ := continuous_of_continuousAt_one _ fun U hU => by
    rw [map_one, krullTopology_mem_nhds_one_iff] at hU
    obtain ⟨E, _, hE⟩ := hU
    obtain ⟨α, hα⟩ := Field.exists_primitive_element k E
    refine Filter.mem_of_superset (f := nhds (1 : Ω ≃ₐ[F] Ω))
      ((stabilizer_isOpen_of_isIntegral (θ α)).mem_nhds rfl) fun s hs => hE fun x => ?_
    have : (ρ s).toAlgHom.comp E.val = E.val :=
      AlgHom.ext_of_adjoin_eq_top
        (Algebra.adjoin_eq_top_of_primitive_element (Algebra.IsAlgebraic.isAlgebraic α) hα)
        (by rintro _ rfl; exact θ.injective ((hρ _ _).trans hs))
    exact AlgHom.congr_fun this x
  suffices σ ∈ ρ.range by
    obtain ⟨s, rfl⟩ := this
    exact ⟨s, hρ s⟩
  refine (InfiniteGalois.fixingSubgroup_fixedField ⟨ρ.range, (isCompact_range hc).isClosed⟩).le ?_
  rintro ⟨x, hx⟩
  obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) (θ x)).2
    fun s => (hρ s x).symm.trans (congrArg θ (hx ⟨ρ s, s, rfl⟩))
  have : y ∈ algebraicClosure k F := by
    rw [mem_algebraicClosure_iff, ← isAlgebraic_algebraMap_iff (algebraMap F Ω).injective, hy]
    exact (Algebra.IsAlgebraic.isAlgebraic x).algHom θ
  obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.1 (h ▸ this)
  rw [← IsScalarTower.algebraMap_apply, ← θ.commutes] at hy
  obtain rfl := θ.injective hy
  exact σ.commutes c

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Layers.Places

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.FieldCurve
open Layers.Places
open scoped Pointwise

variable {k : Type} [Field k] (C : FieldCurve k) {V W : ValuationSubring C.Ω}

instance isAlgClosure : IsAlgClosure C.F C.Ω := ⟨inferInstance, inferInstance⟩

theorem mem_geometric (s : C.Ω ≃ₐ[C.F] C.Ω) :
    s ∈ C.geometric ↔ ∀ x, IsAlgebraic k x → s x = x := mem_fixingSubgroup_iff _

private theorem isAlgebraic_apply (s : C.Ω ≃ₐ[C.F] C.Ω) {x : C.Ω} (hx : IsAlgebraic k x) :
    IsAlgebraic k (s x) := hx.algHom (s.toAlgHom.restrictScalars k)

instance normal_geometric : C.geometric.Normal where
  conj_mem t ht s := (C.mem_geometric _).2 fun x hx =>
    (congrArg s ((C.mem_geometric t).1 ht _ (C.isAlgebraic_apply s⁻¹ hx))).trans
      (s.apply_symm_apply x)

theorem isClosed_geometric : IsClosed (C.geometric : Set (C.Ω ≃ₐ[C.F] C.Ω)) := by
  convert isClosed_setOf_forall_apply (F := C.F) fun x y : C.Ω => IsAlgebraic k x → y = x using 1
  exact Set.ext C.mem_geometric

private theorem apply_mem_iff {s} (hs : s ∈ C.inertia V) (x : C.Ω) : s x ∈ V ↔ x ∈ V := by
  refine ⟨fun h => by_contra fun hx => ?_, fun h => by
    simpa using add_mem (V.mem_of_valuation_le_one _ (hs x h).le) h⟩
  have h1 : V.valuation x⁻¹ < 1 := (valuation_lt_one_iff _ _).2 (.inr (by rwa [inv_inv]))
  have h2 := V.valuation.map_add_lt (hs _ (V.mem_of_valuation_le_one _ h1.le)) h1
  rw [sub_add_cancel, valuation_lt_one_iff] at h2
  obtain rfl : x = 0 := by simpa [h] using h2
  exact hx V.zero_mem

def inertiaGroup (V : ValuationSubring C.Ω) : Subgroup (C.Ω ≃ₐ[C.F] C.Ω) where
  carrier := C.inertia V
  one_mem' x _ := by simp
  mul_mem' hs ht x hx := by
    simpa using V.valuation.map_add_lt (hs _ ((C.apply_mem_iff ht x).2 hx)) (ht x hx)
  inv_mem' {s} hs x hx := by
    rw [Valuation.map_sub_swap]
    simpa using hs (s⁻¹ x) ((C.apply_mem_iff hs _).1 (by simpa using hx))

theorem isClosed_inertia (V : ValuationSubring C.Ω) : IsClosed (C.inertia V) :=
  isClosed_setOf_forall_apply fun x y => x ∈ V → V.valuation (y - x) < 1

theorem smul_eq_of_mem_inertia {s} (hs : s ∈ C.inertia V) : s • V = V := by
  ext x
  rw [mem_smul_iff, ← C.apply_mem_iff hs, s.apply_symm_apply]

theorem inertia_subset_geometric (hV : V ∈ C.places) : C.inertia V ⊆ C.geometric := fun s hs =>
  (C.mem_geometric s).2 fun x hx => sub_eq_zero.1 <|
    ((valuation_lt_one_iff _ _).1 (hs x (hV.2 x hx))).resolve_right
      (not_not.2 (hV.2 _ ((C.isAlgebraic_apply s hx).sub hx).inv))

theorem smul_mem_places (hV : V ∈ C.places) (s : C.Ω ≃ₐ[C.F] C.Ω) : s • V ∈ C.places := by
  refine ⟨fun h => hV.1 (top_unique fun x _ => ?_),
    fun x hx => (mem_smul_iff _ _ _).2 (hV.2 _ (C.isAlgebraic_apply _ hx))⟩
  simpa using (mem_smul_iff s V (s x)).1 (h.ge trivial)

theorem comap_smul (V : ValuationSubring C.Ω) (s : C.Ω ≃ₐ[C.F] C.Ω) :
    (s • V).comap (algebraMap C.F C.Ω) = V.comap (algebraMap C.F C.Ω) := comap_smul_eq s V

theorem mem_inertia_smul (s t : C.Ω ≃ₐ[C.F] C.Ω) :
    t ∈ C.inertia (s • V) ↔ s⁻¹ * t * s ∈ C.inertia V := by
  refine s.surjective.forall.trans (forall_congr' fun x => ?_)
  rw [mem_smul_iff, valuation_smul_lt_one_iff, map_sub, s.symm_apply_apply]
  rfl

instance normal_kernel : C.kernel.Normal := by
  refine @Subgroup.is_normal_topologicalClosure _ _ _ _ _ ⟨fun t ht s => ?_⟩
  change t ∈ Subgroup.comap (MulAut.conj s).toMonoidHom (Subgroup.closure _)
  refine (Subgroup.closure_le _).2 ?_ ht
  rintro t ⟨V, hV, hc, ht⟩
  exact Subgroup.subset_closure ⟨s • V, C.smul_mem_places hV s, by rwa [comap_smul],
    by simpa [mem_inertia_smul, mul_assoc] using ht⟩

theorem kernel_le_geometric : C.kernel ≤ C.geometric :=
  Subgroup.topologicalClosure_minimal _
    ((Subgroup.closure_le _).2 fun _ ⟨_, hV, _, hs⟩ => C.inertia_subset_geometric hV hs)
    C.isClosed_geometric

theorem exists_place_over (v : ValuationSubring C.F) (hv : v ≠ ⊤)
    (hk : ∀ c : k, algebraMap k C.F c ∈ v) : ∃ V ∈ C.places, V.comap (algebraMap C.F C.Ω) = v := by
  obtain ⟨V, rfl⟩ := exists_comap_eq (algebraMap C.F C.Ω) v
  exact ⟨V, ⟨fun h => hv (top_unique fun _ _ => h.ge trivial),
    fun _ => mem_of_isAlgebraic (V := V) hk⟩, rfl⟩

theorem exists_place_notMem {S : Set (ValuationSubring C.F)} (hS : S.Finite) :
    ∃ V ∈ C.places, V.comap (algebraMap C.F C.Ω) ∉ S := by
  obtain ⟨t, ht⟩ : Algebra.Transcendental k C.F := trdeg_ne_zero_iff.1 (C.trdeg ▸ one_ne_zero)
  obtain ⟨v, hvS, hv, hk⟩ := exists_notMem ht hS.toFinset
  obtain ⟨V, hV, rfl⟩ := C.exists_place_over v hv hk
  exact ⟨V, hV, by simpa using hvS⟩

variable [CharZero k]

instance isGalois : IsGalois C.F C.Ω :=
  have : CharZero C.F := charZero_of_injective_algebraMap (algebraMap k C.F).injective
  {}

theorem exists_smul_eq (h : V.comap (algebraMap C.F C.Ω) = W.comap (algebraMap C.F C.Ω)) :
    ∃ s : C.Ω ≃ₐ[C.F] C.Ω, s • V = W := exists_smul_eq_of_comap_eq h rfl

theorem exists_lift {κ : Type} [Field κ] [Algebra k κ] [IsAlgClosure k κ] (θ : κ →ₐ[k] C.Ω)
    (σ : κ ≃ₐ[k] κ) : ∃ s : C.Ω ≃ₐ[C.F] C.Ω, ∀ y, θ (σ y) = s (θ y) :=
  exists_lift_of_algebraicClosure_eq_bot C.constants θ σ

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.FieldCurve
