import Gln.AnabelianGeometry.PadicSection.Basic.Galois

set_option autoImplicit false

noncomputable section
open SectionsAndComplements.FunctionField₂
open scoped Pointwise IntermediateField

namespace MainClauses.AnabelianReciprocity.PadicSection.Basic
variable {k E : Type} [Field k] [Field E] [Algebra k E]

theorem exists_valuation_aeval_eq {P : Polynomial k} (hP : P ≠ 0) (t : E) :
    ∃ n : ℕ, ∀ w : ValuationSubring E, IsPlace k w → t ∈ w.nonunits →
      w.valuation (Polynomial.aeval t P) = w.valuation t ^ n := by
  obtain ⟨Q, e, hQ⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP 0
  generalize P.rootMultiplicity 0 = n at e
  rw [map_zero, sub_zero] at e hQ
  refine ⟨n, fun w hw ht => ?_⟩
  have hc : w.valuation (algebraMap k E (Q.coeff 0)) = 1 := (w.valuation_eq_one_iff _).1
    ((Ne.isUnit (mt Polynomial.X_dvd_iff.2 hQ)).map ((algebraMap k E).codRestrict w hw.mem))
  rw [e, ← Q.divX_mul_X_add]
  simp only [map_mul, map_pow, map_add, Polynomial.aeval_X, Polynomial.aeval_C]
  rw [w.valuation.map_add_eq_of_lt_right, hc, mul_one]
  rw [hc, map_mul]
  exact (mul_le_of_le_one_left'
    ((w.valuation_le_one_iff _).2 (hw.aeval_mem (w.nonunits_subset ht) _))).trans_lt ht

theorem mem_iff_of_mem_adjoin {v w : ValuationSubring E} {t f : E} (hv : IsPlace k v) (hw : IsPlace k w)
    (ht : t ≠ 0) (htv : t ∈ v.nonunits) (htw : t ∈ w.nonunits) (hf : f ∈ k⟮t⟯) : f ∈ v ↔ f ∈ w := by
  obtain ⟨P, Q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff k f).1 hf
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  rcases eq_or_ne Q 0 with rfl | hQ
  · simp
  obtain ⟨m, hm⟩ := exists_valuation_aeval_eq hP t
  obtain ⟨n, hn⟩ := exists_valuation_aeval_eq hQ t
  have key (w : ValuationSubring E) (hw : IsPlace k w) (h : t ∈ w.nonunits) :
      Polynomial.aeval t P / Polynomial.aeval t Q ∈ w ↔ n ≤ m := by
    have h0 := w.valuation.pos_iff.2 ht
    rw [← w.valuation_le_one_iff, map_div₀, hm w hw h, hn w hw h, div_le_one₀ (pow_pos h0 n),
      pow_le_pow_iff_right_of_lt_one₀ h0 h]
  rw [key v hv htv, key w hw htw]

variable (k) in
theorem exists_finset_restrictions [Normal k E] (G : Finset E) (A : Set (ValuationSubring E))
    (hA : ∀ v ∈ A, ∀ w ∈ A, ∀ a : k, algebraMap k E a ∈ v ↔ algebraMap k E a ∈ w) :
    ∃ T : Finset (ValuationSubring E), ↑T ⊆ A ∧
      ∀ w ∈ A, ∃ z ∈ T, ∀ f ∈ IntermediateField.adjoin k (G : Set E), f ∈ w ↔ f ∈ z := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · exact ⟨∅, by simp⟩
  let M := IntermediateField.adjoin k (G : Set E)
  have : FiniteDimensional k M :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have hfin : ((·.comap (algebraMap M E)) '' A).Finite := by
    refine (Set.finite_range fun φ : M →ₐ[k] E => v.comap φ.toRingHom).subset ?_
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨σ, hσ⟩ := exists_conj (hA w hw v hv)
    exact ⟨σ.toAlgHom.comp M.val, SetLike.ext fun f : M => hσ f⟩
  obtain ⟨T, hT, e⟩ := Finset.subset_set_image_iff.1 hfin.coe_toFinset.le
  refine ⟨T, hT, fun w hw => ?_⟩
  obtain ⟨z, hz, h⟩ := Finset.mem_image.1 (e.ge (hfin.mem_toFinset.2 ⟨w, hw, rfl⟩))
  exact ⟨z, hz, fun f hf => SetLike.ext_iff.1 h.symm ⟨f, hf⟩⟩

end MainClauses.AnabelianReciprocity.PadicSection.Basic

namespace MainClauses.AnabelianReciprocity.PadicSection.Curve

variable {p : ℕ} [Fact p.Prime] {X : Curve p} {Y Z K : X.Cover} {σ : X.Galois} {a f g : X.Ω}
  {u v w z : ValuationSubring X.Ω}

theorem isLocallyConstant_apply (f : X.Ω) : IsLocallyConstant fun σ : X.Galois => σ f := by
  refine IsLocallyConstant.iff_isOpen_fiber_apply.2 fun τ => ?_
  convert (stabilizer_isOpen_of_isIntegral (K := X.F) f).preimage (continuous_const_mul τ⁻¹) using 1
  exact Set.ext fun σ => τ.symm_apply_eq.symm

@[simp] theorem apply_mem_smul : σ f ∈ σ • v ↔ f ∈ v :=
  ValuationSubring.smul_mem_pointwise_smul_iff (g := σ) (x := f)

@[simp] theorem apply_mem_nonunits_smul : σ f ∈ (σ • v).nonunits ↔ f ∈ v.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or, ← map_inv₀,
    apply_mem_smul, map_eq_zero]

theorem smul_eq_iff_forall : σ • v = w ↔ ∀ f, σ f ∈ w ↔ f ∈ v := by
  refine ⟨fun h f => h ▸ apply_mem_smul, fun h => SetLike.ext fun f => ?_⟩
  obtain ⟨f, rfl⟩ := σ.surjective f
  rw [h, apply_mem_smul]

theorem valuation_smul_le_iff :
    (σ • v).valuation (σ f) ≤ (σ • v).valuation (σ g) ↔ v.valuation f ≤ v.valuation g := by
  simp only [ValuationSubring.valuation_le_iff, Subtype.exists, exists_prop]
  rw [σ.surjective.exists]
  simp only [apply_mem_smul, ← map_mul, σ.injective.eq_iff]

theorem valuation_smul_eq_iff :
    (σ • v).valuation (σ f) = (σ • v).valuation (σ g) ↔ v.valuation f = v.valuation g := by
  simp only [le_antisymm_iff, valuation_smul_le_iff]

theorem valuation_apply_of_smul_eq (h : σ • v = v) (f : X.Ω) : v.valuation (σ f) = v.valuation f := by
  suffices key : ∀ f, v.valuation f ≤ v.valuation (σ f) by
    rcases eq_or_ne f 0 with rfl | h0
    · simp
    refine le_antisymm ?_ (key f)
    have := key f⁻¹
    rwa [map_inv₀, map_inv₀, map_inv₀, inv_le_inv₀ (v.valuation.pos_iff.2 h0)
      (v.valuation.pos_iff.2 ((map_ne_zero σ).2 h0))] at this
  intro f
  by_contra hlt
  have hanti : StrictAnti fun n : ℕ => v.valuation ((σ ^ n) f) := by
    refine strictAnti_nat_of_succ_lt fun n => not_le.1 ?_
    have hn : σ ^ n • v = v := (MulAction.stabilizer X.Galois v).pow_mem h n
    rwa [← valuation_smul_le_iff (σ := σ ^ n), hn] at hlt
  exact Set.infinite_range_of_injective (f := fun n : ℕ => (σ ^ n) f)
    (Function.Injective.of_comp (f := v.valuation) hanti.injective)
    ((isLocallyConstant_apply f).range_finite.subset (Set.range_subset_iff.2 fun n => ⟨_, rfl⟩))

theorem isClosed_stabilizer (v : ValuationSubring X.Ω) :
    IsClosed (MulAction.stabilizer X.Galois v : Set X.Galois) := by
  have : (MulAction.stabilizer X.Galois v : Set X.Galois) = ⋂ f, {σ | σ f ∈ v ↔ f ∈ v} := by
    ext σ
    simp [smul_eq_iff_forall]
  exact this ▸ isClosed_iInter fun f => ⟨isLocallyConstant_apply f {g | g ∈ v ↔ f ∈ v}ᶜ⟩

theorem mem_fibre_self (Z : X.Cover) (v : ValuationSubring X.Ω) : v ∈ X.fibre Z v :=
  fun _ _ => Iff.rfl

theorem mem_fibre_comm : w ∈ X.fibre Z v ↔ v ∈ X.fibre Z w :=
  forall₂_congr fun _ _ => Iff.comm

theorem fibre_eq_of_mem (h : w ∈ X.fibre Z v) : X.fibre Z w = X.fibre Z v :=
  Set.ext fun _ => forall₂_congr fun f hf => by rw [h f hf]

theorem fibre_anti (h : Y ≤ Z) (v : ValuationSubring X.Ω) : X.fibre Z v ⊆ X.fibre Y v :=
  fun _ hw f hf => hw f (h hf)

theorem mem_fibre_iff_comap :
    w ∈ X.fibre Z v ↔ w.comap (algebraMap Z X.Ω) = v.comap (algebraMap Z X.Ω) :=
  ⟨fun h => SetLike.ext fun f : Z => h f f.2, fun h f hf => SetLike.ext_iff.1 h ⟨f, hf⟩⟩

theorem mem_fibre_iff_smul : w ∈ X.fibre Z v ↔ ∃ σ ∈ Z.fixingSubgroup, σ • v = w := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨σ, hσ⟩ := exists_conj (F := Z) (w := v) (w' := w) fun f => (h f f.2).symm
    exact ⟨σ.restrictScalars X.F, σ.commutes, smul_eq_iff_forall.2 hσ⟩
  · rintro ⟨σ, hσ, rfl⟩ f hf
    rw [← apply_mem_smul (σ := σ) (v := v), show σ f = f from hσ ⟨f, hf⟩]

theorem smul_mem_fibre (hσ : σ ∈ Z.fixingSubgroup) (v : ValuationSubring X.Ω) :
    σ • v ∈ X.fibre Z v :=
  mem_fibre_iff_smul.2 ⟨σ, hσ, rfl⟩

theorem mem_nonunits_of_mem_fibre (h : w ∈ X.fibre Z v) (hf : f ∈ Z) :
    f ∈ w.nonunits ↔ f ∈ v.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or, h _ (inv_mem hf)]

theorem exists_finset_fibre (Y Z : X.Cover) [FiniteDimensional X.F Z] (v : ValuationSubring X.Ω) :
    ∃ T : Finset (ValuationSubring X.Ω), X.fibre Y v = ⋃ w ∈ T, X.fibre (Z ⊔ Y) w := by
  obtain ⟨G, rfl⟩ : Z.FG := IntermediateField.essFiniteType_iff.1 inferInstance
  obtain ⟨T, hT, h⟩ := Basic.exists_finset_restrictions Y G (X.fibre Y v)
    fun u hu w hw f => (hu f f.2).trans (hw f f.2).symm
  refine ⟨T, subset_antisymm (fun w hw => ?_) (Set.iUnion₂_subset fun w hw =>
    fibre_eq_of_mem (hT hw) ▸ fibre_anti le_sup_right w)⟩
  obtain ⟨z, hz, h⟩ := h w hw
  rw [sup_comm, ← IntermediateField.restrictScalars_adjoin_eq_sup]
  exact Set.mem_iUnion₂.2 ⟨z, hz, h⟩

@[simp] theorem isPlace_smul_iff (σ : X.Galois) : IsPlace X.k (σ • w) ↔ IsPlace X.k w := by
  have key (σ : X.Galois) (w : ValuationSubring X.Ω) : IsPlace X.k w → IsPlace X.k (σ • w) :=
    Carries.isPlace (g := σ) fun _ => apply_mem_smul
  exact ⟨fun h => inv_smul_smul σ w ▸ key σ⁻¹ _ h, key σ w⟩

theorem isPlace_of_mem_fibre (hz : IsPlace X.k z) (h : w ∈ X.fibre Z z) : IsPlace X.k w := by
  obtain ⟨σ, -, rfl⟩ := mem_fibre_iff_smul.1 h
  exact (isPlace_smul_iff σ).2 hz

theorem isAlgebraic_of_forall_mem (h : ∀ w : ValuationSubring X.Ω, IsPlace X.k w → f ∈ w) :
    IsAlgebraic X.k f := by
  by_contra hf
  have : IsIntegrallyClosedIn (integralClosure X.k X.Ω).toSubring X.Ω :=
    inferInstanceAs (IsIntegrallyClosedIn (integralClosure X.k X.Ω) X.Ω)
  obtain ⟨w, hw, hfw⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
    (R := (integralClosure X.k X.Ω).toSubring) (x := f) fun h => hf (IsIntegral.isAlgebraic h)
  exact hfw (h w ⟨fun e => hfw (e ▸ trivial), fun c => hw ((integralClosure X.k X.Ω).algebraMap_mem c)⟩)

variable (X) in
theorem exists_isPlace : ∃ w : ValuationSubring X.Ω, IsPlace X.k w := by
  obtain ⟨t, ht, -⟩ := X.isCurve.finite
  by_contra h
  exact ht ((isAlgebraic_algebraMap_iff (algebraMap X.F X.Ω).injective).1
    (isAlgebraic_of_forall_mem fun w hw => (h ⟨w, hw⟩).elim))

theorem eq_zero_of_mem_nonunits (hw : IsPlace X.k w) (ha : IsAlgebraic X.k a) (h : a ∈ w.nonunits) :
    a = 0 :=
  (w.mem_nonunits_iff_or.1 h).resolve_right fun h => h (hw.mem_of_isAlgebraic ha.inv)

theorem valuation_eq_one_of_isAlgebraic (hw : IsPlace X.k w) (ha : IsAlgebraic X.k a) (h : a ≠ 0) :
    w.valuation a = 1 :=
  ((w.valuation_le_one_iff a).2 (hw.mem_of_isAlgebraic ha)).eq_of_not_lt
    fun h' => h (eq_zero_of_mem_nonunits hw ha (w.mem_nonunits_iff.2 h'))

theorem exists_value (hw : IsPlace X.k w) (hf : f ∈ w) :
    ∃ a, IsAlgebraic X.k a ∧ f - a ∈ w.nonunits :=
  let ι : AlgebraicClosure X.k →ₐ[X.k] X.Ω := IsAlgClosed.lift
  ⟨_, (Algebra.IsAlgebraic.isAlgebraic _).algHom ι, (red_eq_iff X.isCurve ι hw ⟨f, hf⟩ _).1 rfl⟩

theorem value_unique {a b : X.Ω} (hw : IsPlace X.k w) (ha : IsAlgebraic X.k a) (hb : IsAlgebraic X.k b)
    (h : f - a ∈ w.nonunits) (h' : f - b ∈ w.nonunits) : a = b :=
  sub_eq_zero.1 (eq_zero_of_mem_nonunits hw (ha.sub hb) (by simpa using sub_mem h' h))

theorem mem_fibre_sup_geometric_iff (hz : IsPlace X.k z) : w ∈ X.fibre (Z ⊔ X.geometric) z ↔
    w ∈ X.fibre Z z ∧ ∀ f ∈ Z, ∀ a, IsAlgebraic X.k a → f - a ∈ z.nonunits → f - a ∈ w.nonunits := by
  refine ⟨fun h => ⟨fibre_anti le_sup_left z h, fun f hf a ha => (mem_nonunits_of_mem_fibre h
    (sub_mem (le_sup_left (a := Z) hf)
      (le_sup_right (a := Z) (mem_geometric_of_isAlgebraic ha)))).2⟩, fun ⟨h, hval⟩ => ?_⟩
  have hw := isPlace_of_mem_fibre hz h
  obtain ⟨ι⟩ : Nonempty (AlgebraicClosure X.k →ₐ[X.k] X.Ω) := ⟨IsAlgClosed.lift⟩
  have hι (c) : IsAlgebraic X.k (ι c) := (Algebra.IsAlgebraic.isAlgebraic c).algHom ι
  obtain ⟨σ, hσ, hred⟩ := exists_conj_residue (F := Z) (w := z) (w' := w) (fun f => (h f f.2).symm)
    (red X.isCurve ι hz) (red X.isCurve ι hw) fun f hf => ((red_eq_iff X.isCurve ι hw _ _).2
      (hval f f.2 _ (hι _) ((red_eq_iff X.isCurve ι hz ⟨_, hf⟩ _).1 rfl))).symm
  refine mem_fibre_iff_smul.2 ⟨σ.restrictScalars X.F, mem_fixingSubgroup_sup.2
    ⟨σ.commutes, mem_fixingSubgroup_geometric.2 fun a ha => ?_⟩, smul_eq_iff_forall.2 hσ⟩
  have h₁ := eq_zero_of_mem_nonunits hz (ha.sub (hι _))
    ((red_eq_iff X.isCurve ι hz ⟨a, hz.mem_of_isAlgebraic ha⟩ _).1 rfl)
  have h₂ := eq_zero_of_mem_nonunits hw
    (((isAlgebraic_apply_iff (σ.restrictScalars X.F)).2 ha).sub (hι _))
    ((red_eq_iff X.isCurve ι hw _ _).1 (hred ⟨a, hz.mem_of_isAlgebraic ha⟩))
  exact sub_left_inj.1 (h₂.trans h₁.symm)

theorem smul_mem_fibre_sup_geometric_iff (hz : IsPlace X.k z) (hσ : σ ∈ Z.fixingSubgroup) :
    σ • z ∈ X.fibre (Z ⊔ X.geometric) z ↔
      ∀ f ∈ Z, ∀ a, IsAlgebraic X.k a → f - a ∈ z.nonunits → σ a = a := by
  rw [mem_fibre_sup_geometric_iff hz, and_iff_right (smul_mem_fibre hσ z)]
  refine forall₅_congr fun f hf a ha h => ?_
  rw [← apply_mem_nonunits_smul (σ := σ), map_sub, show σ f = f from hσ ⟨f, hf⟩] at h
  exact ⟨value_unique ((isPlace_smul_iff σ).2 hz) ((isAlgebraic_apply_iff σ).2 ha) ha h,
    fun e => e ▸ h⟩

theorem mem_fibre_of_forall_mem (hz : IsPlace X.k z) (hw : IsPlace X.k w)
    (h : ∀ f ∈ Z, f ∈ z → f ∈ w) : w ∈ X.fibre Z z := by
  refine fun f hf => ⟨fun hfw => by_contra fun hfz => ?_, h f hf⟩
  have hinv : f⁻¹ ∈ z.nonunits := z.mem_nonunits_iff_or.2 (.inr (by rwa [inv_inv]))
  have h0 : f ≠ 0 := fun e => hfz (e ▸ zero_mem z)
  obtain ⟨P, hP, hPw⟩ := exists_poly_mem_nonunits X.isCurve hw
    (h _ (inv_mem hf) (z.nonunits_subset hinv))
  obtain ⟨n, hn⟩ := Basic.exists_valuation_aeval_eq hP f⁻¹
  have hunit : z.valuation (f ^ n * Polynomial.aeval f⁻¹ P) = 1 := by
    rw [map_mul, hn z hz hinv, ← map_pow, ← map_mul, ← mul_pow, mul_inv_cancel₀ h0, one_pow, map_one]
  have hZ : Polynomial.aeval f⁻¹ P ∈ Z := by
    rw [← Polynomial.aeval_map_algebraMap X.F]
    exact Algebra.adjoin_le (S := Z.toSubalgebra) (Set.singleton_subset_iff.2 (Z.inv_mem hf))
      (Polynomial.aeval_mem_adjoin_singleton _ _)
  have hzero : f ^ n * Polynomial.aeval f⁻¹ P ∈ w.nonunits := by
    rw [w.mem_nonunits_iff, map_mul]
    exact (mul_le_of_le_one_left' ((w.valuation_le_one_iff _).2 (pow_mem hfw n))).trans_lt hPw
  refine (z.mem_nonunits_iff.1 (z.mem_nonunits_iff_or.2 ?_)).ne hunit
  exact (w.mem_nonunits_iff_or.1 hzero).imp_right (mt (h _ (inv_mem (mul_mem (pow_mem hf n) hZ))))

theorem inertial_iff (hw : IsPlace X.k w) :
    Inertial w σ ↔ σ • w = w ∧ σ ∈ X.geometric.fixingSubgroup := by
  refine ⟨fun h => ⟨smul_eq_iff_forall.2 h.1, le_universalCover_iff.1 X.geometric_le_universalCover w σ hw h⟩,
    fun ⟨h, hσ⟩ => ⟨smul_eq_iff_forall.1 h, fun f hf => ?_⟩⟩
  obtain ⟨a, ha, hfa⟩ := exists_value hw hf
  have := (apply_mem_nonunits_smul (σ := σ)).2 hfa
  rw [h, map_sub, mem_fixingSubgroup_geometric.1 hσ a ha] at this
  simpa using sub_mem this hfa

theorem inertial_conj (h : Inertial w σ) (τ : X.Galois) : Inertial (τ • w) (τ * σ * τ⁻¹) := by
  have e (f : X.Ω) : (τ * σ * τ⁻¹) (τ f) = τ (σ f) := by simp
  refine ⟨τ.surjective.forall.2 fun f => ?_, τ.surjective.forall.2 fun f hf => ?_⟩
  · rw [e, apply_mem_smul, apply_mem_smul, h.1]
  · rw [e, ← map_sub, apply_mem_nonunits_smul]
    exact h.2 f (apply_mem_smul.1 hf)

theorem isGaloisFixed_iff : X.IsGaloisFixed Z v ↔ ∀ σ ∈ Z.fixingSubgroup,
    ∃ δ ∈ Z.fixingSubgroup, δ • v = v ∧ ∀ a : X.Ω, IsAlgebraic X.k a → δ a = σ a := by
  refine forall₂_congr fun σ hσ => ?_
  rw [mem_fibre_comm, mem_fibre_iff_smul]
  simp only [mem_fixingSubgroup_sup, mem_fixingSubgroup_geometric]
  constructor
  · rintro ⟨τ, ⟨hτ, hc⟩, e⟩
    exact ⟨τ * σ, mul_mem hτ hσ, by rw [mul_smul, e], fun a ha => hc _ ((isAlgebraic_apply_iff σ).2 ha)⟩
  · rintro ⟨δ, hδ, e, hc⟩
    exact ⟨δ * σ⁻¹, ⟨mul_mem hδ (inv_mem hσ), fun a ha =>
      (hc _ ((isAlgebraic_apply_iff σ⁻¹).2 ha)).trans (σ.apply_symm_apply a)⟩,
      by rw [mul_smul, inv_smul_smul, e]⟩

theorem IsGaloisFixed.exists_smul_eq (h : X.IsGaloisFixed Z v)
    (hσ : σ ∈ (Z ⊓ X.geometric).fixingSubgroup) :
    ∃ δ ∈ Z.fixingSubgroup, δ • v = v ∧ ∀ a : X.Ω, IsAlgebraic X.k a → δ a = σ a := by
  obtain ⟨τ, hτ, hτσ⟩ := exists_fixing_eqOn_constants (mem_fixingSubgroup_inf_geometric.1 hσ)
  obtain ⟨δ, hδ, e, hδτ⟩ := isGaloisFixed_iff.1 h τ hτ
  exact ⟨δ, hδ, e, fun a ha => (hδτ a ha).trans (hτσ a ha)⟩

theorem IsGaloisFixed.fibre_eq (h : X.IsGaloisFixed Z v) :
    X.fibre (Z ⊔ X.geometric) v = X.fibre Z v := by
  refine (fibre_anti le_sup_left v).antisymm fun w hw => ?_
  obtain ⟨σ, hσ, rfl⟩ := mem_fibre_iff_smul.1 hw
  exact h σ hσ

theorem IsGaloisFixed.of_le (h : X.IsGaloisFixed Z v) (hY : Y ≤ Z) (hc : Z ⊓ X.geometric ≤ Y) :
    X.IsGaloisFixed Y v := by
  refine isGaloisFixed_iff.2 fun σ hσ => ?_
  obtain ⟨δ, hδ, h⟩ := h.exists_smul_eq (le_iff_fixingSubgroup_le.1 hc hσ)
  exact ⟨δ, le_iff_fixingSubgroup_le.1 hY hδ, h⟩

theorem IsGaloisFixed.of_mem_fibre (h : X.IsGaloisFixed Z v) (hw : w ∈ X.fibre Z v) :
    X.IsGaloisFixed Z w := by
  intro σ hσ
  rw [fibre_eq_of_mem (h.fibre_eq.ge hw), h.fibre_eq, ← fibre_eq_of_mem hw]
  exact smul_mem_fibre hσ w

theorem isRational_iff_isGaloisFixed : X.IsRational Z z ↔ IsPlace X.k z ∧ X.IsGaloisFixed Z z := by
  refine ⟨fun ⟨hz, h⟩ => ⟨hz, fun σ hσ => ?_⟩, fun ⟨hz, h⟩ => ⟨hz, fun f hf hfz => ?_⟩⟩
  · refine (smul_mem_fibre_sup_geometric_iff hz hσ).2 fun f hf a ha hfa => ?_
    obtain ⟨b, hbZ, hb, hfb⟩ := h f hf
      (by simpa using z.add_mem _ _ (z.nonunits_subset hfa) (hz.mem_of_isAlgebraic ha))
    exact hσ ⟨a, value_unique hz ha hb hfa hfb ▸ hbZ⟩
  · obtain ⟨a, ha, hfa⟩ := exists_value hz hfz
    exact ⟨a, mem_iff_forall_fixed.2 fun σ hσ =>
      (smul_mem_fibre_sup_geometric_iff hz hσ).1 (h σ hσ) f hf a ha hfa, ha, hfa⟩

theorem IsRational.isGaloisFixed (h : X.IsRational Z z) : X.IsGaloisFixed Z z :=
  (isRational_iff_isGaloisFixed.1 h).2

theorem IsRational.exists_smul_eq (h : X.IsRational Z z) (hσ : σ ∈ (Z ⊓ X.geometric).fixingSubgroup) :
    ∃ δ ∈ Z.fixingSubgroup, δ • z = z ∧ ∀ a : X.Ω, IsAlgebraic X.k a → δ a = σ a :=
  h.isGaloisFixed.exists_smul_eq hσ

theorem isRational_iff_stabilizer (hZ : Z ≤ X.universalCover) : X.IsRational Z z ↔
    X.IsRational (Z ⊓ X.geometric) z ∧
      ∀ δ ∈ (Z ⊓ X.geometric).fixingSubgroup, δ • z = z → δ ∈ Z.fixingSubgroup := by
  refine ⟨fun h => ⟨isRational_iff_isGaloisFixed.2 ⟨h.isPlace, h.isGaloisFixed.of_le inf_le_left le_rfl⟩,
    fun δ hδ e => ?_⟩, fun ⟨h, hfix⟩ =>
      isRational_iff_isGaloisFixed.2 ⟨h.isPlace, isGaloisFixed_iff.2 fun σ hσ => ?_⟩⟩
  · obtain ⟨τ, hτ, e', hc⟩ := h.exists_smul_eq (inv_mem hδ)
    refine (mul_mem_cancel_right hτ).1 (le_universalCover_iff.1 hZ z _ h.isPlace
      ((inertial_iff h.isPlace).2 ⟨by rw [mul_smul, e', e], mem_fixingSubgroup_geometric.2 ?_⟩))
    exact fun a ha => (congrArg δ (hc a ha)).trans (δ.apply_symm_apply a)
  · obtain ⟨δ, hδ, e, hc⟩ :=
      isGaloisFixed_iff.1 h.isGaloisFixed σ (le_iff_fixingSubgroup_le.1 inf_le_left hσ)
    exact ⟨δ, hfix δ hδ e, e, hc⟩

theorem IsRational.of_mem_fibre (h : X.IsRational Z z) (hw : w ∈ X.fibre Z z) : X.IsRational Z w :=
  isRational_iff_isGaloisFixed.2 ⟨isPlace_of_mem_fibre h.isPlace hw, h.isGaloisFixed.of_mem_fibre hw⟩

theorem exists_finset_poles (f : X.Ω) : ∃ T : Finset (ValuationSubring X.Ω), (∀ z ∈ T, IsPlace X.k z) ∧
    ∀ w : ValuationSubring X.Ω, IsPlace X.k w → f ∉ w → ∃ z ∈ T, w ∈ X.fibre X.geometric z := by
  classical
  by_cases hf : IsAlgebraic X.k f
  · exact ⟨∅, by simp, fun w hw h => (h (hw.mem_of_isAlgebraic hf)).elim⟩
  let L := X.constants⟮f⁻¹⟯
  have := X.isCurve.isAlgebraic_adjoin (x := f⁻¹) (mt IsAlgebraic.inv_iff.1 hf)
  have hle : X.k⟮f⁻¹⟯ ≤ L.restrictScalars X.k :=
    IntermediateField.adjoin_simple_le_iff.2 (IntermediateField.mem_adjoin_simple_self X.constants _)
  have : Algebra.IsAlgebraic L X.Ω := ⟨fun x =>
    IsAlgebraic.tower_top_of_subalgebra_le (A := X.k⟮f⁻¹⟯.toSubalgebra)
      (B := (L.restrictScalars X.k).toSubalgebra) hle (this.isAlgebraic x)⟩
  have : Normal L X.Ω := ⟨fun _ => IsAlgClosed.splits _⟩
  obtain ⟨G, hG⟩ : (⊤ : IntermediateField X.k X.F).FG := by
    obtain ⟨t, -, _⟩ := X.isCurve.finite
    have := IntermediateField.essFiniteType_iff.2
      (IntermediateField.fg_adjoin_of_finite (F := X.k) (Set.finite_singleton t))
    exact IntermediateField.fg_top_iff.2 (.comp X.k X.k⟮t⟯ X.F)
  have hplace {w : ValuationSubring X.Ω} (hw : IsPlace X.k w) : IsPlace X.constants w :=
    ⟨hw.ne, fun a => hw.mem_of_isAlgebraic (mem_algebraicClosure_iff.1 a.2)⟩
  have hzero {w : ValuationSubring X.Ω} (hw : f ∉ w) : f⁻¹ ∈ w.nonunits :=
    w.mem_nonunits_iff_or.2 (.inr (by rwa [inv_inv]))
  obtain ⟨T, hT, h⟩ := Basic.exists_finset_restrictions L (G.image (algebraMap X.F X.Ω))
    {w | IsPlace X.k w ∧ f ∉ w} fun v hv w hw g => Basic.mem_iff_of_mem_adjoin (hplace hv.1) (hplace hw.1)
      (inv_ne_zero fun e : f = 0 => hf (e ▸ isAlgebraic_zero)) (hzero hv.2) (hzero hw.2) g.2
  refine ⟨T, fun z hz => (hT hz).1, fun w hw hfw => ?_⟩
  obtain ⟨z, hz, h⟩ := h w ⟨hw, hfw⟩
  let M := IntermediateField.adjoin L (G.image (algebraMap X.F X.Ω) : Set X.Ω)
  have hM (a : X.Ω) (ha : IsAlgebraic X.k a) : a ∈ M :=
    M.algebraMap_mem ⟨a, L.algebraMap_mem ⟨a, mem_algebraicClosure_iff.2 ha⟩⟩
  refine ⟨z, hz, fun g hg =>
    h g (IntermediateField.adjoin_le_subfield X.F _ (K := M.toSubfield) ?_ hM hg)⟩
  rintro _ ⟨g, rfl⟩
  refine IntermediateField.adjoin_le_subfield X.k (G : Set X.F)
    (K := M.toSubfield.comap (algebraMap X.F X.Ω)) ?_ (fun g hg => ?_) (hG.ge IntermediateField.mem_top)
  · rintro _ ⟨c, rfl⟩
    exact hM _ (isAlgebraic_algebraMap c).algebraMap
  · exact IntermediateField.subset_adjoin L _ (Finset.mem_image_of_mem (algebraMap X.F X.Ω) hg)

theorem finite_image_fibre (Z : X.Cover) [FiniteDimensional X.F Z] (hz : IsPlace X.k z) :
    (X.fibre (Z ⊔ X.geometric) '' X.fibre ⊥ z).Finite := by
  obtain ⟨f, hf⟩ : ∃ f : X.F, algebraMap X.F X.Ω f ∉ z := by
    by_contra! h
    exact ((isPlace_comap_iff (F := X.F) z).2 hz).ne (top_unique fun f _ => h f)
  obtain ⟨T, -, hT⟩ := exists_finset_poles (algebraMap X.F X.Ω f)
  choose U hU using exists_finset_fibre X.geometric Z
  refine (T.finite_toSet.biUnion fun v _ => (U v).finite_toSet.image (X.fibre (Z ⊔ X.geometric))).subset ?_
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨v, hv, h⟩ := hT w (isPlace_of_mem_fibre hz hw) (mt (hw _ (algebraMap_mem _ f)).1 hf)
  obtain ⟨u, hu, h⟩ := Set.mem_iUnion₂.1 ((hU v).le h)
  exact Set.mem_iUnion₂.2 ⟨v, hv, u, hu, (fibre_eq_of_mem h).symm⟩

theorem exists_residue_cover (Z : X.Cover) [FiniteDimensional X.F Z] (hz : IsPlace X.k z) :
    ∃ K ≤ X.geometric, FiniteDimensional X.F K ∧ Z ⊓ X.geometric ≤ K ∧ X.IsRational (Z ⊔ K) z ∧
      ∀ σ ∈ Z.fixingSubgroup, σ ∈ K.fixingSubgroup ↔ σ • z ∈ X.fibre (Z ⊔ X.geometric) z := by
  let K : X.Cover := .adjoin X.F {a | IsAlgebraic X.k a ∧ ∃ f ∈ Z, f - a ∈ z.nonunits}
  have hK : K ≤ X.geometric := IntermediateField.adjoin.mono _ _ _ fun _ h => h.1
  have key (σ : X.Galois) (hσ : σ ∈ Z.fixingSubgroup) :
      σ ∈ K.fixingSubgroup ↔ σ • z ∈ X.fibre (Z ⊔ X.geometric) z := by
    rw [smul_mem_fibre_sup_geometric_iff hz hσ, mem_fixingSubgroup_adjoin]
    exact ⟨fun h f hf a ha e => h a ⟨ha, f, hf, e⟩, fun h a ⟨ha, f, hf, e⟩ => h f hf a ha e⟩
  refine ⟨K, hK, ?_, inf_geometric_le_iff.2 fun a haZ ha =>
    IntermediateField.subset_adjoin _ _ ⟨ha, a, haZ, by simp⟩,
    isRational_iff_isGaloisFixed.2 ⟨hz, fun σ hσ => ?_⟩, key⟩
  · have : Finite (Z.fixingSubgroup ⧸ K.fixingSubgroup.subgroupOf Z.fixingSubgroup) := by
      have := (finite_image_fibre Z hz).to_subtype
      refine Finite.of_injective (β := X.fibre (Z ⊔ X.geometric) '' X.fibre ⊥ z)
        (fun q => ⟨_, q.out.1 • z, fibre_anti bot_le z (smul_mem_fibre q.out.2 z), rfl⟩) fun q r e => ?_
      rw [← q.out_eq', ← r.out_eq']
      refine QuotientGroup.eq.2 ((key _ (q.out⁻¹ * r.out).2).2 fun f hf => ?_)
      have := (congrArg Subtype.val e).ge (mem_fibre_self _ _) _ (apply_mem_sup q.out.2 hf)
      rwa [apply_mem_smul, ← smul_inv_smul q.out.1 (r.out.1 • z), apply_mem_smul, ← mul_smul] at this
    refine Module.finite_of_finrank_pos (Nat.pos_of_ne_zero ?_)
    rw [IntermediateField.finrank_eq_fixingSubgroup_index, ← Subgroup.relIndex_top_right]
    refine Subgroup.relIndex_ne_zero_trans (K := Z.fixingSubgroup) Subgroup.index_ne_zero_of_finite ?_
    rw [Subgroup.relIndex_top_right, ← IntermediateField.finrank_eq_fixingSubgroup_index]
    exact Module.finrank_pos.ne'
  · rw [sup_assoc, sup_eq_right.2 hK]
    rw [mem_fixingSubgroup_sup] at hσ
    exact (key σ hσ.1).1 hσ.2

end MainClauses.AnabelianReciprocity.PadicSection.Curve
