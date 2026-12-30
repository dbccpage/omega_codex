import Gln.AnabelianGeometry.TeichmullerForms.Moduli.ConstantExtension
import Gln.AnabelianGeometry.ReciprocityLaw.Jacobians.Action

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Motives.Conorm
open ProPGrothendieck.FW IntermediateField WithZero Forms.Rigidity Forms.Moduli AnabelianReciprocityLaw.Jacobians.Action

variable {k K F E : Type} [Field k] [Field K] [Field F] [Field E] [Algebra k F] [Algebra K E]

theorem fn_iff : Fn k F ↔ IsFunctionField k F := by
  rw [isFunctionField_iff, Fn, fg_top_iff]

def toPlace : Pl k F ≃ Place k F where
  toFun V := ⟨V.1, V.2.2, V.2.1⟩
  invFun v := ⟨v.ring, v.algebraMap_mem, v.ne_top⟩

theorem adjoin_image_eq {j : k →+* K} {ε : F →+* E} (hε : ∀ c, ε (algebraMap k F c) = algebraMap K E (j c))
    {J : Set F} (hJ : adjoin k J = ⊤) : adjoin K (ε '' J) = adjoin K (Set.range ε) :=
  (adjoin.mono _ _ _ (Set.image_subset_range _ _)).antisymm <| adjoin_le_iff.2 <| Set.range_subset_iff.2 fun f =>
    adjoin_le_subfield k J (K := (adjoin K (ε '' J)).toSubfield.comap ε)
      (Set.range_subset_iff.2 fun c => show ε _ ∈ adjoin K _ from hε c ▸ IntermediateField.algebraMap_mem _ _)
      (fun z hz => subset_adjoin K _ ⟨z, hz, rfl⟩) (hJ.ge (mem_top (x := f)))

variable [IsFunctionField k F]

variable (F) in
theorem exists_isConstantExtension (j : k →+* K) : ∃ (E : Type) (_ : Field E) (_ : Algebra K E)
    (_ : IsFunctionField K E) (ε : F →+* E), IsConstantExtension j ε := by
  obtain ⟨Ω, _, _, _, hΩ⟩ : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra K Ω) (_ : IsAlgClosed Ω),
      Algebra.trdeg K Ω = 1 := by
    refine ⟨AlgebraicClosure (FractionRing (Polynomial K)), inferInstance, inferInstance, inferInstance, ?_⟩
    have := IsLocalization.isAlgebraic (FractionRing (Polynomial K)) (nonZeroDivisors (Polynomial K))
    rw [← trdeg_add_eq K (FractionRing (Polynomial K)), ← trdeg_add_eq K (Polynomial K)]
    simp [trdeg_eq_zero]
  algebraize [j, (algebraMap K Ω).comp j]
  obtain ⟨y, hy⟩ : Algebra.Transcendental K Ω := trdeg_ne_zero_iff.1 (by simp [hΩ])
  obtain ⟨x, hx, _⟩ := id ‹IsFunctionField k F›
  obtain ⟨ψ, rfl⟩ : ∃ ψ : F →ₐ[k] Ω, ψ x = y := by
    obtain ⟨ψ, hψ⟩ := IsAlgClosed.surjective_restrictDomain_of_isAlgebraic (E := F) <| k⟮y⟯.val.comp
      ((RatFunc.algEquivOfTranscendental x hx).symm.trans
        (RatFunc.algEquivOfTranscendental y (hy.of_tower_top k))).toAlgHom
    exact ⟨ψ, (DFunLike.congr_fun hψ (AdjoinSimple.gen k x)).trans (by simp)⟩
  obtain ⟨⟨J, hJ⟩, -⟩ := fn_iff.2 ‹IsFunctionField k F›
  let E := adjoin K (Set.range ψ.toRingHom)
  let ε : F →+* E := ψ.toRingHom.codRestrict E fun f => subset_adjoin K _ ⟨f, rfl⟩
  have fg : E.FG := fg_def.2 ⟨_, J.finite_toSet.image _, adjoin_image_eq (j := j) ψ.commutes hJ⟩
  refine ⟨E, inferInstance, inferInstance, (isFunctionField_iff K E).2 ⟨essFiniteType_iff.2 fg, ?_⟩, ε,
    fun c => Subtype.ext (ψ.commutes c), lift_injective E ?_⟩
  · exact ((trdeg_le_of_injective E.val Subtype.val_injective).trans hΩ.le).antisymm
      (Cardinal.one_le_iff_ne_zero.2 (trdeg_ne_zero_iff.2 ⟨ε x, fun h => hy (h.algHom E.val)⟩))
  · rw [lift_adjoin, lift_top, ← Set.range_comp]
    rfl

theorem ord_eq_iff (V : Pl k F) {f : F} (hf : f ≠ 0) (n : ℤ) :
    (∀ t, Un V t → V.1.valuation f = V.1.valuation t ^ n) ↔ (toPlace V).ord f = n := by
  have e : V.1.valuation.IsEquiv (toPlace V).valuation := Valuation.isEquiv_of_val_le_one fun x =>
    (V.1.valuation_le_one_iff x).trans (toPlace V).valuation_le_one_iff.symm
  have lt (x : ℤᵐ⁰) : x < 1 ↔ x ≤ exp (-1) := by
    induction x using expRecOn with
    | zero => simp
    | exp n => rw [← exp_zero, exp_lt_exp, exp_le_exp]; omega
  obtain ⟨u, hu⟩ := (toPlace V).valuation_surjective (exp (-1))
  have un (t) : Un V t ↔ (toPlace V).valuation t = exp (-1) := by
    simp only [Un, e.lt_one_iff_lt_one, e.le_iff_le, lt]
    exact ⟨fun h => h.1.antisymm (hu ▸ h.2 u hu.le), fun h => ⟨h.le, fun a ha => h ▸ ha⟩⟩
  have key (t) (ht : Un V t) : V.1.valuation f = V.1.valuation t ^ n ↔ (toPlace V).ord f = n := by
    rw [← map_zpow₀, e.eq_iff, map_zpow₀, (un t).1 ht, ← exp_zsmul, smul_eq_mul, mul_neg_one,
      Place.valuation_eq_exp _ hf, exp_inj, neg_inj]
  exact ⟨fun h => (key u ((un u).2 hu)).1 (h u ((un u).2 hu)), fun h t ht => (key t ht).2 h⟩

theorem class_eq_zero_iff {D : Pl k F →₀ ℤ} : (D : Pic k F) = 0 ↔ ∃ f ≠ 0, ∀ V, (toPlace V).ord f = D V := by
  rw [QuotientAddGroup.eq_zero_iff]
  refine ⟨fun h => ?_, fun ⟨f, hf, h⟩ => AddSubgroup.subset_closure ⟨f, hf, fun V => (ord_eq_iff V hf _).2 (h V)⟩⟩
  induction h using AddSubgroup.closure_induction with
  | mem D h => exact h.imp fun f h => ⟨h.1, fun V => (ord_eq_iff V h.1 _).1 (h.2 V)⟩
  | zero => exact ⟨1, one_ne_zero, by simp [Place.ord]⟩
  | add _ _ _ _ h h' =>
    obtain ⟨⟨f, hf, h⟩, f', hf', h'⟩ := h, h'
    exact ⟨f * f', mul_ne_zero hf hf', by simp [Place.ord_mul _ hf hf', h, h']⟩
  | neg _ _ h => exact h.elim fun f h => ⟨f⁻¹, inv_ne_zero h.1, by simp [h.2]⟩

variable [IsFunctionField K E] [IsAlgClosed k] {j : k →+* K} {ε : F →+* E} (h : IsConstantExtension j ε)

include h in
theorem exists_ringEquiv {σ₀ : k ≃+* k} {σ : K ≃+* K} {s₀ : F ≃+* F} (hσ : ∀ c, σ (j c) = j (σ₀ c))
    (hs : ∀ c, s₀ (algebraMap k F c) = algebraMap k F (σ₀ c)) :
    ∃ s : E ≃+* E, (∀ c, s (algebraMap K E c) = algebraMap K E (σ c)) ∧ ∀ f, s (ε f) = ε (s₀ f) := by
  algebraize [j, ε, (algebraMap K E).comp j]
  have : IsScalarTower k F E := .of_algebraMap_eq fun c => (h.map_const c).symm
  exact Forms.Prym.ConstantExtension.exists_ringEquiv k (B := F) h.adjoin_eq hσ hs

include h in
theorem exists_eq_of_pow_eq {n : ℕ} (hn : 0 < n) {f : E} {a : F} (hf : f ^ n = ε a) : ∃ b, ε b = f := by
  algebraize [j, ε, (algebraMap K E).comp j]
  have : IsScalarTower k F E := .of_algebraMap_eq fun c => (h.map_const c).symm
  exact Forms.Prym.ConstantExtension.exists_eq_of_isIntegral k (B := F) h.adjoin_eq
    (.of_pow hn (hf ▸ isIntegral_algebraMap (x := a)))

variable [CharZero k] [CharZero K]

def above (V : Pl k F) : Pl K E := toPlace.symm (h.exists_over (toPlace V)).choose

theorem mem_above (V : Pl k F) (f : F) : ε f ∈ (above h V).1 ↔ f ∈ V.1 :=
  (h.exists_over (toPlace V)).choose_spec f

theorem above_eq {V : Pl k F} {W : Pl K E} (hW : ∀ f, ε f ∈ W.1 ↔ f ∈ V.1) : above h V = W :=
  toPlace.injective (h.place_unique (v := toPlace V) (mem_above h V) hW)

theorem above_injective : Function.Injective (above h) := fun V W e =>
  Subtype.ext (SetLike.ext fun f => by rw [← mem_above h, e, mem_above])

theorem ord_map_iff {f : F} {D : Pl k F →₀ ℤ} :
    (∀ W, (toPlace W).ord (ε f) = D.mapDomain (above h) W) ↔ ∀ V, (toPlace V).ord f = D V := by
  have key (V) : (toPlace (above h V)).ord (ε f) = D.mapDomain (above h) (above h V) ↔
      (toPlace V).ord f = D V := by
    rw [Finsupp.mapDomain_apply_of_injective (above_injective h),
      h.ord_eq (v := toPlace V) (w := toPlace (above h V)) (mem_above h V)]
  refine ⟨fun H V => (key V).1 (H _), fun H W => ?_⟩
  by_cases hW : W ∈ Set.range (above h)
  · obtain ⟨V, rfl⟩ := hW
    exact (key V).2 (H V)
  have (a : F) : 0 ≤ (toPlace W).ord (ε a) := (Place.ord_nonneg_iff _).2 <| by_contra fun ha =>
    (h.exists_under ha).elim fun v hv => hW ⟨toPlace.symm v, above_eq h hv⟩
  rw [Finsupp.mapDomain_of_notMem_range _ _ hW]
  exact le_antisymm (by simpa using this f⁻¹) (this f)

def conorm : Pic k F →+ Pic K E :=
  QuotientAddGroup.map _ _ (Finsupp.mapDomain.addMonoidHom (above h)) fun D hD => by
    obtain ⟨f, hf, H⟩ := class_eq_zero_iff.1 ((QuotientAddGroup.eq_zero_iff _).2 hD)
    exact (QuotientAddGroup.eq_zero_iff (D.mapDomain (above h))).1
      (class_eq_zero_iff.2 ⟨ε f, by simpa, (ord_map_iff h).2 H⟩)

def conormTorsion : To k F →+ To K E :=
  .mk' (fun x => ⟨conorm h x, (conorm h).isOfFinAddOrder x.2⟩) fun _ _ => Subtype.ext (map_add _ _ _)

theorem coe_conormTorsion {x : To k F} {D : Pl k F →₀ ℤ} (hx : x.1 = D) :
    (conormTorsion h x).1 = D.mapDomain (above h) := congrArg (conorm h) hx

theorem conormTorsion_mapTorsion {σ₀ : k ≃+* k} {σ : K ≃+* K} {s₀ : F ≃+* F} {s : E ≃+* E}
    (hs₀ : ∀ c, s₀ (algebraMap k F c) = algebraMap k F (σ₀ c))
    (hs : ∀ c, s (algebraMap K E c) = algebraMap K E (σ c)) (hε : ∀ f, s (ε f) = ε (s₀ f)) (x : To k F) :
    conormTorsion h (mapTorsion hs₀ x) = mapTorsion hs (conormTorsion h x) := by
  obtain ⟨D, hD⟩ := QuotientAddGroup.mk_surjective x.1
  have : above h ∘ mapPlace hs₀ = mapPlace hs ∘ above h := funext fun V => above_eq h <|
    s₀.surjective.forall.2 fun f => by simp [mem_mapPlace, ← hε, mem_above]
  rw [Subtype.ext_iff, coe_conormTorsion h (coe_mapTorsion hs₀ hD.symm),
    coe_mapTorsion hs (coe_conormTorsion h hD.symm), ← Finsupp.mapDomain_comp, this, Finsupp.mapDomain_comp]

theorem conormTorsion_injective [IsAlgClosed K] : Function.Injective (conormTorsion h) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => Subtype.ext ?_
  obtain ⟨D, hD⟩ := QuotientAddGroup.mk_surjective x.1
  obtain ⟨n, hn, tors⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 x.2
  obtain ⟨a, a₀, ha⟩ := (class_eq_zero_iff (D := n • D)).1 (by rwa [QuotientAddGroup.mk_nsmul, hD])
  obtain ⟨f, f₀, hf⟩ := class_eq_zero_iff.1 ((coe_conormTorsion h hD.symm).symm.trans (congrArg Subtype.val hx))
  replace a₀ := (map_ne_zero ε).2 a₀
  obtain ⟨c, hc⟩ : ε a * (f ^ n)⁻¹ ∈ Set.range (algebraMap K E) := by_contra fun H => by
    obtain ⟨W, hW⟩ := toPlace.surjective.exists.1 (Place.exists_notMem (transcendental_iff_notMem_range.2 H))
    rw [← Place.ord_nonneg_iff, Place.ord_mul _ a₀ (by simp [f₀]), (ord_map_iff h).2 ha,
      Finsupp.mapDomain_smul] at hW
    simp [hf] at hW
  obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c hn
  rw [eq_mul_inv_iff_mul_eq₀ (pow_ne_zero n f₀), map_pow, ← mul_pow] at hc
  obtain ⟨b, hb⟩ := exists_eq_of_pow_eq h hn hc
  have b₀ := ne_zero_pow hn.ne' (hc.trans_ne a₀)
  refine hD.symm.trans (class_eq_zero_iff.2 ⟨b, (map_ne_zero ε).1 (hb.trans_ne b₀), (ord_map_iff h).1 fun W => ?_⟩)
  rw [hb, Place.ord_mul _ (left_ne_zero_of_mul b₀) f₀, Place.ord_algebraMap, zero_add, hf]

end MainClauses.AnabelianReciprocity.ProP.Motives.Conorm
