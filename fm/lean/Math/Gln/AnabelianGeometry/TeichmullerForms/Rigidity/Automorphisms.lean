import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Markings

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms
open Rigidity Module IntermediateField
open scoped Pointwise

namespace Rigidity
variable {k F : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F] [IsFunctionField k F]

theorem map_mul_derivative_mem_sections (e : F ≃ₐ[k] F) {x u : F} (hx : Transcendental k x)
    (hu : u ∈ sections (canonicalDivisor k x)) :
    e u * derivative k x (e x) ∈ sections (canonicalDivisor k x) := by
  refine mem_sections.2 (or_iff_not_imp_left.2 fun h v => ?_)
  rw [mul_eq_zero, not_or] at h
  have he := v.ramificationIndex_eq_one_of_surjective (φ := e.toAlgHom) e.surjective
  have h₁ := (mem_sections.1 hu).resolve_left (by simpa using h.1) (v.comap e.toAlgHom)
  have h₂ : v.ord (e u) = _ := v.ord_map e.toAlgHom u
  have h₃ : canonicalDivisor k (e x) v + 1 = _ := canonicalDivisor_map e.toAlgHom hx v
  rw [canonicalDivisor_eq hx ((derivative_ne_zero_iff hx).1 h.2), Finsupp.add_apply,
    principalDivisor_apply] at h₃
  rw [he] at h₂ h₃
  rw [v.ord_mul h.1 h.2]
  omega

theorem exists_map_eq_affine (hg : 2 ≤ genus k F) (e : F ≃ₐ[k] F) :
    ∃ (f : F) (a b : k), Transcendental k f ∧ e f = a • f + algebraMap k F b := by
  obtain ⟨x, hx, -⟩ := id ‹IsFunctionField k F›
  rw [← finrank_sections_canonicalDivisor hx] at hg
  let V := sections (canonicalDivisor k x)
  let T : End k V := (LinearMap.mulRight k (derivative k x (e x)) ∘ₗ e.toLinearMap).restrict
    fun _ => map_mul_derivative_mem_sections e hx
  have : Nontrivial V := nontrivial_of_finrank_pos (two_pos.trans_le hg)
  obtain ⟨a, u, hu⟩ := T.exists_eigenvalue.imp fun _ h => h.exists_hasEigenvector
  have : Nontrivial (V ⧸ k ∙ u) := nontrivial_of_finrank_pos (R := k) <| by
    rw [Submodule.finrank_quotient, finrank_span_singleton hu.2]
    exact Nat.sub_pos_of_lt hg
  obtain ⟨b, u', hu'⟩ := (End.exists_eigenvalue ((k ∙ u).mapQ (k ∙ u) T
    (by simp [hu.apply_eq_smul, Submodule.mem_span_singleton]))).imp fun _ h => h.exists_hasEigenvector
  obtain ⟨u', rfl⟩ := Submodule.Quotient.mk_surjective _ u'
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 ((Submodule.Quotient.eq _).1 hu'.apply_eq_smul)
  have h₀ : (u : F) ≠ 0 := by simpa using hu.2
  refine ⟨u' / u, b / a, c / a, transcendental_iff_notMem_range.2 fun ⟨d, hd⟩ => hu'.2 ?_, ?_⟩
  · rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
    exact ⟨d, Subtype.ext (by simp [Algebra.smul_def, hd, h₀])⟩
  have h₁ : e u * derivative k x (e x) = a • u := congrArg Subtype.val hu.apply_eq_smul
  have h₂ : e u' * derivative k x (e x) = b • u' + c • u :=
    congrArg Subtype.val (eq_add_of_sub_eq' hc.symm)
  have := (derivative_ne_zero_iff hx).2 (mt (isAlgebraic_algHom_iff e.toAlgHom e.injective).1 hx)
  rw [map_div₀, ← mul_div_mul_right _ _ (show derivative k x (e x) ≠ 0 from this), h₁, h₂]
  simp only [Algebra.smul_def, map_div₀]
  field_simp

variable (k) in
def finiteBranchValues (f : F) : Set k := {c | ∃ v : Place k F, 1 < v.ord (f - algebraMap k F c)}

omit [CharZero k] in
private theorem ord_sub_pos_iff {f : F} (hf : Transcendental k f) (v : Place k F) (c : k) :
    0 < v.ord (f - algebraMap k F c) ↔ f ∈ v.ring ∧ v.eval f = c := by
  have h₀ : f - algebraMap k F c ≠ 0 := sub_ne_zero.2 fun h => hf (h ▸ isAlgebraic_algebraMap c)
  by_cases h : f ∈ v.ring
  · rw [and_iff_right h, v.eval_eq_iff h, v.valuation_eq_exp h₀, ← WithZero.exp_zero,
      WithZero.exp_lt_exp, neg_lt_zero]
  · exact iff_of_false
      (fun h' => h (by simpa using add_mem (v.ord_nonneg_iff.1 h'.le) (v.algebraMap_mem c))) (h ·.1)

theorem finite_finiteBranchValues {f : F} (hf : Transcendental k f) :
    (finiteBranchValues k f).Finite := by
  refine ((canonicalDivisor k f).support.finite_toSet.image (·.eval f)).subset fun c ⟨v, hv⟩ =>
    ⟨v, Finsupp.mem_support_iff.2 ?_, ((ord_sub_pos_iff hf v c).1 (by omega)).2⟩
  rw [canonicalDivisor_apply_of_ord_ne_zero c] <;> omega

theorem exists_mem_finiteBranchValues_ne (hg : 2 ≤ genus k F) {f : F} (hf : Transcendental k f)
    (c : k) : ∃ d ∈ finiteBranchValues k f, d ≠ c := by
  by_contra! h
  suffices canonicalDivisor k f ≤ principalDivisor k (f - algebraMap k F c) by
    have := Divisor.degree_nonneg (sub_nonneg.2 this)
    rw [map_sub, degree_principalDivisor, degree_canonicalDivisor hf] at this
    omega
  intro v
  obtain hv | hv := ne_or_eq (v.ord (f - algebraMap k F c)) 0
  · simp [canonicalDivisor_apply_of_ord_ne_zero c hv]
  have hpos := (ord_sub_pos_iff hf v _).2
    ⟨by simpa using add_mem (v.ord_nonneg_iff.1 hv.ge) (v.algebraMap_mem c), rfl⟩
  rw [canonicalDivisor_apply_of_ord_ne_zero _ hpos.ne', principalDivisor_apply, hv, sub_nonpos]
  exact not_lt.1 fun hlt => hpos.ne' (h _ ⟨v, hlt⟩ ▸ hv)

omit [IsAlgClosed k] [CharZero k] in
theorem affine_mem_finiteBranchValues {e : F ≃ₐ[k] F} {f : F} {a b c : k}
    (hf : Transcendental k f) (he : e f = a • f + algebraMap k F b) (hc : c ∈ finiteBranchValues k f) :
    a * c + b ∈ finiteBranchValues k f := by
  obtain ⟨v, hv⟩ := hc
  have h : e (f - algebraMap k F (a * c + b)) = algebraMap k F a * (f - algebraMap k F c) := by
    simp [he, Algebra.smul_def, mul_sub]
  have h₀ : f ≠ algebraMap k F (a * c + b) := fun h => hf (h ▸ isAlgebraic_algebraMap _)
  rw [← sub_ne_zero, ← map_ne_zero e, h, mul_ne_zero_iff] at h₀
  use e⁻¹ • v
  rwa [v.smul_ord, inv_inv, AlgEquiv.smul_def, h, v.ord_mul h₀.1 h₀.2, v.ord_algebraMap, zero_add]

omit [IsAlgClosed k] [CharZero k] in
theorem isOfFinOrder_of_apply_eq {e : F ≃ₐ[k] F} {f : F} (hf : Transcendental k f) (he : e f = f) :
    IsOfFinOrder e := by
  have := IsFunctionField.finiteDimensional_adjoin hf
  have : Finite k⟮f⟯.fixingSubgroup := .of_equiv _ (fixingSubgroupEquiv k⟮f⟯).symm.toEquiv
  have h : e ∈ k⟮f⟯.fixingSubgroup := (IntermediateField.mem_fixingSubgroup_iff _ _).2
    ((forall_mem_adjoin_smul_eq_self_iff k (S := {f}) e).2 (by simpa))
  simpa using k⟮f⟯.fixingSubgroup.subtype.isOfFinOrder (isOfFinOrder_of_finite ⟨e, h⟩)

theorem isOfFinOrder_algEquiv (hg : 2 ≤ genus k F) (e : F ≃ₐ[k] F) : IsOfFinOrder e := by
  obtain ⟨f, a, b, hf, he⟩ := exists_map_eq_affine hg e
  have (n : ℕ) : ∃ A B : k, (e ^ n) f = A • f + algebraMap k F B := by
    induction n with
    | zero => exact ⟨1, 0, by simp⟩
    | succ n ih =>
      obtain ⟨A, B, h⟩ := ih
      refine ⟨A * a, A * b + B, ?_⟩
      rw [pow_succ', AlgEquiv.mul_apply, h]
      simp [he, Algebra.smul_def, mul_add, mul_assoc, add_assoc]
  choose A B h using this
  obtain ⟨c, hc, -⟩ := exists_mem_finiteBranchValues_ne hg hf 0
  obtain ⟨d, hd, hdc⟩ := exists_mem_finiteBranchValues_ne hg hf c
  have hS := finite_finiteBranchValues hf
  obtain ⟨m, n, hmn, heq⟩ := (hS.prod hS).exists_lt_map_eq_of_forall_mem
    (f := fun n => (A n * c + B n, A n * d + B n)) fun n => Set.mk_mem_prod
    (affine_mem_finiteBranchValues hf (h n) hc) (affine_mem_finiteBranchValues hf (h n) hd)
  rw [Prod.mk.injEq] at heq
  have hA : A m = A n := mul_right_cancel₀ (sub_ne_zero.2 hdc) (by linear_combination heq.2 - heq.1)
  have hB : B m = B n := by simpa [hA] using heq.1
  have hfix : (e ^ (n - m)) f = f := (e ^ m).injective <| by
    rw [← AlgEquiv.mul_apply, pow_mul_pow_sub _ hmn.le, h, h, hA, hB]
  exact (isOfFinOrder_of_apply_eq hf hfix).of_pow (Nat.sub_ne_zero_of_lt hmn)

theorem le_rank_of_forall_pow_mem {n p ℓ : ℕ} [hp : Fact p.Prime] (hℓ : ℓ.Prime)
    {H : Subgroup (Multiplicative (Fin n → ZMod (p ^ 2)))} (h : ∀ x, x ^ ℓ ∈ H) : n ≤ Group.rank H := by
  have hexp (x : Multiplicative (Fin n → ZMod (p ^ 2))) : x ^ p ^ 2 = 1 := by
    ext i
    simp [-Nat.cast_pow]
  replace h (x) : x ^ p ∈ H := by
    obtain rfl | hne := eq_or_ne ℓ p
    · exact h x
    obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime <|
      (((Nat.coprime_primes hℓ hp.1).2 hne).pow_right 2).of_dvd_right (orderOf_dvd_of_pow_eq_one (hexp x))
    exact pow_mem (hm ▸ pow_mem (h x) m) p
  let φ : H →* H := powMonoidHom p
  let j (x : Fin n → Fin p) : φ.ker := ⟨⟨_, h (.ofAdd fun i => (x i : ℕ))⟩,
    Subtype.ext (by simpa [φ, ← pow_mul, ← sq] using hexp _)⟩
  have hj : Function.Injective j := fun x y hxy => funext fun i => by
    have : ((p * x i : ℕ) : ZMod (p ^ 2)) = (p * y i : ℕ) := by simpa [j] using congr(($hxy).1.1.toAdd i)
    rw [ZMod.natCast_eq_natCast_iff, sq] at this
    exact Fin.ext ((this.mul_left_cancel' hp.1.ne_zero).eq_of_lt_of_lt (x i).2 (y i).2)
  refine le_trans ((Nat.pow_le_pow_iff_right hp.1.one_lt).1 ?_)
    (Group.rank_le_of_surjective _ (QuotientGroup.mk'_surjective φ.range))
  calc p ^ n ≤ Nat.card φ.ker := le_trans (by simp) (Nat.card_le_card_of_injective j hj)
    _ = Nat.card (H ⧸ φ.range) := Subgroup.index_range.symm
    _ ≤ _ := Nat.le_of_dvd (pow_pos hp.1.pos _) <| card_dvd_exponent_pow_rank' _ <|
      QuotientGroup.forall_mk.2 fun x => (QuotientGroup.eq_one_iff (x ^ p)).2 ⟨x, rfl⟩

private theorem exists_surjective_factor {Γ A Q : Type} [Group Γ] [Group A] [Group Q] {π : Γ →* A}
    {ψ : Γ →* Q} (hπ : Function.Surjective π) (hψ : Function.Surjective ψ) (h : ∀ x, π x = 1 → ψ x = 1) :
    ∃ f : A →* Q, Function.Surjective f ∧ ∀ x, f (π x) = ψ x :=
  ⟨π.liftOfSurjective hπ ⟨ψ, h⟩, hψ.forall.2 fun x => ⟨π x, by simp⟩, by simp⟩

theorem card_range_mul_rank_le [RiemannExistence] {Γ Q : Type} [Group Γ] [Group Q] [Finite Q]
    (π : Γ →* F ≃ₐ[k] F) [Finite π.range] (ψ : Γ →* Q) (h : ∀ (w : Place k F) x, π x • w = w → ψ x = 1) :
    (Nat.card π.range : ℤ) * (Group.rank ψ.range - 2) ≤ 2 * genus k F - 2 := by
  classical
  let K : IntermediateField k F := FixedPoints.intermediateField π.range
  have : IsGaloisGroup π.range K F := IsGaloisGroup.fixedPoints π.range F
  have := IsGaloisGroup.finiteDimensional π.range K F
  have := IsFunctionField.of_isAlgebraic k K F
  obtain ⟨f, hf, hfπ⟩ := exists_surjective_factor π.rangeRestrict_surjective ψ.rangeRestrict_surjective
    fun x hx => Subtype.ext (h (Classical.arbitrary _) x (by rw [show π x = 1 from congr(($hx).1), one_smul]))
  obtain ⟨a, b, -, hab⟩ := exists_generators_of_unramified k K F π.range f hf fun w =>
    π.rangeRestrict_surjective.forall.2 fun x hx =>
      (hfπ x).trans (Subtype.ext (h w x (Place.ext ((w.ring_smul _).trans hx))))
  have hrank : Group.rank ψ.range ≤ 2 * genus k K :=
    (Group.rank_le (S := Finset.univ.image (Sum.elim a b)) (by simpa using hab)).trans
      (Finset.card_image_le.trans (by simp [two_mul]))
  obtain ⟨R, hR, hg⟩ := riemannHurwitz k K F
  have : 0 ≤ R.degree := Divisor.degree_nonneg fun w => by
    simpa [hR, Nat.one_le_iff_ne_zero] using (w.ramificationIndex_pos _).ne'
  rw [hg, IsGaloisGroup.card_eq_finrank π.range K F]
  exact le_add_of_le_of_nonneg (by gcongr; exact_mod_cast hrank) this

theorem mem_range_of_pow_prime_mem [RiemannExistence] {G : Type} [Group G] [Finite G] {g p ℓ : ℕ}
    [Fact p.Prime] (hℓ : ℓ.Prime) (hg : 2 ≤ g) (hF : 2 * (genus k F : ℤ) - 2 = Nat.card G * (2 * g - 2))
    {ι : G →* F ≃ₐ[k] F} (hι : ∀ (w : Place k F) γ, ι γ • w = w → γ = 1)
    {f : G →* Multiplicative (Fin (2 * g) → ZMod (p ^ 2))} (hf : Function.Surjective f)
    {ε : F ≃ₐ[k] F} (hε : ∀ γ, Commute (ι γ) ε) (h : ε ^ ℓ ∈ ι.range) : ε ∈ ι.range := by
  obtain ⟨δ, hδ⟩ := h
  let π := ι.noncommCoprod (zpowersHom _ ε) fun γ _ => (hε γ).zpow_right _
  have hπ (x) : π x = ι x.1 * ε ^ x.2.toAdd := rfl
  let ψ := (f ^ ℓ).coprod (zpowersHom _ (f δ))
  have : Finite π.range := by
    have := IsOfFinOrder.of_pow (hδ ▸ ι.isOfFinOrder (isOfFinOrder_of_finite δ)) hℓ.ne_zero
    refine ((Set.finite_range ι).mul this.finite_zpowers).subset ?_
    rintro _ ⟨x, rfl⟩
    exact Set.mul_mem_mul ⟨_, rfl⟩ ⟨_, rfl⟩
  have hle := card_range_mul_rank_le π ψ fun w x hx => by
    have : ι (x.1 ^ ℓ * δ ^ x.2.toAdd) = π x ^ ℓ := by
      rw [map_mul, map_pow, map_zpow, hδ, ← zpow_natCast ε, zpow_comm, zpow_natCast]
      exact (((hε x.1).zpow_right _).mul_pow ℓ).symm
    have h₁ := hι w _ (this ▸ (MulAction.stabilizer _ w).pow_mem hx ℓ)
    change f x.1 ^ ℓ * f δ ^ x.2.toAdd = 1
    rw [← map_pow, ← map_zpow, ← map_mul, h₁, map_one]
  have hrank := le_rank_of_forall_pow_mem (H := ψ.range) hℓ (hf.forall.2 fun γ => ⟨(γ, 1), by simp [ψ]⟩)
  have hinj : Function.Injective ι :=
    (injective_iff_map_eq_one ι).2 fun γ h => hι (Classical.arbitrary _) γ (by simp [h])
  suffices ι.range = π.range from this ▸ ⟨(1, .ofAdd 1), by simp [hπ]⟩
  refine Subgroup.eq_of_le_of_card_ge (fun _ ⟨γ, h⟩ => ⟨(γ, 1), by simp [hπ, h]⟩) ?_
  rw [← Nat.card_congr (ι.ofInjective hinj).toEquiv, ← Int.ofNat_le]
  refine le_of_mul_le_mul_right (le_trans ?_ (hle.trans hF.le)) (by omega)
  gcongr
  exact_mod_cast hrank

theorem apply_algebraMap_of_commute [RiemannExistence] (hg : 2 ≤ genus k F) {p : ℕ} [Fact p.Prime]
    {E G : Type} [Field E] [Algebra k E] [Algebra F E] [IsScalarTower k F E] [Group G] [Finite G]
    [MulSemiringAction G E] [IsGaloisGroup G F E]
    (h : ∀ (w : Place k E) (γ : G), γ • w.ring = w.ring → γ = 1)
    (f : G →* Multiplicative (Fin (2 * genus k F) → ZMod (p ^ 2))) (hf : Function.Surjective f)
    (ε : E ≃ₐ[k] E) (hε : ∀ (γ : G) y, ε (γ • y) = γ • ε y) (y : F) :
    ε (algebraMap F E y) = algebraMap F E y := by
  have := IsGaloisGroup.finiteDimensional G F E
  have := IsFunctionField.of_finite k F E
  have := smulCommClass_constants k F E G
  let ι := MulSemiringAction.toAlgAut G k E
  obtain ⟨R, hR, hE⟩ := riemannHurwitz k F E
  obtain rfl : R = 0 := Finsupp.ext fun w => by
    simp [hR, ramificationIndex_eq_card_stabilizer G, (MulAction.stabilizer G w.ring).eq_bot_iff_forall.2 (h w)]
  rw [map_zero, add_zero, ← IsGaloisGroup.card_eq_finrank G] at hE
  have key (n : ℕ) (hn : n ≠ 0) (hmem : ε ^ n ∈ ι.range) : ε ∈ ι.range := by
    induction n using induction_on_primes with
    | zero => contradiction
    | one => simpa only [pow_one] using hmem
    | prime_mul ℓ n hℓ ih =>
      exact ih (right_ne_zero_of_mul hn) <| mem_range_of_pow_prime_mem hℓ hg hE
        (fun w γ hγ => h w γ ((w.ring_smul (ι γ)).symm.trans congr(($hγ).ring))) hf
        (fun γ => .pow_right (AlgEquiv.ext fun y => (hε γ y).symm) n) (by rwa [← pow_mul'])
  have : (0 : ℤ) < Nat.card G * (2 * genus k F - 2) := mul_pos (by simp) (by omega)
  obtain ⟨γ, rfl⟩ := key _ (isOfFinOrder_algEquiv (by omega) ε).orderOf_pos.ne'
    (pow_orderOf_eq_one ε ▸ one_mem _)
  exact smul_algebraMap γ y

end Rigidity

variable {p g : ℕ} [Fact p.Prime] {P : ProfiniteGrp.{0}}

namespace MarkedCurve

theorem induces_of_forall_level {X Y : MarkedCurve g P} {e σ}
    (h : ∀ N : OpenNormalSubgroup P, ∃ α, X.Induces Y e α σ ∧ ∀ γ, γ⁻¹ * α γ ∈ N) :
    X.Induces Y e (.refl P) σ := by
  have : Inhabited (OpenNormalSubgroup P) := ⟨⊤, Subgroup.normal_top⟩
  obtain ⟨α, hα, -⟩ := h default
  let S (N : OpenNormalSubgroup P) : Set P := ⋂ γ, {δ | γ⁻¹ * (δ * α γ * δ⁻¹) ∈ N}
  have hS (N) : IsClosed (S N) := isClosed_iInter fun γ => N.isClosed.preimage (by fun_prop)
  have hne (N) : (S N).Nonempty := by
    obtain ⟨β, hβ, hN⟩ := h N
    exact (hα.induces_iff.1 hβ).2.imp fun δ hδ => by simpa [S, hδ] using hN
  obtain ⟨δ, hδ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S
    (Monotone.directed_ge fun _ _ h => Set.iInter_mono fun _ _ hδ => SetLike.le_def.1 h hδ) hne
    (fun N => (hS N).isCompact) hS
  exact hα.induces_iff.2 ⟨rfl, δ, fun γ =>
    eq_of_forall_mk_eq fun N => QuotientGroup.eq.2 (Set.mem_iInter₂.1 hδ N γ)⟩

theorem Induces.exists_algEquiv_cover {X : MarkedCurve g P} {e α} (h : X.Induces X e α (.refl Qbar))
    {N : Subgroup P} (hN : ∀ γ, γ⁻¹ * α γ ∈ N) :
    ∃ ε : X.cover N ≃ₐ[Qbar] X.cover N, (∀ y, ε (algebraMap X.F _ y) = algebraMap X.F _ (e y)) ∧
      ∀ (γ : P) (y z : X.cover N), z.1 = γ • y.1 → (ε z).1 = γ • (ε y).1 := by
  obtain ⟨hc, e', he, hα⟩ := h
  have hmem (y : X.E) : y ∈ X.cover N ↔ e' y ∈ X.cover N := by
    rw [mem_cover, mem_cover, (EquivLike.surjective α).forall (p := fun γ => γ ∈ N → γ • e' y = e' y)]
    refine forall_congr' fun γ => imp_congr ?_ (by simp [← hα])
    simpa using (mul_mem_cancel_right (y := γ) (hN γ)).symm
  refine ⟨.ofRingEquiv (f := e'.restrict _ _ hmem) fun c => Subtype.ext ((he _).trans (congrArg _ (hc c))),
    fun y => Subtype.ext (he y), fun γ y z h => ?_⟩
  change e' z = γ • e' y
  rw [h, hα, ← inv_smul_eq_iff, ← mul_smul]
  exact mem_cover.1 ((hmem y).1 y.2) _ (hN γ)

variable [RiemannExistence]

theorem exists_rigid_level (hg : 2 ≤ g) (hP : IsProSurfaceGroup p g P) :
    ∃ N : OpenNormalSubgroup P, ∀ (X : MarkedCurve g P) e α, X.Induces X e α (.refl Qbar) →
      (∀ γ, γ⁻¹ * α γ ∈ N) → e = .refl _ := by
  obtain ⟨f, hc, hf⟩ := hP.exists_homology 2
  obtain ⟨N, hN⟩ : ∃ N : OpenNormalSubgroup P, ∀ γ ∈ N, f γ = 1 :=
    ⟨⟨⟨f.ker, hc {1}⟩, f.normal_ker⟩, fun _ => id⟩
  refine ⟨N, fun X e α h hα => RingEquiv.ext fun y => ?_⟩
  let L := X.cover N.toSubgroup
  have : IsGalois X.F L := (InfiniteGalois.normal_iff_isGalois L).1 <|
    X.fixingSubgroup_cover N.isClosed ▸ .map inferInstance _ X.toAlgAut_bijective.2
  obtain ⟨r, hr, hry⟩ : ∃ r : P →* L ≃ₐ[X.F] L, Function.Surjective r ∧ ∀ γ y, (r γ y).1 = γ • y.1 :=
    ⟨(AlgEquiv.restrictNormalHom L).comp (MulSemiringAction.toAlgAut P X.F X.E),
      (AlgEquiv.restrictNormalHom_surjective X.E).comp X.toAlgAut_bijective.2,
      fun _ => AlgEquiv.restrictNormalHom_apply L _⟩
  obtain ⟨f', hf', -⟩ := exists_surjective_factor hr hf fun γ hγ =>
    hN γ (X.mem_of_smul_eq _ fun y hy => by simpa [hγ] using (hry γ ⟨y, hy⟩).symm)
  obtain ⟨ε, he, hε⟩ := h.exists_algEquiv_cover (N := N.toSubgroup) hα
  have key := apply_algebraMap_of_commute (p := p) (E := L) (G := L ≃ₐ[X.F] L) (hg.trans X.genus_eq.ge)
    fun w => (MulAction.stabilizer _ w.ring).eq_bot_iff_forall.1 <| Subgroup.card_eq_one.1 <|
      (ramificationIndex_eq_card_stabilizer (F := X.F) _ w).symm.trans (X.ramificationIndex_cover _ w)
  rw [X.genus_eq] at key
  exact (algebraMap X.F L).injective <| (he y).symm.trans <| key f' hf' ε
    (hr.forall.2 fun γ z => Subtype.ext ((hε γ _ _ (hry γ z)).trans (hry γ _).symm)) y

theorem exists_faithful_level (hg : 2 ≤ g) (hP : IsProSurfaceGroup p g P) :
    ∃ N : OpenNormalSubgroup P, ∀ {X Y : MarkedCurve g P} {e e' α β σ}, X.Induces Y e α σ →
      X.Induces Y e' β σ → (∀ γ, (α γ)⁻¹ * β γ ∈ N) → e = e' := by
  refine (exists_rigid_level hg hP).imp fun N hN X Y e e' α β σ h h' hαβ => RingEquiv.ext fun y => ?_
  have := hN Y _ _ (σ.symm_trans_self ▸ h.symm.trans h') fun γ => by simpa using hαβ (α.symm γ)
  simpa using congr($this.symm (e y))

theorem Induces.unique (hg : 2 ≤ g) (hP : IsProSurfaceGroup p g P) {X Y : MarkedCurve g P} {e e' α σ}
    (h : X.Induces Y e α σ) (h' : X.Induces Y e' α σ) : e = e' :=
  (exists_faithful_level hg hP).elim fun _ hN => hN h h' (by simp)

end MarkedCurve

variable [RiemannExistence]

theorem Curve.finite_algEquiv (hg : 2 ≤ g) (C C' : Curve g) : Finite (C.F ≃ₐ[Qbar] C'.F) := by
  obtain ⟨P, hP⟩ := exists_isProSurfaceGroup 2 g
  obtain ⟨X, rfl⟩ := C.exists_marking hP
  obtain ⟨Y, rfl⟩ := C'.exists_marking hP
  obtain ⟨N, hN⟩ := MarkedCurve.exists_faithful_level hg hP
  have (e : X.F ≃ₐ[Qbar] Y.F) : ∃ α, X.Induces Y e.toRingEquiv α (.refl Qbar) := by
    obtain ⟨α, σ, h⟩ := X.exists_induces hP Y e.toRingEquiv
    exact ⟨α, e.commutes, h.2⟩
  choose α hα using this
  have := (hP.finite_hom (P ⧸ N.toSubgroup)).to_subtype
  refine .of_injective (β := {f : P →* P ⧸ N.toSubgroup | IsLocallyConstant f})
    (fun e => ⟨(QuotientGroup.mk' _).comp (α e).toMonoidHom,
      (isLocallyConstant_mk N).comp_continuous (α e).continuous⟩) fun e e' h => ?_
  exact AlgEquiv.ext <| RingEquiv.congr_fun <|
    hN (hα e) (hα e') fun γ => QuotientGroup.eq.1 congr(($h).1 γ)

theorem MarkedCurve.exists_separating_level (hg : 2 ≤ g) (hP : IsProSurfaceGroup p g P)
    (X Y : MarkedCurve g P) :
    ∃ N : OpenNormalSubgroup P, ∀ e α, X.Induces Y e α (.refl Qbar) → (∀ γ, γ⁻¹ * α γ ∈ N) →
      X.Induces Y e (.refl P) (.refl Qbar) := by
  obtain ⟨N, hN⟩ := exists_faithful_level hg hP
  by_contra! h
  obtain ⟨e, α, he, hα, hne⟩ := h N
  refine hne (induces_of_forall_level fun N' => ?_)
  obtain ⟨e', β, he', hβ, -⟩ := h (N ⊓ N')
  obtain rfl : e = e' := hN he he' fun γ => by
    simpa [mul_assoc] using mul_mem (inv_mem (hα γ)) (show _ ∈ N from (hβ γ).1)
  exact ⟨β, he', fun γ => (hβ γ).2⟩

end MainClauses.AnabelianReciprocity.Forms
