import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Places

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Rigidity
open IntermediateField WithZero Module
open scoped Pointwise

variable (k F : Type*) [Field k] [Field F] [Algebra k F]

abbrev Divisor := Place k F →₀ ℤ

variable {F} [IsFunctionField k F]

def principalDivisor (f : F) : Divisor k F := .ofSupportFinite _ (Place.finite_ord_ne_zero k f)

variable {k}

@[simp] theorem principalDivisor_apply (f : F) (v : Place k F) : principalDivisor k f v = v.ord f := rfl

theorem negPart_principalDivisor_apply (f : F) (v : Place k F) :
    (principalDivisor k f)⁻ v = max (-v.ord f) 0 := rfl

theorem mem_support_negPart_principalDivisor {f : F} {v : Place k F} :
    v ∈ (principalDivisor k f)⁻.support ↔ v.ord f < 0 := by
  simp [negPart_principalDivisor_apply]

omit [IsFunctionField k F] in
theorem Divisor.degree_nonneg {D : Divisor k F} (h : 0 ≤ D) : 0 ≤ D.degree :=
  Finset.sum_nonneg fun v _ => h v

def sections (D : Divisor k F) : Submodule k F where
  carrier := {f | ∀ v : Place k F, v.valuation f ≤ exp (D v)}
  zero_mem' := by simp
  add_mem' hf hh v := v.valuation.map_add_le (hf v) (hh v)
  smul_mem' c f hf v := by
    rw [Algebra.smul_def, map_mul]
    exact mul_le_of_le_one_of_le (by simp) (hf v)

theorem mem_sections {D : Divisor k F} {f : F} :
    f ∈ sections D ↔ f = 0 ∨ ∀ v : Place k F, 0 ≤ v.ord f + D v := by
  obtain rfl | hf := eq_or_ne f 0
  · simp
  rw [or_iff_right hf]
  exact forall_congr' fun v => by rw [v.valuation_eq_exp hf, exp_le_exp, neg_le_iff_add_nonneg']

theorem sections_mono : Monotone (sections (k := k) (F := F)) :=
  fun _ _ h _ hf v => (hf v).trans (exp_le_exp.2 (h v))

theorem mul_mem_sections {D D' : Divisor k F} {f f' : F} (hf : f ∈ sections D)
    (hf' : f' ∈ sections D') : f * f' ∈ sections (D + D') :=
  fun v => by simpa using mul_le_mul' (hf v) (hf' v)

theorem mem_sections_negPart (f : F) : f ∈ sections (principalDivisor k f)⁻ :=
  mem_sections.2 <| .inr fun v => by rw [negPart_principalDivisor_apply]; omega

theorem finrank_sections_add_principalDivisor (D : Divisor k F) (f : F) :
    finrank k (sections (D + principalDivisor k f)) = finrank k (sections D) := by
  obtain rfl | hf := eq_or_ne f 0
  · rw [show principalDivisor k (0 : F) = 0 from Finsupp.ext Place.ord_zero, add_zero]
  let e := (LinearEquiv.smulOfNeZero F F f hf).restrictScalars k
  suffices sections (D + principalDivisor k f) = (sections D).comap e.toLinearMap from
    this ▸ (e.ofSubmodule' _).finrank_eq
  ext u
  change _ ↔ f * u ∈ sections D
  by_cases hu : u = 0 <;> simp [mem_sections, hu, hf, Place.ord_mul, add_rotate (Place.ord _ f), add_assoc]

variable [IsAlgClosed k]

theorem sections_zero : sections (0 : Divisor k F) = 1 := by
  refine le_antisymm (fun f hf => by_contra fun h => ?_) (Submodule.one_le.2 fun v => by simp)
  obtain ⟨v, hv⟩ := Place.exists_notMem (transcendental_iff_notMem_range.2 (mt Submodule.mem_one.2 h))
  exact hv (v.valuation_le_one_iff.1 (hf v))

theorem exists_sections_le_sup_span (D : Divisor k F) (v : Place k F) :
    ∃ u : F, sections D ≤ sections (D - .single v 1) ⊔ k ∙ u := by
  have key {f} (hf : f ∈ sections D) (h : v.valuation f < exp (D v)) :
      f ∈ sections (D - .single v 1) := fun w => by
    obtain rfl | hw := eq_or_ne v w
    · rwa [← lt_mul_exp_iff_le exp_ne_zero, ← exp_add, Finsupp.sub_apply, Finsupp.single_eq_same,
        sub_add_cancel]
    · simpa [hw] using hf w
  by_cases! h : ∀ u ∈ sections D, v.valuation u ≠ exp (D v)
  · exact ⟨0, le_sup_of_le_left fun f hf => key hf ((hf v).lt_of_ne (h f hf))⟩
  obtain ⟨u, hu, hv⟩ := h
  refine ⟨u, fun f hf => ?_⟩
  obtain ⟨c, hc, -⟩ := v.existsUnique_value (f := f / u)
    (by rw [← v.valuation_le_one_iff, map_div₀, hv, div_le_one₀ exp_pos]; exact hf v)
  rw [div_sub' (v.valuation.ne_zero_iff.1 (by simp [hv])), map_div₀, hv, div_lt_one₀ exp_pos,
    mul_comm, ← Algebra.smul_def] at hc
  exact Submodule.mem_sup.2 ⟨_, key (sub_mem hf (Submodule.smul_mem _ c hu)) hc, _,
    Submodule.mem_span_singleton.2 ⟨c, rfl⟩, sub_add_cancel _ _⟩

private theorem rank_sections_le {D D' : Divisor k F} (h : D ≤ D') {n : ℕ} (hn : (D' - D).degree = n) :
    Module.rank k (sections D') ≤ Module.rank k (sections D) + n := by
  classical
  induction n using Nat.strong_induction_on generalizing D' with | _ n ih
  obtain rfl | hlt := h.eq_or_lt
  · exact le_self_add
  obtain ⟨-, v, hv⟩ := Finsupp.lt_def.1 hlt
  have hle : D ≤ D' - .single v 1 := fun w => by
    rw [Finsupp.sub_apply, Finsupp.single_apply]
    grind [h w]
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (Divisor.degree_nonneg (sub_nonneg.2 hle))
  obtain rfl : n = m + 1 := by simp only [map_sub, Finsupp.degree_single] at hm hn; omega
  obtain ⟨u, hu⟩ := exists_sections_le_sup_span D' v
  grw [Submodule.rank_mono hu, Submodule.rank_add_le_rank_add_rank, ih m m.lt_succ_self hle hm,
    rank_span_le]
  simp [add_assoc]

instance instFiniteDimensionalSubtypeMemSubmoduleSections (D : Divisor k F) : FiniteDimensional k (sections D) := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (Divisor.degree_nonneg (posPart_nonneg D))
  refine rank_lt_aleph0_iff.1 ?_
  grw [Submodule.rank_mono (sections_mono (le_posPart D)),
    rank_sections_le (posPart_nonneg D) (n := n) (by simpa)]
  rw [sections_zero, Submodule.one_eq_span]
  exact Cardinal.add_lt_aleph0 (rank_lt_aleph0 _ _) Cardinal.natCast_lt_aleph0

theorem finrank_sections_le {D D' : Divisor k F} (h : D ≤ D') :
    finrank k (sections D') ≤ finrank k (sections D) + (D' - D).degree := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (Divisor.degree_nonneg (sub_nonneg.2 h))
  have := rank_sections_le h hn
  rw [← finrank_eq_rank, ← finrank_eq_rank] at this
  rw [hn]
  exact_mod_cast this

theorem exists_mul_finrank_le_finrank_sections {x : F} (hx : Transcendental k x) :
    ∃ C : Divisor k F, 0 ≤ C ∧ ∀ m : ℕ,
      (m + 1) * finrank k⟮x⟯ F ≤ finrank k (sections (m • (principalDivisor k x)⁻ + C)) := by
  have := IsFunctionField.finiteDimensional_adjoin hx
  let b := finBasis k⟮x⟯ F
  refine ⟨∑ i, (principalDivisor k (b i))⁻, Finset.sum_nonneg fun _ _ => negPart_nonneg _, fun m => ?_⟩
  have hpow : LinearIndependent k fun j : ℕ => AdjoinSimple.gen k x ^ j := by
    refine .of_comp k⟮x⟯.val.toLinearMap ?_
    simpa [Function.comp_def] using (Polynomial.basisMonomials k).linearIndependent.map_injOn
      (Polynomial.aeval x).toLinearMap (transcendental_iff_injective.1 hx).injOn
  have h := finrank_span_eq_card
    (linearIndependent_smul (hpow.comp _ (Fin.val_injective (n := m + 1))) b.linearIndependent)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
  refine h.ge.trans (Submodule.finrank_mono (Submodule.span_le.2 ?_))
  rintro _ ⟨⟨j, i⟩, rfl⟩
  refine mul_mem_sections (f := x ^ j.1)
    (sections_mono (nsmul_le_nsmul_left (negPart_nonneg _) j.is_le) fun v => ?_)
    (sections_mono ?_ (mem_sections_negPart (b i)))
  · rw [map_pow, Finsupp.smul_apply, exp_nsmul]
    exact pow_le_pow_left' (mem_sections_negPart x v) _
  · exact Finset.single_le_sum (fun i _ => negPart_nonneg (principalDivisor k (b i))) (by simp)

theorem degree_negPart_principalDivisor {x : F} (hx : Transcendental k x) :
    (principalDivisor k x)⁻.degree = finrank k⟮x⟯ F := by
  refine le_antisymm ?_ (not_lt.1 fun hlt => ?_)
  · refine le_trans (Finset.sum_le_sum fun v hv => ?_)
      (Place.sum_neg_ord_le_finrank_adjoin fun v => mem_support_negPart_principalDivisor.1)
    grind only [mem_support_negPart_principalDivisor, negPart_principalDivisor_apply, max_def]
  obtain ⟨C, hC, h⟩ := exists_mul_finrank_le_finrank_sections hx
  obtain ⟨m, hm⟩ := exists_nat_gt (finrank k (sections (0 : Divisor k F)) + C.degree)
  have := finrank_sections_le (add_nonneg (nsmul_nonneg (negPart_nonneg (principalDivisor k x)) m) hC)
  rw [sub_zero, map_add, map_nsmul, nsmul_eq_mul] at this
  specialize h m
  zify at h
  nlinarith

@[simp] theorem degree_principalDivisor (f : F) : (principalDivisor k f).degree = 0 := by
  by_cases hf : Transcendental k f
  · have h : principalDivisor k f = (principalDivisor k f⁻¹)⁻ - (principalDivisor k f)⁻ := by
      ext v
      simp [negPart_principalDivisor_apply]
    have (u : F) : k⟮u⁻¹⟯ ≤ k⟮u⟯ := adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self k u))
    rw [h, map_sub, degree_negPart_principalDivisor hf,
      degree_negPart_principalDivisor (mt IsAlgebraic.inv_iff.1 hf),
      (this f).antisymm (by simpa only [inv_inv] using this f⁻¹), sub_self]
  · exact Finset.sum_eq_zero fun v _ => not_not.1 (mt v.transcendental_of_ord_ne_zero hf)

theorem sections_eq_bot {D : Divisor k F} (h : D.degree < 0) : sections D = ⊥ :=
  bot_unique fun f hf => (mem_sections.1 hf).resolve_right fun hD => h.not_ge <| by
    simpa using Divisor.degree_nonneg (D := principalDivisor k f + D) hD

variable {E : Type*} [Field E] [Algebra k E] [IsFunctionField k E] [Algebra F E] [IsScalarTower k F E]

omit [IsAlgClosed k] in
theorem Place.ord_algebraMap_eq_mul (w : Place k E) (f : F) :
    w.ord (algebraMap F E f) = w.ramificationIndex (IsScalarTower.toAlgHom k F E) *
      (w.comap (IsScalarTower.toAlgHom k F E)).ord f :=
  w.ord_map (IsScalarTower.toAlgHom k F E) f

omit [IsAlgClosed k] in
theorem sum_ramificationIndex_le (v : Place k F) :
    ∑ w ∈ (v.finite_fibre (IsScalarTower.toAlgHom k F E)).toFinset,
      w.ramificationIndex (IsScalarTower.toAlgHom k F E) ≤ finrank F E := by
  have := IsFunctionField.finiteDimensional k F E
  obtain ⟨t, ht⟩ := v.exists_ord_eq_one
  have h₀ := v.ne_zero_of_ord_ne_zero (ne_zero_of_eq_one ht)
  zify
  refine le_trans (Finset.sum_le_sum fun w hw => ?_) (Place.sum_neg_ord_le_finrank F
    (x := (algebraMap F E t)⁻¹) (fun w hw => ?_) fun a ha => ⟨-v.ord a, fun w hw => ?_⟩) <;>
  simp_all [Place.valuation_eq_exp, Place.ord_algebraMap_eq_mul, Place.ramificationIndex_pos, mul_comm]

omit [IsAlgClosed k] [IsFunctionField k F] [IsFunctionField k E] in
private theorem finrank_adjoin_algebraMap (x : F) :
    finrank k⟮algebraMap F E x⟯ E = finrank k⟮x⟯ F * finrank F E := by
  have : k⟮x⟯.map (IsScalarTower.toAlgHom k F E) = k⟮algebraMap F E x⟯ := by simp [adjoin_map]
  rw [finrank_mul_finrank, ← this]
  exact (Algebra.finrank_eq_of_equiv_equiv (k⟮x⟯.equivMap _).toRingEquiv (.refl E) rfl).symm

theorem sum_ramificationIndex (v : Place k F) :
    ∑ w ∈ (v.finite_fibre (IsScalarTower.toAlgHom k F E)).toFinset,
      w.ramificationIndex (IsScalarTower.toAlgHom k F E) = finrank F E := by
  classical
  let φ := IsScalarTower.toAlgHom k F E
  obtain ⟨x, hv⟩ : ∃ x, v.ord x < 0 := v.exists_ord_eq_one.elim fun t ht => ⟨t⁻¹, by simp [ht]⟩
  have hx := v.transcendental_of_ord_ne_zero hv.ne
  let B := (principalDivisor k x)⁻
  have hB (w : Place k E) : (principalDivisor k (φ x))⁻ w = B (w.comap φ) * w.ramificationIndex φ := by
    simp [B, negPart_principalDivisor_apply, Place.ord_map, max_mul_of_nonneg, mul_comm]
  have h : ∑ u ∈ B.support, B u * ↑(∑ w ∈ (u.finite_fibre φ).toFinset, w.ramificationIndex φ) =
      ∑ u ∈ B.support, B u * finrank F E := by
    trans (principalDivisor k (φ x))⁻.degree
    · rw [Finsupp.degree_apply, ← Finset.sum_fiberwise_of_maps_to (g := Place.comap φ) (t := B.support)
        (by simp +contextual [hB])]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr (Finset.ext fun w => ?_) (by simp +contextual [hB])
      simp +contextual [hB, Finsupp.mem_support_iff.1 hu, (w.ramificationIndex_pos φ).ne']
    · rw [← Finset.sum_mul, ← Finsupp.degree_apply, degree_negPart_principalDivisor hx,
        ← Nat.cast_mul, ← finrank_adjoin_algebraMap]
      exact degree_negPart_principalDivisor ((transcendental_algebraMap_iff φ.injective).2 hx)
  rw [← mem_support_negPart_principalDivisor] at hv
  rw [Finset.sum_eq_sum_iff_of_le fun u _ => mul_le_mul_of_nonneg_left
    (Nat.cast_le.2 (sum_ramificationIndex_le u)) (show 0 ≤ B u from le_max_right _ _)] at h
  exact Nat.cast_injective (mul_left_cancel₀ (Finsupp.mem_support_iff.1 hv) (h v hv))

section galois
variable (G : Type*) [Group G] [MulSemiringAction G E] [IsGaloisGroup G F E]

omit [IsAlgClosed k] [IsFunctionField k F] [IsFunctionField k E] in
variable (k F E) in
include F in
theorem smulCommClass_constants : SMulCommClass G k E :=
  ⟨fun γ c y => by simpa using smul_comm γ (algebraMap k F c) y⟩

omit [IsAlgClosed k] in
variable {G} in
theorem Place.comap_smul [SMulCommClass G k E] (γ : G) (w : Place k E) :
    (γ • w).comap (IsScalarTower.toAlgHom k F E) = w.comap (IsScalarTower.toAlgHom k F E) := by
  ext f
  simp [← Place.ord_nonneg_iff, Place.ord_comap_nonneg_iff, Place.smul_ord]

omit [IsAlgClosed k] in
theorem exists_smul_eq_of_comap_eq {w w' : Place k E}
    (h : w.comap (IsScalarTower.toAlgHom k F E) = w'.comap (IsScalarTower.toAlgHom k F E)) :
    ∃ γ : G, γ • w.ring = w'.ring := by
  classical
  have := smulCommClass_constants k F E G
  have := IsFunctionField.finiteDimensional k F E
  have := IsGaloisGroup.finite G F E
  have := Fintype.ofFinite G
  by_contra! hne
  obtain ⟨f, hf⟩ := Place.exists_forall_ord_eq
    ((w.comap (IsScalarTower.toAlgHom k F E)).finite_fibre (IsScalarTower.toAlgHom k F E)).toFinset
    fun u => if u ∈ MulAction.orbit G w' then -1 else 0
  obtain ⟨a, ha⟩ := Algebra.IsInvariant.isInvariant (A := F) (G := G) _ (Finset.smul_prod_perm f)
  have h₁ (γ : G) : w'.ord (γ • f) = -1 := by
    simpa [Place.smul_ord, Place.comap_smul, h] using hf (γ⁻¹ • w')
  have h₂ (γ : G) : w.ord (γ • f) = 0 := by
    have : γ⁻¹ • w ∉ MulAction.orbit G w' := fun ⟨δ, hδ⟩ =>
      hne (δ⁻¹ * γ⁻¹) (by rw [← Place.ring_smul, mul_smul, ← hδ, inv_smul_smul])
    simpa [Place.smul_ord, Place.comap_smul, this] using hf (γ⁻¹ • w)
  have : algebraMap F E a ∈ w.ring ↔ algebraMap F E a ∈ w'.ring := iff_of_eq congr(a ∈ ($h).ring)
  rw [ha, ← w'.valuation_le_one_iff, map_prod] at this
  simpa [fun γ : G => w'.valuation_eq_exp (w'.ne_zero_of_ord_ne_zero (f := γ • f) (by simp [h₁])), h₁,
    ← exp_zero] using this.1 (prod_mem fun γ _ => w.ord_nonneg_iff.1 (h₂ γ).ge)

theorem ramificationIndex_eq_card_stabilizer (w : Place k E) :
    w.ramificationIndex (IsScalarTower.toAlgHom k F E) = Nat.card (MulAction.stabilizer G w.ring) := by
  have := smulCommClass_constants k F E G
  have := IsFunctionField.finiteDimensional k F E
  have := IsGaloisGroup.finite G F E
  let φ := IsScalarTower.toAlgHom k F E
  have hs : MulAction.stabilizer G w.ring = MulAction.stabilizer G w := by
    ext γ
    simp [Place.ext_iff, Place.ring_smul]
  have ho : Place.comap φ ⁻¹' {w.comap φ} = MulAction.orbit G w := Set.ext fun u =>
    ⟨fun h => (exists_smul_eq_of_comap_eq G (Eq.symm h)).imp fun γ hγ => Place.ext (w.ring_smul γ ▸ hγ),
      fun ⟨γ, hγ⟩ => hγ ▸ w.comap_smul γ⟩
  have he : ∀ u ∈ MulAction.orbit G w, u.ramificationIndex φ = w.ramificationIndex φ := by
    rintro _ ⟨γ, rfl⟩
    simp [φ, Place.ramificationIndex, Place.comap_smul, Place.smul_ord]
  have h := sum_ramificationIndex (E := E) (w.comap φ)
  rw [Finset.sum_const_nat fun u hu => he u (ho ▸ (Set.Finite.mem_toFinset _).1 hu),
    ← Set.ncard_eq_toFinset_card _ _, ho, ← MulAction.index_stabilizer,
    ← IsGaloisGroup.card_eq_finrank G, ← (MulAction.stabilizer G w).index_mul_card] at h
  exact hs ▸ mul_left_cancel₀ Subgroup.index_ne_zero_of_finite h

end galois
end MainClauses.AnabelianReciprocity.Forms.Rigidity
