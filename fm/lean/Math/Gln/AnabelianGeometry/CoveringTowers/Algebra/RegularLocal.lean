import Gln.AnabelianGeometry.CoveringTowers.Algebra.RegularFamily

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower

open IsLocalRing RingTheory.Sequence

variable {R S ι κ : Type*} [CommRing R] [CommRing S] [Fintype ι] [Fintype κ]

structure IsRegularSystem [IsLocalRing R] (x : ι → R) : Prop where
  span_eq : Ideal.span (Set.range x) = maximalIdeal R
  ringKrullDim_eq : ringKrullDim R = Fintype.card ι

theorem RegularLocal.spanFinrank_le_card (x : ι → R) :
    (Ideal.span (Set.range x)).spanFinrank ≤ Fintype.card ι := by
  refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range x)).trans ?_
  simpa using Set.ncard_image_le (f := x) Set.finite_univ

theorem IsRegularFamily.ringKrullDim_quotient [IsLocalRing R] [IsNoetherianRing R] {x : ι → R}
    (hx : IsRegularFamily R x) (hm : ∀ i, x i ∈ maximalIdeal R) :
    ringKrullDim (R ⧸ Ideal.span (Set.range x)) + Fintype.card ι = ringKrullDim R := by
  classical
  rw [← ringKrullDim_add_length_eq_ringKrullDim_of_isRegular _
    (.of_isWeaklyRegular_of_mem_maximalIdeal R (by simpa using hm)
      (hx.isWeaklyRegular Finset.univ.nodup_toList)),
    ofList_map_eq_span, Finset.toList_toFinset, Finset.coe_univ, Set.image_univ]
  simp

theorem IsRegularFamily.isRegularSystem [IsLocalRing R] [IsNoetherianRing R] {x : ι → R}
    (hx : IsRegularFamily R x) (hm : Ideal.span (Set.range x) = maximalIdeal R) :
    IsRegularSystem x := by
  refine ⟨hm, ?_⟩
  rw [← hx.ringKrullDim_quotient fun i => hm ▸ Ideal.subset_span ⟨i, rfl⟩, hm,
    ringKrullDim_eq_zero_of_isField
      ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).1 inferInstance), zero_add]

namespace IsRegularSystem

variable [IsLocalRing R] {x : ι → R}

theorem mem (h : IsRegularSystem x) (i : ι) : x i ∈ maximalIdeal R :=
  h.span_eq ▸ Ideal.subset_span ⟨i, rfl⟩

theorem span_image_le (h : IsRegularSystem x) (s : Set ι) : Ideal.span (x '' s) ≤ maximalIdeal R :=
  h.span_eq ▸ Ideal.span_mono (Set.image_subset_range x s)

theorem comp_equiv (h : IsRegularSystem x) (e : κ ≃ ι) : IsRegularSystem (x ∘ e) :=
  ⟨by rw [e.surjective.range_comp, h.span_eq], by rw [h.ringKrullDim_eq, Fintype.card_congr e]⟩

theorem isLocalRing_quotient (h : IsRegularSystem x) (s : Set ι) :
    IsLocalRing (R ⧸ Ideal.span (x '' s)) :=
  have := Ideal.Quotient.nontrivial_iff.2
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top (h.span_image_le s))
  .of_surjective' _ Ideal.Quotient.mk_surjective

variable [IsNoetherianRing R]

theorem isRegularLocalRing (h : IsRegularSystem x) : IsRegularLocalRing R := by
  refine .of_spanFinrank_maximalIdeal_le R ?_
  rw [h.ringKrullDim_eq, ← h.span_eq]
  exact mod_cast RegularLocal.spanFinrank_le_card x

theorem of_card_le (h : Ideal.span (Set.range x) = maximalIdeal R)
    (hd : Fintype.card ι ≤ ringKrullDim R) : IsRegularSystem x := by
  refine ⟨h, hd.antisymm' ((ringKrullDim_le_spanFinrank_maximalIdeal R).trans ?_)⟩
  rw [← h]
  exact mod_cast RegularLocal.spanFinrank_le_card x

theorem map_quotient [DecidableEq ι] (h : IsRegularSystem x) (s : Finset ι)
    [IsLocalRing (R ⧸ Ideal.span (x '' s))] :
    IsRegularSystem fun i : {i // i ∉ s} => Ideal.Quotient.mk (Ideal.span (x '' s)) (x i) := by
  classical
  refine of_card_le ?_ ?_
  · rw [← map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective, ← h.span_eq, Ideal.map_span,
      ← Set.range_comp]
    refine le_antisymm (Ideal.span_mono (Set.range_subset_iff.2 fun i => ⟨i.1, rfl⟩))
      (Ideal.span_le.2 (Set.range_subset_iff.2 fun i => ?_))
    by_cases hi : i ∈ s
    · rw [Function.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2
        (Ideal.subset_span (Set.mem_image_of_mem x hi))]
      exact zero_mem _
    · exact Ideal.subset_span ⟨⟨i, hi⟩, rfl⟩
  · have := ringKrullDim_le_ringKrullDim_quotient_add_card (s.image x) (by
      rw [ringJacobson_eq_maximalIdeal, Finset.coe_image]
      exact Ideal.span_le.1 (h.span_image_le s))
    rw [Finset.coe_image, h.ringKrullDim_eq] at this
    rw [← maximalIdeal_height_eq_ringKrullDim] at this ⊢
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.1
      (maximalIdeal (R ⧸ Ideal.span (x '' s))).height_ne_top_of_isPrime
    rw [← hd] at this ⊢
    have h₁ : Fintype.card ι ≤ d + (s.image x).card := mod_cast this
    have h₂ := s.card_image_le (f := x)
    exact mod_cast show Fintype.card {i // i ∉ s} ≤ d by simp; omega

theorem quotient (h : IsRegularSystem x) (s : Set ι) :
    IsRegularLocalRing (R ⧸ Ideal.span (x '' s)) := by
  classical
  lift s to Finset ι using s.toFinite
  have := h.isLocalRing_quotient s
  exact (h.map_quotient s).isRegularLocalRing

theorem ringKrullDim_quotient (h : IsRegularSystem x) (s : Finset ι) :
    ringKrullDim (R ⧸ Ideal.span (x '' s)) = (Fintype.card ι - s.card : ℕ) := by
  classical
  have := h.isLocalRing_quotient s
  simpa using (h.map_quotient s).ringKrullDim_eq

theorem notMem_span (h : IsRegularSystem x) {s : Set ι} {i : ι} (hi : i ∉ s) :
    x i ∉ Ideal.span (x '' s) := by
  classical
  lift s to Finset ι using s.toFinite
  intro hx
  have h₁ := h.ringKrullDim_quotient (insert i s)
  have h₂ := (insert i s).card_le_univ
  rw [Finset.coe_insert, Set.image_insert_eq, show Ideal.span (insert (x i) (x '' s)) =
    Ideal.span (x '' s) from Submodule.span_insert_eq_span hx, h.ringKrullDim_quotient,
    Nat.cast_inj] at h₁
  rw [Finset.card_insert_of_notMem hi] at h₁ h₂
  omega

theorem sumElim [IsLocalRing S] {f : R →+* S} {y : κ → R} (h : IsRegularSystem fun k => f (y k))
    (hf : Function.Surjective f) (hker : Ideal.span (Set.range x) = RingHom.ker f)
    (hx : IsRegularFamily R x) : IsRegularSystem (Sum.elim y x) := by
  constructor
  · rw [Set.Sum.elim_range, Ideal.span_union, hker, ← Ideal.comap_map_of_surjective' f hf,
      Ideal.map_span, ← Set.range_comp, Function.comp_def, h.span_eq]
    exact eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective f hf)
  · rw [← hx.ringKrullDim_quotient fun i =>
      le_maximalIdeal (RingHom.ker_ne_top f) (hker ▸ Ideal.subset_span ⟨i, rfl⟩), hker,
      ringKrullDim_eq_of_ringEquiv (f.quotientKerEquivOfSurjective hf), h.ringKrullDim_eq]
    simp

end IsRegularSystem

namespace RegularLocal

variable (R) in
theorem exists_isRegularSystem [IsRegularLocalRing R] :
    ∃ (n : ℕ) (x : Fin n → R), IsRegularSystem x := by
  obtain ⟨s, hc, hs⟩ :=
    (IsNoetherian.noetherian (maximalIdeal R)).exists_span_finset_card_eq_spanFinrank
  refine ⟨_, _, IsRegularSystem.comp_equiv (x := ((↑) : s → R)) ⟨by simpa using hs, ?_⟩
    s.equivFin.symm⟩
  rw [Fintype.card_coe, hc, (isRegularLocalRing_iff R).1 ‹_›]

theorem exists_isRegularSystem_cons [IsRegularLocalRing R] {a : R} (ha : a ∈ maximalIdeal R)
    (ha' : a ∉ maximalIdeal R ^ 2) :
    ∃ (n : ℕ) (x : Fin n → R), IsRegularSystem (Fin.cons a x : Fin (n + 1) → R) := by
  obtain ⟨n, x, hx⟩ := exists_isRegularSystem R
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 (hx.span_eq ▸ ha)
  obtain ⟨j, hj⟩ : ∃ j, IsUnit (c j) := by
    contrapose! ha'
    rw [← hc, sq]
    exact sum_mem fun i _ => Ideal.mul_mem_mul (ha' i) (hx.mem i)
  obtain _ | n := n
  · exact j.elim0
  refine ⟨n, fun i => x (j.succAbove i), le_antisymm ?_ ?_, hx.ringKrullDim_eq⟩
  · exact Ideal.span_le.2 (Set.range_subset_iff.2 (Fin.cases ha fun i => hx.mem _))
  · rw [← hx.span_eq, Ideal.span_le, Set.range_subset_iff, Fin.forall_iff_succAbove j]
    refine ⟨(Ideal.unit_mul_mem_iff_mem _ hj).1 ?_, fun i => Ideal.subset_span ⟨i.succ, rfl⟩⟩
    rw [Fin.sum_univ_succAbove _ j, ← eq_sub_iff_add_eq] at hc
    rw [hc]
    exact sub_mem (Ideal.subset_span ⟨0, rfl⟩)
      (sum_mem fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i.succ, rfl⟩))

theorem quotient_span_singleton [IsRegularLocalRing R] {a : R} (ha : a ∈ maximalIdeal R)
    (ha' : a ∉ maximalIdeal R ^ 2) : IsRegularLocalRing (R ⧸ Ideal.span {a}) := by
  obtain ⟨n, x, hx⟩ := exists_isRegularSystem_cons ha ha'
  have := hx.quotient {0}
  rwa [Set.image_singleton] at this

theorem exists_notMem_sq_notMem_minimalPrimes [IsLocalRing R] [IsNoetherianRing R]
    (h : ringKrullDim R ≠ 0) :
    ∃ a ∈ maximalIdeal R, a ∉ maximalIdeal R ^ 2 ∧ ∀ q ∈ minimalPrimes R, a ∉ q := by
  by_contra! hc
  obtain ⟨q, hq, hle⟩ := (Ideal.subset_union_prime_finite (f := id) (I := maximalIdeal R)
    ((minimalPrimes.finite_of_isNoetherianRing R).insert (maximalIdeal R ^ 2))
    (maximalIdeal R ^ 2) (maximalIdeal R ^ 2) fun q hq h _ => (hq.resolve_left h).1.1).1
    fun a ha => by simpa using or_iff_not_imp_left.2 (hc a ha)
  obtain rfl | hq := hq
  · exact (maximalIdeal_sq_lt_of_ringKrullDim_ne_zero h).not_ge hle
  · obtain rfl := (maximalIdeal.isMaximal R).eq_of_le hq.1.1.ne_top hle
    exact h (by rw [← maximalIdeal_height_eq_ringKrullDim, Ideal.height_eq_zero_iff.2 hq]; rfl)

variable (R) in
theorem isDomain [IsRegularLocalRing R] : IsDomain R := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ringKrullDim R = n := ⟨_, ((isRegularLocalRing_iff R).1 ‹_›).symm⟩
  induction n generalizing R with
  | zero =>
    obtain ⟨d, x, hx⟩ := exists_isRegularSystem R
    obtain rfl : d = 0 := by simpa [hx.ringKrullDim_eq] using hn
    exact (isField_iff_maximalIdeal_eq.2 (by simp [← hx.span_eq])).isDomain
  | succ n ih =>
    obtain ⟨a, ha, ha', hmin⟩ := exists_notMem_sq_notMem_minimalPrimes (R := R)
      (hn ▸ Nat.cast_ne_zero.2 n.succ_ne_zero)
    obtain ⟨d, x, hx⟩ := exists_isRegularSystem_cons ha ha'
    rw [hx.ringKrullDim_eq, Nat.cast_inj] at hn
    have := hx.quotient ({0} : Finset (Fin (d + 1)))
    have := ih _ ((hx.ringKrullDim_quotient {0}).trans (by rw [hn]; rfl))
    have : (Ideal.span {a}).IsPrime := by
      simpa using (Ideal.Quotient.isDomain_iff_prime _).1 this
    obtain ⟨q, hq, hle⟩ := Ideal.exists_minimalPrimes_le (bot_le (a := Ideal.span {a}))
    obtain rfl : q = ⊥ := by
      refine Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) q
        (IsNoetherian.noetherian q) (fun b hb => ?_) (maximalIdeal_le_jacobson _)
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 (hle hb)
      exact Ideal.mul_mem_mul ha ((hq.1.1.mem_or_mem hb).resolve_left (hmin q hq))
    have := hq.1.1
    exact .of_bot_isPrime R

theorem prime_of_notMem_sq [IsRegularLocalRing R] {a : R} (ha : a ∈ maximalIdeal R)
    (ha' : a ∉ maximalIdeal R ^ 2) : Prime a :=
  have := quotient_span_singleton ha ha'
  (Ideal.span_singleton_prime fun h : a = 0 => ha' (h ▸ zero_mem _)).1
    ((Ideal.Quotient.isDomain_iff_prime _).1 (isDomain _))

theorem of_quotient [IsLocalRing R] [IsNoetherianRing R] {x : ι → R} (hx : IsRegularFamily R x)
    (h : IsRegularLocalRing (R ⧸ Ideal.span (Set.range x))) : IsRegularLocalRing R := by
  obtain ⟨n, y, hy⟩ := exists_isRegularSystem (R ⧸ Ideal.span (Set.range x))
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective.comp_left y
  exact (IsRegularSystem.sumElim (y := y) hy Ideal.Quotient.mk_surjective Ideal.mk_ker.symm
    hx).isRegularLocalRing

theorem of_quotient_span_singleton [IsLocalRing R] [IsNoetherianRing R] {a : R}
    (ha : IsSMulRegular R a) (h : IsRegularLocalRing (R ⧸ Ideal.span {a})) :
    IsRegularLocalRing R := by
  refine of_quotient (x := fun _ : Unit => a) (fun s i hi m => ?_) (by rwa [Set.range_const])
  obtain rfl := Finset.eq_empty_of_forall_notMem (s := s) fun _ => hi
  simpa using ha.right_eq_zero_of_smul (x := m)

end RegularLocal

namespace IsRegularSystem

variable [IsLocalRing R] {x : ι → R} [IsNoetherianRing R]

theorem isPrime (h : IsRegularSystem x) (s : Set ι) : (Ideal.span (x '' s)).IsPrime :=
  have := h.quotient s
  (Ideal.Quotient.isDomain_iff_prime _).1 (RegularLocal.isDomain _)

theorem prime (h : IsRegularSystem x) (i : ι) : Prime (x i) :=
  (Ideal.span_singleton_prime (by simpa using h.notMem_span (Set.notMem_empty i))).1
    (by simpa using h.isPrime {i})

theorem height_span (h : IsRegularSystem x) (s : Finset ι) :
    (Ideal.span (x '' s)).height = s.card := by
  classical
  have := h.isPrime
  refine ((Ideal.height_span_le_encard_of_span_ne_top (h.isPrime s).ne_top).trans
    (by simpa using Set.encard_image_le x s)).antisymm ?_
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    grw [Finset.card_insert_of_notMem hi, Nat.cast_succ, ih]
    exact Ideal.height_add_one_le_of_lt_of_isPrime (SetLike.lt_iff_le_and_exists.2
      ⟨Ideal.span_mono (Set.image_mono (by simp)), x i, Ideal.subset_span ⟨i, by simp, rfl⟩,
        h.notMem_span hi⟩)

theorem isRegularFamily (h : IsRegularSystem x) : IsRegularFamily R x :=
  isRegularFamily_self_iff.2 fun s _ hi _ hr =>
    ((h.isPrime s).mem_or_mem hr).resolve_left (h.notMem_span hi)

end IsRegularSystem

end MainClauses.AnabelianReciprocity.Tower
