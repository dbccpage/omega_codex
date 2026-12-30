import Gln.ArtinConjecture.AllFields.RigidSpaces.FFinite

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.RTangent1

open Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

theorem tanDim_id (K : Type) [Field K] :
    ArtinAllFields.tanDim (RingHom.id K) = Module.finrank K (Derivation ℤ K K) := rfl

theorem minpoly_eq {E K : Type} [Field E] [Field K] [Algebra E K] [CharP K p]
    {x : K} {c : E} (hc : algebraMap E K c = x ^ p) (hx : ∀ b : E, algebraMap E K b ≠ x) :
    minpoly E x = X ^ p - C c := by
  symm
  apply minpoly.eq_of_irreducible_of_monic
  · apply X_pow_sub_C_irreducible_of_prime hp.out
    intro b hb
    apply hx b
    apply frobenius_inj K p
    simp only [frobenius_def, ← map_pow, hb, hc]
  · simp [hc]
  · exact monic_X_pow_sub_C c hp.out.ne_zero

theorem isIntegral_of_pow {E K : Type} [Field E] [Field K] [Algebra E K]
    {x : K} {c : E} (hc : algebraMap E K c = x ^ p) : IsIntegral E x :=
  ⟨X ^ p - C c, monic_X_pow_sub_C c hp.out.ne_zero, by simp [hc]⟩

theorem exists_derivation {E K : Type} [Field E] [Field K] [Algebra E K] [CharP K p]
    {x : K} {c : E} (hc : algebraMap E K c = x ^ p) (hx : ∀ b : E, algebraMap E K b ≠ x)
    (htop : IntermediateField.adjoin E {x} = ⊤) : ∃ D : Derivation E K K, D x = 1 := by
  have hint : IsIntegral E x := isIntegral_of_pow hc
  have hsurj : Function.Surjective (aeval x : E[X] →ₐ[E] K) := by
    intro y
    have hy : y ∈ (IntermediateField.adjoin E {x}).toSubalgebra := by rw [htop]; trivial
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hy
    exact hy
  have hpE : (p : E) = 0 := by
    apply (algebraMap E K).injective
    simp
  have hd : ∀ g : E[X], aeval x g = 0 → aeval x (derivative' g) = 0 := by
    intro g hg
    have hg' : g ∈ RingHom.ker (aeval x : E[X] →ₐ[E] K) := hg
    rw [minpoly.ker_aeval_eq_span_minpoly, minpoly_eq hc hx, Submodule.mem_span_singleton] at hg'
    obtain ⟨h, rfl⟩ := hg'
    simp only [derivative'_apply, smul_eq_mul, derivative_mul, derivative_sub, derivative_C, derivative_X_pow, hpE, map_zero, zero_mul, sub_zero, mul_zero, add_zero, map_mul]
    simp [hc]
  refine ⟨Derivation.liftOfSurjective hsurj hd, ?_⟩
  have := Derivation.liftOfSurjective_apply hsurj hd X
  simpa using this


theorem finrank_eq_pow_of_min : ∀ (n : ℕ) {F K : Type} [Field F] [Field K] [Algebra F K] [CharP K p]
    (_hpow : ∀ y : K, ∃ c : F, algebraMap F K c = y ^ p)
    (S : Finset K) (_hS : IntermediateField.adjoin F (S : Set K) = ⊤)
    (_hmin : ∀ T : Finset K, IntermediateField.adjoin F (T : Set K) = ⊤ → S.card ≤ T.card),
    S.card = n → Module.finrank F K = p ^ n := by
  intro n
  induction n with
  | zero =>
    intro F K _ _ _ _ hpow S hS hmin hn
    rw [Finset.card_eq_zero] at hn
    subst hn
    rw [Finset.coe_empty, IntermediateField.adjoin_empty] at hS
    rw [← IntermediateField.finrank_top', ← hS, IntermediateField.finrank_bot, pow_zero]
  | succ n ih =>
    intro F K _ _ _ _ hpow S hS hmin hn
    classical
    obtain ⟨x, hxS⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨c, hc⟩ := hpow x
    have hx : ∀ b : F, algebraMap F K b ≠ x := by
      intro b hb
      have htop : IntermediateField.adjoin F ((S.erase x : Finset K) : Set K) = ⊤ := by
        rw [eq_top_iff, ← hS, IntermediateField.adjoin_le_iff]
        intro y hy
        by_cases hyx : y = x
        · subst hyx; rw [← hb]; exact IntermediateField.algebraMap_mem _ b
        · exact IntermediateField.subset_adjoin F _ (Finset.mem_erase.mpr ⟨hyx, hy⟩)
      have h1 := hmin _ htop
      rw [Finset.card_erase_of_mem hxS] at h1
      omega
    have hint : IsIntegral F x := isIntegral_of_pow hc
    have hFE : Module.finrank F (IntermediateField.adjoin F {x}) = p := by
      rw [IntermediateField.adjoin.finrank hint, minpoly_eq hc hx, natDegree_X_pow_sub_C]
    have hpow' : ∀ y : K, ∃ c : IntermediateField.adjoin F {x},
        algebraMap (IntermediateField.adjoin F {x}) K c = y ^ p := by
      intro y
      obtain ⟨c', hc'⟩ := hpow y
      exact ⟨algebraMap F _ c', by rw [← IsScalarTower.algebraMap_apply, hc']⟩
    have hS' : IntermediateField.adjoin (IntermediateField.adjoin F {x})
        ((S.erase x : Finset K) : Set K) = ⊤ := by
      rw [← IntermediateField.restrictScalars_eq_top_iff (K := F),
        IntermediateField.adjoin_adjoin_left, eq_top_iff, ← hS]
      apply IntermediateField.adjoin.mono
      intro y hy
      by_cases hyx : y = x
      · left; exact hyx
      · right; exact Finset.mem_erase.mpr ⟨hyx, hy⟩
    have hmin' : ∀ T : Finset K, IntermediateField.adjoin (IntermediateField.adjoin F {x})
        (T : Set K) = ⊤ → (S.erase x).card ≤ T.card := by
      intro T hT
      have h1 : IntermediateField.adjoin F ((insert x T : Finset K) : Set K) = ⊤ := by
        rw [← IntermediateField.restrictScalars_eq_top_iff (K := F),
          IntermediateField.adjoin_adjoin_left] at hT
        rw [Finset.coe_insert, Set.insert_eq]; exact hT
      have h2 := hmin _ h1
      have h3 := Finset.card_insert_le x T
      rw [Finset.card_erase_of_mem hxS]; omega
    have key := ih hpow' (S.erase x) hS' hmin' (by rw [Finset.card_erase_of_mem hxS, hn]; rfl)
    rw [← Module.finrank_mul_finrank F (IntermediateField.adjoin F {x}) K, hFE, key, pow_succ,
      mul_comm]

omit hp in
theorem derivation_vanish {K : Type} [Field K] [CharP K p] (D : Derivation ℤ K K) (y : K) :
    D (y ^ p) = 0 := by
  rw [Derivation.leibniz_pow]
  simp

theorem finrank_derivation_of_min {F K : Type} [Field F] [Field K] [Algebra F K] [CharP K p]
    (hpow : ∀ y : K, ∃ c : F, algebraMap F K c = y ^ p)
    (hrange : ∀ c : F, ∃ y : K, algebraMap F K c = y ^ p)
    (S : Finset K) (hS : IntermediateField.adjoin F (S : Set K) = ⊤)
    (hmin : ∀ T : Finset K, IntermediateField.adjoin F (T : Set K) = ⊤ → S.card ≤ T.card) :
    Module.finrank K (Derivation ℤ K K) = S.card := by
  classical
  let Φ : Derivation ℤ K K →ₗ[K] (S → K) :=
    { toFun := fun D s => D s
      map_add' := fun D D' => by ext; simp
      map_smul' := fun c D => by ext; simp }
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro D hD
    have hD' : ∀ s ∈ S, D s = 0 := fun s hs => congr_fun hD ⟨s, hs⟩
    have halg : Algebra.adjoin F (S : Set K) = ⊤ := by
      rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic, hS,
        IntermediateField.top_toSubalgebra]
      intro x _
      obtain ⟨c, hc⟩ := hpow x
      exact (isIntegral_of_pow hc).isAlgebraic
    ext y
    have hy : y ∈ Algebra.adjoin F (S : Set K) := by rw [halg]; trivial
    rw [Derivation.zero_apply]
    induction hy using Algebra.adjoin_induction with
    | mem x hx => exact hD' x hx
    | algebraMap r =>
      obtain ⟨y, hy⟩ := hrange r
      rw [hy]; exact derivation_vanish D y
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | mul x y _ _ hx hy => rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
  have hD : ∀ x ∈ S, ∃ D : Derivation ℤ K K, D x = 1 ∧ ∀ y ∈ S, y ≠ x → D y = 0 := by
    intro x hxS
    obtain ⟨c, hc⟩ := hpow x
    have hx : ∀ b : IntermediateField.adjoin F ((S.erase x : Finset K) : Set K),
        algebraMap _ K b ≠ x := by
      intro b hb
      have hb' : (b : K) = x := hb
      have hmem := b.2
      rw [hb'] at hmem
      have htop : IntermediateField.adjoin F ((S.erase x : Finset K) : Set K) = ⊤ := by
        rw [eq_top_iff, ← hS, IntermediateField.adjoin_le_iff]
        intro y hy
        by_cases hyx : y = x
        · subst hyx; exact hmem
        · exact IntermediateField.subset_adjoin F _ (Finset.mem_erase.mpr ⟨hyx, hy⟩)
      have h1 := hmin _ htop
      rw [Finset.card_erase_of_mem hxS] at h1
      have h2 := Finset.card_pos.mpr ⟨x, hxS⟩
      omega
    have htop : IntermediateField.adjoin (IntermediateField.adjoin F ((S.erase x : Finset K) : Set K))
        {x} = ⊤ := by
      rw [← IntermediateField.restrictScalars_eq_top_iff (K := F),
        IntermediateField.adjoin_adjoin_left, eq_top_iff, ← hS]
      apply IntermediateField.adjoin.mono
      intro y hy
      by_cases hyx : y = x
      · right; exact hyx
      · left; exact Finset.mem_erase.mpr ⟨hyx, hy⟩
    obtain ⟨D, hDx⟩ := exists_derivation (c := algebraMap F _ c)
      (by rw [← IsScalarTower.algebraMap_apply, hc]) hx htop
    refine ⟨D.restrictScalars ℤ, hDx, fun y hy hyx => ?_⟩
    have hyE : y ∈ IntermediateField.adjoin F ((S.erase x : Finset K) : Set K) :=
      IntermediateField.subset_adjoin F _ (Finset.mem_erase.mpr ⟨hyx, hy⟩)
    exact D.map_algebraMap (⟨y, hyE⟩ : IntermediateField.adjoin F ((S.erase x : Finset K) : Set K))
  choose! D hD1 hD0 using hD
  have hΦD : ∀ s : S, Φ (D s) = Pi.single s 1 := by
    intro s; ext t
    by_cases h : t = s
    · subst h; simp [Φ, hD1 _ t.2]
    · rw [Pi.single_eq_of_ne h]
      exact hD0 s s.2 t t.2 (fun e => h (Subtype.ext e))
  have hsurj : Function.Surjective Φ := by
    intro v
    refine ⟨∑ s : S, v s • D s, ?_⟩
    rw [map_sum]
    simp_rw [map_smul, hΦD]
    ext t
    simp [Finset.sum_apply, Pi.single_apply]
  rw [(LinearEquiv.ofBijective Φ ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe]

theorem finrank_eq_pow_tanDim {F K : Type} [Field F] [Field K] [Algebra F K] [CharP K p]
    [FiniteDimensional F K]
    (hpow : ∀ y : K, ∃ c : F, algebraMap F K c = y ^ p)
    (hrange : ∀ c : F, ∃ y : K, algebraMap F K c = y ^ p) :
    Module.finrank F K = p ^ ArtinAllFields.tanDim (RingHom.id K) := by
  classical
  have hex : ∃ n, ∃ S : Finset K, S.card = n ∧ IntermediateField.adjoin F (S : Set K) = ⊤ := by
    obtain ⟨t, ht⟩ := IntermediateField.fg_of_noetherian (⊤ : IntermediateField F K)
    exact ⟨t.card, t, rfl, ht⟩
  obtain ⟨S, hSc, hS⟩ := Nat.find_spec hex
  have hmin : ∀ T : Finset K, IntermediateField.adjoin F (T : Set K) = ⊤ → S.card ≤ T.card := by
    intro T hT; rw [hSc]; exact Nat.find_min' hex ⟨T, rfl, hT⟩
  rw [tanDim_id, finrank_derivation_of_min hpow hrange S hS hmin]
  exact finrank_eq_pow_of_min _ hpow S hS hmin rfl

theorem finiteDimensional_of_fFinite {K : Type} [Field K] [CharP K p] [ArtinAllFields.FFinite p K] :
    FiniteDimensional (frobenius K p).fieldRange K := by
  classical
  obtain ⟨n, s, hs⟩ := ArtinAllFields.RelPerf.exists_gens p K
  refine ⟨⟨Finset.univ.image s, ?_⟩⟩
  rw [Submodule.eq_top_iff']
  intro a
  obtain ⟨c, d, rfl⟩ := hs a
  rw [CharP.cast_eq_zero, zero_mul, add_zero]
  refine Submodule.sum_mem _ fun i _ => ?_
  have hmem : c i ^ p ∈ (frobenius K p).fieldRange := ⟨c i, frobenius_def _ _⟩
  have : c i ^ p * s i = (⟨c i ^ p, hmem⟩ : (frobenius K p).fieldRange) • s i := rfl
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

theorem finrank_frob (K : Type) [Field K] [CharP K p] [ArtinAllFields.FFinite p K] :
    Module.finrank (frobenius K p).fieldRange K = p ^ ArtinAllFields.tanDim (RingHom.id K) := by
  have := finiteDimensional_of_fFinite (p := p) (K := K)
  refine finrank_eq_pow_tanDim (fun y => ⟨⟨y ^ p, y, frobenius_def _ _⟩, rfl⟩) (fun c => ?_)
  obtain ⟨y, hy⟩ := c.2
  exact ⟨y, by rw [← frobenius_def, hy]; rfl⟩

end ArtinAllFieldsProofs.RTangent1
