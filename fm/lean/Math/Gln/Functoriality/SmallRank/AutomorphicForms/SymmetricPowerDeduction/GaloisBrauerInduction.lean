import Gln.Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.ParameterAlgebra
open NumberField
namespace SymmetricPowerDeduction.GlobalParameters₂
section
open Classical
variable {G Γ : Type} [Group G] [Group Γ]
noncomputable def extendCharacterByZero (H : Subgroup G) (χ : H →* ℂˣ) (g : G) : ℂ :=
  if h : g ∈ H then (χ ⟨_, h⟩ : ℂ) else 0
theorem indChar_eq (H : Subgroup G) (χ : H →* ℂˣ) (g : G) :
    indChar H χ g = ∑ᶠ x : G ⧸ H, extendCharacterByZero H χ (x.out⁻¹ * g * x.out) := rfl
theorem extendCharacterByZero_conj {H : Subgroup G} (χ : H →* ℂˣ) {y : G} (hy : y ∈ H) (a : G) :
    extendCharacterByZero H χ (y⁻¹ * a * y) = extendCharacterByZero H χ a := by
  by_cases h : a ∈ H
  · have h' : y⁻¹ * a * y ∈ H := H.mul_mem (H.mul_mem (H.inv_mem hy) h) hy
    have : (⟨_, h'⟩ : H) = (⟨y, hy⟩ : H)⁻¹ * ⟨a, h⟩ * ⟨y, hy⟩ := rfl
    rw [extendCharacterByZero, extendCharacterByZero, dif_pos h, dif_pos h', this, map_mul, map_mul, map_inv, inv_mul_cancel_comm]
  · have h' : y⁻¹ * a * y ∉ H := fun e => h (by
      simpa [mul_assoc] using H.mul_mem (H.mul_mem hy e) (H.inv_mem hy))
    rw [extendCharacterByZero, extendCharacterByZero, dif_neg h, dif_neg h']
theorem extendCharacterByZero_conj_eq_of_coset_eq {H : Subgroup G} (χ : H →* ℂˣ) {x y : G} (e : (x : G ⧸ H) = y) (g : G) :
    extendCharacterByZero H χ (x⁻¹ * g * x) = extendCharacterByZero H χ (y⁻¹ * g * y) := by
  rw [← extendCharacterByZero_conj χ (QuotientGroup.eq.1 e)]; congr 1; group

theorem indChar_comap (π : G →* Γ) (hπ : Function.Surjective π) (H : Subgroup Γ) (K : Subgroup G)
    (hK : ∀ g, g ∈ K ↔ π g ∈ H) (χ : H →* ℂˣ) (χ' : K →* ℂˣ)
    (e : ∀ g (h : g ∈ K), χ' ⟨g, h⟩ = χ ⟨π g, (hK g).1 h⟩) (g : G) :
    indChar K χ' g = indChar H χ (π g) := by
  have e0 : ∀ g, extendCharacterByZero K χ' g = extendCharacterByZero H χ (π g) := fun g => by
    by_cases h : g ∈ K
    · rw [extendCharacterByZero, extendCharacterByZero, dif_pos h, dif_pos ((hK g).1 h), e]
    · rw [extendCharacterByZero, extendCharacterByZero, dif_neg h, dif_neg (mt (hK g).2 h)]
  let f : G ⧸ K → Γ ⧸ H := fun x => (π x.out : Γ ⧸ H)
  have hf : Function.Bijective f := ⟨fun x y h => by
      rw [← x.out_eq', ← y.out_eq', QuotientGroup.eq, hK, map_mul, map_inv]
      exact QuotientGroup.eq.1 h, fun z => by
      obtain ⟨a, ha⟩ := hπ z.out
      refine ⟨a, ?_⟩
      rw [← z.out_eq', ← ha]
      refine QuotientGroup.eq.2 ?_
      rw [← map_inv, ← map_mul, ← hK, ← QuotientGroup.eq, QuotientGroup.out_eq']⟩
  rw [indChar_eq, indChar_eq, ← finsum_comp _ hf]
  refine finsum_congr fun x => ?_
  rw [e0, map_mul, map_mul, map_inv]
  exact extendCharacterByZero_conj_eq_of_coset_eq χ (QuotientGroup.out_eq' _).symm _

theorem sum_indChar [Fintype Γ] (H : Subgroup Γ) (χ : H →* ℂˣ) :
    ∑ g, indChar H χ g = if χ = 1 then (Fintype.card Γ : ℂ) else 0 := by
  have h1 : ∑ g, extendCharacterByZero H χ g = ∑ h : H, (χ h : ℂ) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (· ∈ H)))
      fun x _ hx => dif_neg (by simpa using hx), Finset.sum_subtype (p := (· ∈ H)) _ (by simp)]
    exact Finset.sum_congr rfl fun x _ => dif_pos x.2
  simp only [indChar_eq, finsum_eq_sum_of_fintype]
  rw [Finset.sum_comm]
  have h2 : ∀ x : Γ ⧸ H, ∑ g, extendCharacterByZero H χ (x.out⁻¹ * g * x.out) = ∑ h : H, (χ h : ℂ) := fun x => by
    rw [← h1]
    exact Fintype.sum_equiv ((Equiv.mulLeft x.out⁻¹).trans (Equiv.mulRight x.out)) _ _ fun _ => rfl
  simp only [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  split_ifs with h
  · subst h
    simp only [MonoidHom.one_apply, Units.val_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one]
    have := Subgroup.card_eq_card_quotient_mul_card_subgroup H
    simp only [Nat.card_eq_fintype_card] at this
    exact_mod_cast this.symm
  · have := sum_hom_units_eq_zero ((Units.coeHom ℂ).comp χ) fun e => h (by
      ext x; simpa using DFunLike.congr_fun e x)
    simp only [MonoidHom.comp_apply, Units.coeHom_apply] at this
    rw [this, mul_zero]
end

instance : IsGalois ℚ Om := by
  have := @IsAlgClosure.isGalois ℚ Om _ _ (AlgebraicClosure.instAlgebra ℚ) _ _
  convert this

theorem isOpen_absoluteGaloisSubgroup (K : TotallyRealSubfield) : IsOpen (GG K : Set (Om ≃ₐ[ℚ] Om)) :=
  have := K.fd; K.K.fixingSubgroup_isOpen

theorem exists_fixed (F₁ : TotallyRealSubfield) (H : Subgroup (Om ≃ₐ[ℚ] Om)) (h : GG F₁ ≤ H) :
    ∃ E : TotallyRealSubfield, E ≤ F₁ ∧ GG E = H := by
  have le : IntermediateField.fixedField H ≤ F₁.K := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup F₁.K]
    exact IntermediateField.fixedField_le h
  have := F₁.fd; have := F₁.tr
  have cl : IsClosed (H : Set (Om ≃ₐ[ℚ] Om)) :=
    H.isClosed_of_isOpen (Subgroup.isOpen_mono h (isOpen_absoluteGaloisSubgroup F₁))
  let _ := (IntermediateField.inclusion le).toRingHom.toAlgebra
  refine ⟨⟨IntermediateField.fixedField H, FiniteDimensional.of_injective
    (IntermediateField.inclusion le).toLinearMap (IntermediateField.inclusion_injective le),
    ?_⟩, le, InfiniteGalois.fixingSubgroup_fixedField ⟨H, cl⟩⟩
  have : Algebra.IsAlgebraic (IntermediateField.fixedField H) F₁.K :=
    Algebra.IsAlgebraic.tower_top (K := ℚ) _
  exact IsTotallyReal.of_algebra _ F₁.K

theorem le_of_absoluteGaloisSubgroup_le {F E : TotallyRealSubfield} (h : GG E ≤ GG F) : F ≤ E := by
  change F.K ≤ E.K
  rw [← InfiniteGalois.fixedField_fixingSubgroup F.K, ← InfiniteGalois.fixedField_fixingSubgroup E.K]
  exact IntermediateField.fixedField_le h

open Classical in
theorem brauerGal (hB : Brauer) {F F₁ : TotallyRealSubfield} (hg : Gal F F₁) : ∃ (I : Type) (_ : Fintype I)
    (n : I → ℤ) (E : I → TotallyRealSubfield) (h : ∀ i, F ≤ E i) (χ : ∀ i, GG (E i) →* ℂˣ),
    (∀ i, Gal (E i) F₁ ∧ Sol (E i) F₁ ∧ TrivOn (χ i) F₁) ∧
    (∀ g : GG F, ∑ i, (n i : ℂ) * indChar _ (chiOf (h i) (χ i)) g = 1) ∧
    ∑ i, n i * (if χ i = 1 then 1 else 0) = 1 := by
  let N := (GG F₁).subgroupOf (GG F)
  have : N.Normal := ⟨fun n hn g => hg.2 g g.2 n hn⟩
  have : CompactSpace (GG F) :=
    isCompact_iff_compactSpace.1 ((GG F).isClosed_of_isOpen (isOpen_absoluteGaloisSubgroup F)).isCompact
  have : Finite (GG F ⧸ N) :=
    N.quotient_finite_of_isOpen ((isOpen_absoluteGaloisSubgroup F₁).preimage continuous_subtype_val)
  obtain ⟨I, hI, n, H, χ, hs, hsum⟩ := hB (GG F ⧸ N)
  let π := QuotientGroup.mk' N
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective N
  have k1 : ∀ g : GG F, g.1 ∈ GG F₁ ↔ π g = 1 := fun g => (QuotientGroup.eq_one_iff (N := N) g).symm
  have ex : ∀ i, ∃ E : TotallyRealSubfield, E ≤ F₁ ∧ GG E = ((H i).comap π).map (GG F).subtype := fun i =>
    exists_fixed F₁ _ fun g hg' => ⟨⟨g, GG_antitone hg.1 hg'⟩, by
      change π _ ∈ H i
      rw [(k1 _).1 hg']; exact one_mem _, rfl⟩
  choose E hE eE using ex
  have le : ∀ i, GG (E i) ≤ GG F := fun i => eE i ▸ Subgroup.map_subtype_le _
  have mem : ∀ i (g : GG F), g.1 ∈ GG (E i) ↔ π g ∈ H i := fun i g => by
    rw [eE]; simp
  let p : ∀ i, GG (E i) →* H i := fun i =>
    (π.comp (Subgroup.inclusion (le i))).codRestrict _ fun g => (mem i _).1 g.2
  have ps : ∀ i, Function.Surjective (p i) := fun i y => by
    obtain ⟨g, e⟩ := hπ y
    exact ⟨⟨g, (mem i g).2 (e ▸ y.2)⟩, Subtype.ext e⟩
  have pk : ∀ i (g : GG (E i)), g.1 ∈ GG F₁ ↔ p i g = 1 := fun i g =>
    (k1 ⟨g, le i g.2⟩).trans ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩
  refine ⟨I, hI, n, E, fun i => le_of_absoluteGaloisSubgroup_le (le i), fun i => (χ i).comp (p i), fun i =>
    ⟨⟨hE i, fun g h => hg.2 g (le i h)⟩, ?_, fun g h => by simp [(pk i g).1 h]⟩, fun g => ?_, ?_⟩
  · obtain ⟨m, hm⟩ := (hs i).solvable
    refine ⟨m, fun g h => (pk i g).2 ?_⟩
    have := map_derivedSeries_le_derivedSeries (p i) m ⟨g, h, rfl⟩
    rwa [hm, Subgroup.mem_bot] at this
  · rw [← hsum (π g)]
    exact Finset.sum_congr rfl fun i _ => congrArg _
      (indChar_comap π hπ (H i) _ (mem i) (χ i) _ (fun _ _ => rfl) g)
  · have := Fintype.ofFinite (GG F ⧸ N)
    have h1 := Finset.sum_congr (s₁ := Finset.univ) rfl fun g _ => hsum g
    rw [Finset.sum_comm] at h1
    simp only [← Finset.mul_sum, sum_indChar, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one] at h1
    have h0 : (Fintype.card (GG F ⧸ N) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    have iff : ∀ i, (χ i).comp (p i) = 1 ↔ χ i = 1 := fun i =>
      ⟨fun e => (MonoidHom.cancel_right (ps i)).1 (e.trans (MonoidHom.one_comp _).symm),
        fun e => by rw [e, MonoidHom.one_comp]⟩
    apply Int.cast_injective (α := ℂ)
    apply mul_right_cancel₀ h0
    rw [Int.cast_one, one_mul, Int.cast_sum, Finset.sum_mul]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h1
    by_cases e : χ i = 1
    · rw [if_pos e, if_pos ((iff i).2 e)]; simp
    · rw [if_neg e, if_neg (mt (iff i).1 e)]; simp
end SymmetricPowerDeduction.GlobalParameters₂
