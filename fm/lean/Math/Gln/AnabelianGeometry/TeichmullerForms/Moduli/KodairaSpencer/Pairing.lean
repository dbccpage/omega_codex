import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Derivations

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli
open Rigidity WithZero

variable {k k' K K' F F' : Type} [Field k] [Field K] [Algebra k K] [Field F] [Algebra K F]

structure IsLiftAt (δ : Derivation k K K) (v : Place K F) (D : Derivation ℤ F F) : Prop where
  map_const : ∀ a, D (algebraMap K F a) = algebraMap K F (δ a)
  mem : ∀ f ∈ v.ring, D f ∈ v.ring

variable [CharZero K] [IsFunctionField K F] (δ : Derivation k K K) {x u t : F} {D D' : Derivation ℤ F F}

namespace KodairaSpencer

theorem eq_add (hc : ∀ c, D (algebraMap K F c) = D' (algebraMap K F c)) (hx : Transcendental K x) (f : F) :
    D f = D' f + derivative K x f * (D x - D' x) :=
  eq_add_of_sub_eq' (derivation_sub_eq (.id F) D (D' : F →+ F) (by simp [add_comm, mul_comm]) (fun c => (hc c).symm) hx f)

variable {δ} in
theorem expand_eq {G : Type} {n : ℕ} (φ : F →+* Series G n K) (hφ : ∀ c, φ (algebraMap K F c) = algebraMap K _ c)
    (hD : ∀ a, D (algebraMap K F a) = algebraMap K F (δ a)) (hx : Transcendental K x) {m : ℤ}
    (hm : ∀ i, Series.sheet i (φ x) = HahnSeries.single m 1) (f : F) :
    φ (D f) = Series.mapCoeff δ.toLinearMap.toAddMonoidHom (φ f) + φ (D x) * φ (derivative K x f) := by
  have h : Series.mapCoeff δ.toLinearMap.toAddMonoidHom (φ x) = 0 := by
    ext i j
    rw [Series.coeff_mapCoeff, Series.coeff_apply, hm]
    simp [HahnSeries.coeff_single, apply_ite δ]
  rw [← sub_eq_iff_eq_add', derivation_sub_eq φ D (Series.mapCoeff δ.toLinearMap.toAddMonoidHom)
    (Series.mapCoeff_mul (.id K) _ (by simp [add_comm, mul_comm])) (fun c => ?_) hx f, h, sub_zero, mul_comm]
  rw [hD, hφ, hφ]
  ext i j
  simp [Algebra.algebraMap_eq_smul_one, Series.coeff_one_eq, apply_ite δ]

end KodairaSpencer
open KodairaSpencer
variable [IsAlgClosed K]

variable {δ} in
theorem IsLiftAt.of_mem {v : Place K F} (hD : ∀ a, D (algebraMap K F a) = algebraMap K F (δ a))
    (ht : v.ord t = 1) (h : D t ∈ v.ring) : IsLiftAt δ v D := ⟨hD, fun _ => derivation_mem_of_uniformizer hD ht h⟩

theorem exists_isLiftAt (v : Place K F) : ∃ D, IsLiftAt δ v D := by
  obtain ⟨t, ht⟩ := v.exists_ord_eq_one
  obtain ⟨D, hD, h⟩ := exists_derivation_apply_eq δ (v.transcendental_of_ord_ne_zero (f := t) (by omega)) 0
  exact ⟨D, .of_mem hD ht (h ▸ zero_mem _)⟩

variable {δ} in
theorem IsLiftAt.iff_valuation_le {v : Place K F} (h : IsLiftAt δ v D') (hx : Transcendental K x)
    (hD : ∀ a, D (algebraMap K F a) = algebraMap K F (δ a)) :
    IsLiftAt δ v D ↔ v.valuation (D x - D' x) ≤ exp (-canonicalDivisor K x v) := by
  obtain ⟨t, ht⟩ := v.exists_ord_eq_one
  have ht' := v.transcendental_of_ord_ne_zero (f := t) (by omega)
  have hv : t ∈ v.ring := v.ord_nonneg_iff.1 (by omega)
  rw [eq_add (fun c => (hD c).trans (h.map_const c).symm) ht', add_sub_cancel_left, map_mul,
    v.valuation_eq_exp ((derivative_ne_zero_iff ht').2 hx), canonicalDivisor_apply x ht,
    mul_le_iff_le_one_right exp_pos, v.valuation_le_one_iff]
  exact ⟨fun h' => sub_mem (h'.mem t hv) (h.mem t hv), fun h' => .of_mem hD ht (by simpa using add_mem h' (h.mem t hv))⟩

omit [CharZero K] in variable {δ} in
theorem KodairaSpencer.finite_support {D : Place K F → Derivation ℤ F F} (hD : ∀ v, IsLiftAt δ v (D v)) (x u : F) :
    Function.HasFiniteSupport fun v : Place K F => v.residue x (D v x * u) := by
  refine ((Place.finite_ord_ne_zero K x).union (Place.finite_ord_ne_zero K u)).subset fun v hv => ?_
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
  have hx := v.ord_nonneg_iff.1 h.1.ge
  exact hv (v.residue_eq_zero_of_mem hx (mul_mem ((hD v).mem x hx) (v.ord_nonneg_iff.1 h.2.ge)))

def kodairaSpencer (x : F) : F →ₗ[K] K where
  toFun u := ∑ᶠ v : Place K F, v.residue x ((exists_isLiftAt δ v).choose x * u)
  map_add' a b := by
    have h := finite_support (fun v : Place K F => (exists_isLiftAt δ v).choose_spec) x
    simpa only [mul_add, map_add] using finsum_add_distrib (h a) (h b)
  map_smul' c a := by simp [mul_finsum]

variable {δ} in
theorem kodairaSpencer_eq (hu : u ∈ sections (2 • canonicalDivisor K x)) {D : Place K F → Derivation ℤ F F}
    (hD : ∀ v, IsLiftAt δ v (D v)) : kodairaSpencer δ x u = ∑ᶠ v : Place K F, v.residue x (D v x * u) := by
  refine finsum_congr fun v => ?_
  have h := (exists_isLiftAt δ v).choose_spec
  by_cases hx : Transcendental K x
  · rw [← sub_eq_zero, ← map_sub, ← sub_mul]
    refine v.residue_eq_zero ?_
    rw [map_mul]
    refine (mul_le_mul' (((hD v).iff_valuation_le hx h.map_const).1 h) (hu v)).trans ?_
    rw [← exp_add, two_nsmul, Finsupp.add_apply, neg_add_cancel_left]
  · obtain ⟨c, rfl⟩ := not_not.1 (mt transcendental_iff_notMem_range.2 hx)
    rw [h.map_const, (hD v).map_const]

theorem kodairaSpencer_change (hx : Transcendental K x) (y u : F) :
    kodairaSpencer δ y u = kodairaSpencer δ x (u * derivative K x y ^ 2) := by
  obtain ⟨D, hD, h₀⟩ := exists_derivation_apply_eq δ hx 0
  have h := fun v : Place K F => (exists_isLiftAt δ v).choose_spec
  rw [← zero_add (kodairaSpencer δ x _), ← finsum_residue K x (D y * u * derivative K x y)]
  refine (finsum_congr fun v => ?_).trans (finsum_add_distrib (finite_residue_ne_zero K _ _) (finite_support h _ _))
  rw [v.residue_eq hx y, eq_add (fun c => ((h v).map_const c).trans (hD c).symm) hx y, h₀, ← map_add]
  congr 1; ring

theorem mul_derivative_pow_mem_sections (hx : Transcendental K x) {y : F} (hy : Transcendental K y) {m : ℕ} :
    u * derivative K x y ^ m ∈ sections (m • canonicalDivisor K x) ↔ u ∈ sections (m • canonicalDivisor K y) := by
  simp only [mem_sections_smul_canonicalDivisor hx, mem_sections_smul_canonicalDivisor hy, mul_assoc, ← mul_pow,
    derivative_mul_derivative hx]

theorem kodairaSpencer_sum {ι : Type} [Fintype ι] (hu : u ∈ sections (2 • canonicalDivisor K x)) (c : ι → K)
    (δ' : ι → Derivation k K K) (h : ∀ a, δ a = ∑ i, c i * δ' i a) :
    kodairaSpencer δ x u = ∑ i, c i * kodairaSpencer (δ' i) x u := by
  choose D hD using fun i (v : Place K F) => exists_isLiftAt (δ' i) v
  have e (v f) : (∑ i, algebraMap K F (c i) • D i v) f = ∑ i, algebraMap K F (c i) * D i v f :=
    (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℤ) (A := F) (M := F)) _ _) f).trans (Finset.sum_apply ..)
  rw [kodairaSpencer_eq hu (D := fun v => ∑ i, algebraMap K F (c i) • D i v) fun v =>
    ⟨fun a => by simp only [e, h, (hD _ v).map_const, map_sum, map_mul],
      fun f hf => e v f ▸ sum_mem fun i _ => mul_mem (v.algebraMap_mem _) ((hD i v).mem f hf)⟩]
  simp only [e, fun i => kodairaSpencer_eq hu (hD i), mul_finsum, Finset.sum_mul, map_sum]
  simp only [← Algebra.smul_def, smul_mul_assoc, map_smul, smul_eq_mul]
  exact finsum_sum_comm _ _ fun i _ => (finite_support (hD i) x u).subset fun _ => right_ne_zero_of_mul

theorem kodairaSpencer_eq_zero_iff (hx : Transcendental K x) :
    (∀ u ∈ sections (2 • canonicalDivisor K x), kodairaSpencer δ x u = 0) ↔ ∃ D, ∀ v : Place K F, IsLiftAt δ v D := by
  refine ⟨fun h => ?_, fun ⟨D, hD⟩ u hu => (kodairaSpencer_eq hu hD).trans (finsum_residue ..)⟩
  obtain ⟨D₀, hD₀, h₀⟩ := exists_derivation_apply_eq δ hx 0
  have (v : Place K F) : ∃ D, IsLiftAt δ v D ∧ (D x ≠ 0 → v.ord x ≠ 0 ∨ canonicalDivisor K x v ≠ 0) := by
    obtain ⟨D, hD⟩ := exists_isLiftAt δ v
    by_cases! hv : v.ord x ≠ 0 ∨ canonicalDivisor K x v ≠ 0
    · exact ⟨D, hD, fun _ => hv⟩
    refine ⟨D₀, (hD.iff_valuation_le hx hD₀).2 ?_, fun h => (h h₀).elim⟩
    simpa [h₀, hv.2, v.valuation_le_one_iff] using hD.mem x (v.ord_nonneg_iff.1 hv.1.ge)
  choose D hD hs using this
  let a : Place K F →₀ F := .ofSupportFinite (D · x)
    (((Place.finite_ord_ne_zero K x).union (canonicalDivisor K x).hasFiniteSupport).subset hs)
  obtain ⟨f, hf⟩ := (mittagLeffler hx (-canonicalDivisor K x) a).2 fun u hu => by
    rw [sub_neg_eq_add, ← two_nsmul] at hu
    rw [← h u hu, kodairaSpencer_eq hu hD]
    refine (finsum_eq_sum_of_support_subset _ fun v hv => Finsupp.mem_support_iff.2 fun h => hv ?_).symm
    simp [h]
  obtain ⟨D', hD', rfl⟩ := exists_derivation_apply_eq δ hx f
  exact ⟨D', fun v => ((hD v).iff_valuation_le hx hD').2 (hf v)⟩

section unramified
variable {E : Type} [Field E] [Algebra K E] [IsFunctionField K E] [Algebra F E] [IsScalarTower K F E]
  (h : ∀ w : Place K E, w.ramificationIndex (IsScalarTower.toAlgHom K F E) = 1) (hx : Transcendental K x)
include h hx

theorem KodairaSpencer.algebraMap_mem_sections {m : ℕ} :
    algebraMap F E u ∈ sections (m • canonicalDivisor K (algebraMap F E x)) ↔
      u ∈ sections (m • canonicalDivisor K x) := by
  have e (w : Place K E) := canonicalDivisor_map (IsScalarTower.toAlgHom K F E) hx w
  simp only [h, Nat.cast_one, one_mul, add_left_inj, IsScalarTower.coe_toAlgHom'] at e
  rw [mem_sections, mem_sections, (Place.comap_surjective (IsScalarTower.toAlgHom K F E)).forall]
  simp [Place.ord_algebraMap_eq_mul, h, e]

theorem kodairaSpencer_algebraMap (hu : u ∈ sections (2 • canonicalDivisor K x)) :
    kodairaSpencer δ (algebraMap F E x) (algebraMap F E u) = Module.finrank F E * kodairaSpencer δ x u := by
  have := charZero_of_injective_algebraMap (algebraMap K E).injective
  let φ := IsScalarTower.toAlgHom K F E
  choose D hD using fun v : Place K F => exists_isLiftAt δ v
  have (w : Place K E) : ∃ D', IsLiftAt δ w D' ∧ D' (algebraMap F E x) = algebraMap F E (D (w.comap φ) x) := by
    obtain ⟨D', hD'⟩ := exists_derivation_extension (algebraMap F E).injective
      ((algebraMap F E : F →+ E).comp (D (w.comap φ))) (by simp [add_comm, mul_comm])
    obtain ⟨t, ht⟩ := (w.comap φ).exists_ord_eq_one
    refine ⟨D', .of_mem (t := algebraMap F E t) (fun a => ?_) (by rw [w.ord_algebraMap_eq_mul, h, ht]; rfl) ?_, hD' x⟩
    · simp only [IsScalarTower.algebraMap_apply K F E, hD']
      exact congrArg (algebraMap F E) ((hD _).map_const a)
    · rw [hD']
      exact (hD (w.comap φ)).mem t ((w.comap φ).ord_nonneg_iff.1 (by omega))
  choose D' hD' e using this
  have hf := finite_support hD x u
  rw [kodairaSpencer_eq ((algebraMap_mem_sections h hx).2 hu) hD', kodairaSpencer_eq hu hD]
  set r := fun v : Place K F => v.residue x (D v x * u)
  have e' (w : Place K E) : w.residue (algebraMap F E x) (D' w (algebraMap F E x) * algebraMap F E u) = r (w.comap φ) := by
    rw [e, ← map_mul]
    exact (Place.residue_map φ w _ _).trans (by rw [h, Nat.cast_one, one_mul])
  classical
  rw [finsum_congr e', finsum_eq_sum r hf, Finset.mul_sum, finsum_eq_sum_of_support_subset _
    (s := hf.toFinset.biUnion fun v => (v.finite_fibre φ).toFinset)
    fun w hw => Finset.mem_biUnion.2 ⟨w.comap φ, hf.mem_toFinset.2 hw, by simp⟩, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [← sum_ramificationIndex (E := E) v, Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun w hw => by rw [h, Nat.cast_one, one_mul, show w.comap φ = v by simpa using hw]
  · exact fun v _ v' _ hv => Finset.disjoint_left.2 fun w h₁ h₂ => hv (by simp at h₁ h₂; rw [← h₁, h₂])

end unramified

variable [Field k'] [Field K'] [Algebra k' K'] [IsAlgClosed K'] [CharZero K'] [Field F'] [Algebra K' F']
  [IsFunctionField K' F'] {σ : K ≃+* K'} {ε : F ≃+* F'} (hε : ∀ c, ε (algebraMap K F c) = algebraMap K' F' (σ c))
include hε

theorem KodairaSpencer.exists_placeEquiv : ∃ e : Place K' F' ≃ Place K F, ∀ v, (∀ f, v.ord (ε f) = (e v).ord f) ∧
    ∀ x f, v.residue (ε x) (ε f) = σ ((e v).residue x f) := by
  let e : Place K' F' ≃ Place K F :=
    { toFun v := ⟨v.ring.comap (ε : F →+* F'), fun h => v.ne_top (top_unique fun f _ => by
        simpa using h.ge (ValuationSubring.mem_top (ε.symm f))), fun c => by simpa [hε] using v.algebraMap_mem _⟩
      invFun v := ⟨v.ring.comap (ε.symm : F' →+* F), fun h => v.ne_top (top_unique fun f _ => by
        simpa using h.ge (ValuationSubring.mem_top (ε f))), σ.surjective.forall.2 fun c => by
          simpa [← hε] using v.algebraMap_mem c⟩
      left_inv v := by ext; simp
      right_inv v := by ext; simp }
  refine ⟨e, fun v => ?_⟩
  obtain ⟨t', ht'⟩ := v.exists_ord_eq_one
  obtain ⟨t, ht⟩ := (e v).exists_ord_eq_one
  obtain ⟨φ, hc, -, ho⟩ := v.exists_expansion ht'
  have h := (e v).order_map (φ.comp (ε : F →+* F')) (fun f hf => (ho _).symm ▸ v.ord_nonneg_iff.2 hf) ht
  simp only [RingHom.comp_apply, ho, RingHom.coe_coe] at h
  have h₁ : v.ord (ε t) = 1 := Int.eq_one_of_mul_eq_one_left
    (v.ord_nonneg_iff.2 ((e v).ord_nonneg_iff (f := t) |>.1 (by omega))) ((h (ε.symm t')).symm.trans (by simpa))
  simp only [h₁, mul_one] at h
  refine ⟨h, fun x f => (v.residue_eq_coeff φ hc ho _ _).trans ?_⟩
  exact ((e v).coeff_eq_mul_residue (ι := (σ : K →+* K')) (φ.comp (ε : F →+* F')) (by simp [hε, hc]) (e := 1)
    (by simp [ho, h]) x f).trans (by simp)

omit [CharZero K] [IsFunctionField K F] [CharZero K'] [IsFunctionField K' F'] in
theorem KodairaSpencer.transcendental_ringEquiv (hx : Transcendental K x) : Transcendental K' (ε x) :=
  transcendental_iff_notMem_range.2 fun ⟨c, hc⟩ =>
    transcendental_iff_notMem_range.1 hx ⟨σ.symm c, ε.injective (by simpa [hε])⟩

theorem KodairaSpencer.derivative_ringEquiv (hx : Transcendental K x) (f : F) :
    derivative K' (ε x) (ε f) = ε (derivative K x f) := by
  simpa [derivative_self (transcendental_ringEquiv hε hx)] using
    derivation_map (ε : F →+* F') (derivative K' (ε x)) (by simp [add_comm, mul_comm]) (by simp [hε]) hx f

theorem ringEquiv_mem_sections (hx : Transcendental K x) {m : ℕ} (hu : u ∈ sections (m • canonicalDivisor K x)) :
    ε u ∈ sections (m • canonicalDivisor K' (ε x)) := by
  obtain ⟨e, he⟩ := exists_placeEquiv hε
  refine (mem_sections_smul_canonicalDivisor (transcendental_ringEquiv hε hx)).2 fun v =>
    ε.surjective.forall.2 fun t ht => ?_
  rw [(he v).1] at ht
  rw [derivative_ringEquiv hε ((e v).transcendental_of_ord_ne_zero (by omega)), ← map_pow, ← map_mul,
    ← v.ord_nonneg_iff, (he v).1, Place.ord_nonneg_iff]
  exact (mem_sections_smul_canonicalDivisor hx).1 hu _ t ht

variable {δ} in
theorem kodairaSpencer_ringEquiv {δ' : Derivation k' K' K'} (hδ : ∀ c, δ' (σ c) = σ (δ c)) (hx : Transcendental K x)
    (hu : u ∈ sections (2 • canonicalDivisor K x)) : kodairaSpencer δ' (ε x) (ε u) = σ (kodairaSpencer δ x u) := by
  have := charZero_of_injective_algebraMap (algebraMap K' F').injective
  obtain ⟨e, he⟩ := exists_placeEquiv hε
  choose D hD using fun v : Place K F => exists_isLiftAt δ v
  have (v : Place K' F') : ∃ D' : Derivation ℤ F' F', ∀ f, D' (ε f) = ε (D (e v) f) :=
    exists_derivation_extension (η := (ε : F →+* F')) ε.injective ((ε : F →+ F').comp (D (e v)))
      (by simp [add_comm, mul_comm])
  choose D' hD' using this
  have h (v) : IsLiftAt δ' v (D' v) := by
    refine ⟨σ.surjective.forall.2 fun c => by rw [← hε, hD', (hD _).map_const, hε, hδ], ε.surjective.forall.2 fun f => ?_⟩
    simpa only [hD', ← Place.ord_nonneg_iff, (he v).1] using (hD (e v)).mem f
  rw [kodairaSpencer_eq (ringEquiv_mem_sections hε hx hu) h, kodairaSpencer_eq hu hD, ← finsum_comp_equiv e]
  simp only [hD', ← map_mul, (he _).2]
  exact (σ.toAddEquiv.map_finsum _).symm

end MainClauses.AnabelianReciprocity.Forms.Moduli
