import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.Specialization.MaximalIdeals
import Gln.AnabelianGeometry.Foundations.Valuations.RingOverPlace.RankOne
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.Defs
noncomputable section
open Classical Polynomial IsLocalRing IntermediateField
namespace PadicSections.G.FunctionFieldLanglands.PurityRamificationValuation
theorem terms {Ω : Type} [Field Ω] (O : ValuationSubring Ω) (s : Finset ℕ) (t : ℕ → Ω)
    (ht : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → t j ≠ 0 → O.valuation (t i) ≠ O.valuation (t j)) : ∑ i ∈ s, t i ∈ O ↔ ∀ i ∈ s, O.valuation (t i) ≤ 1 := by
  refine ⟨fun h i hi => ?_, fun h => sum_mem fun i hi => (O.valuation_le_one_iff _).1 (h i hi)⟩
  obtain ⟨j, hj, hm⟩ := s.exists_max_image (fun i => O.valuation (t i)) ⟨i, hi⟩
  refine (hm i hi).trans ?_
  by_cases h0 : t j = 0
  · simp [h0]
  rw [← O.valuation_le_one_iff, O.valuation.map_sum_eq_of_lt hj] at h
  · exact h
  · intro i hi
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
    exact lt_of_le_of_ne (hm i hi.1) (ht i hi.1 j hj hi.2 h0)
theorem ram {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (O : ValuationSubring Ω) (l : ℕ) (hl : 0 < l) (y : Ω) (hy0 : y ≠ 0) (f : F)
    (hy : y ^ l = algebraMap F Ω f) (hv : ∀ (c : F) i, 0 < i → i < l → O.valuation (y ^ i) ≠ O.valuation (algebraMap F Ω c)) (σ : Ω ≃ₐ[F] Ω) :
    ∃ h : Ω ≃ₐ[F] Ω, h y = σ y ∧ (∀ a, h a ∈ O ↔ a ∈ O) ∧ ∀ a ∈ O, O.valuation (h a - a) < 1 := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  have hal : Algebra.IsAlgebraic F Ω := IsAlgClosure.isAlgebraic
  have hs : O.valuation (σ y) = O.valuation y := by
    rw [← pow_left_inj₀ zero_le zero_le hl.ne', ← map_pow, ← map_pow, ← map_pow, hy, σ.commutes]
  have vy : O.valuation y ≠ 0 := by simpa using hy0
  have d0 : ∀ (c c' : F) i j, i < j → j < l → O.valuation (algebraMap F Ω c) * O.valuation y ^ i = O.valuation (algebraMap F Ω c') * O.valuation y ^ j →
      c' = 0 ∧ c = 0 := fun c c' i j hij hj h => by
    by_cases h0 : c' = 0
    · simpa [h0, hy0] using h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hij.le
    refine (hv (c / c') d (by omega) (by omega) ?_).elim
    rw [pow_add, ← mul_assoc, mul_left_inj' (pow_ne_zero _ vy)] at h
    rw [map_div₀, map_div₀, h, map_pow, mul_div_cancel_left₀ _ (by simpa using h0)]
  have key : ∀ x : F⟮y⟯, (σ x ∈ O ↔ x.1 ∈ O) ∧ (x.1 ∈ O → O.valuation (σ x - x) < 1) := fun ⟨x, hx⟩ => by
    obtain ⟨c, rfl⟩ : ∃ c : ℕ → F, x = ∑ i ∈ Finset.range l, algebraMap F Ω (c i) * y ^ i := by
      have h1 : x ∈ F⟮y⟯.toSubalgebra := hx
      rw [adjoin_simple_toSubalgebra_of_isAlgebraic (hal.1 y), Algebra.adjoin_singleton_eq_range_aeval] at h1
      obtain ⟨p, rfl⟩ := h1
      have hm := monic_X_pow_sub_C f hl.ne'
      refine ⟨(p %ₘ (X ^ l - C f)).coeff, ?_⟩
      change aeval y p = _
      rw [← aeval_modByMonic_eq_self_of_root (q := X ^ l - C f) (by simp [hy]), aeval_eq_sum_range' (n := l)]
      · simp [Algebra.smul_def]
      · have := natDegree_modByMonic_lt p hm (fun h => by simpa [hl.ne'] using congrArg natDegree h)
        simpa using this
    have T : ∀ z : Ω, O.valuation z = O.valuation y → (∑ i ∈ Finset.range l, algebraMap F Ω (c i) * z ^ i ∈ O ↔
        ∀ i ∈ Finset.range l, O.valuation (algebraMap F Ω (c i)) * O.valuation y ^ i ≤ 1) := fun z hz => by
      rw [terms]
      · simp only [map_mul, map_pow, hz]
      · intro i hi j hj hij h0 h
        simp only [map_mul, map_pow, hz, Finset.mem_range] at h hi hj
        rcases lt_or_gt_of_ne hij with q | q
        · simp [(d0 _ _ _ _ q hj h).1] at h0
        · simp [(d0 _ _ _ _ q hi h.symm).2] at h0
    simp only [map_sum, map_mul, map_pow, AlgEquiv.commutes, T _ hs, T _ rfl, true_and]
    intro h
    rw [← Finset.sum_sub_distrib]
    refine O.valuation.map_sum_lt one_ne_zero fun i hi => ?_
    rcases Nat.eq_zero_or_pos i with rfl | q
    · simp
    have : O.valuation (algebraMap F Ω (c i)) * O.valuation y ^ i < 1 := lt_of_le_of_ne (h i hi) fun e =>
      one_ne_zero (d0 1 (c i) 0 i q (Finset.mem_range.1 hi) (by simp [e])).2
    exact (O.valuation.map_sub_lt (by simpa [hs] using this) (by simpa using this))
  have : Algebra.IsAlgebraic F⟮y⟯ Ω := Algebra.IsAlgebraic.tower_top (K := F) _
  have : IsAlgClosure F⟮y⟯ Ω := ⟨inferInstance, inferInstance⟩
  obtain ⟨ρ, hρ⟩ := SpecializationValuationComparison.conj (L := F⟮y⟯) (O.comap (σ : Ω →+* Ω)) O fun x => (key x).1
  let k := σ * ρ.restrictScalars F
  have h1 : ∀ a, k a ∈ O ↔ a ∈ O := hρ
  have h2 : ∀ x : F⟮y⟯, k x = σ x := fun x => congrArg σ (ρ.commutes x)
  have hres : ∀ a : O, residue O a = 0 ↔ O.valuation a.1 < 1 := fun a => by
    rw [residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  obtain ⟨n, a1, a2⟩ := SpecializationValuationComparison.surj (L := F⟮y⟯) O (residue O) ((residue O).comp ((k : Ω →+* Ω).restrict O O fun x hx => (h1 x).2 hx)) hres
    (fun a => (hres _).trans (SpecializationValuationComparison.lt_of (k : Ω →+* Ω) h1 _)) (fun c hc => by
      rw [eq_comm, ← sub_eq_zero, RingHom.comp_apply, ← map_sub, hres]
      have := (key c).2 hc
      rw [← h2] at this; exact this)
  refine ⟨k * n.restrictScalars F, (congrArg k (n.commutes (AdjoinSimple.gen F y))).trans (h2 _), fun a => (h1 _).trans (a1 a), fun a ha => ?_⟩
  have := a2 ⟨a, ha⟩ ((a1 a).2 ha)
  rw [← sub_eq_zero, RingHom.comp_apply, ← map_sub, hres] at this; exact this
theorem val {D F : Type} [CommRing D] [IsDomain D] [WfDvdMonoid D] [Field F] [Algebra D F] [IsFractionRing D F] (π : D) (hπ : Prime π) :
    ∃ V : ValuationSubring F, (∀ a, algebraMap D F a ∈ V) ∧ (∀ a, ¬ π ∣ a → V.valuation (algebraMap D F a) = 1) ∧ V.valuation (algebraMap D F π) < 1 ∧
      ∀ a : F, a ≠ 0 → ∃ k : ℤ, V.valuation a = V.valuation (algebraMap D F π) ^ k := by
  have inj := IsFractionRing.injective D F
  have nz : ∀ a, ¬ π ∣ a → algebraMap D F a ≠ 0 := fun a h e => h (((map_eq_zero_iff _ inj).1 e).symm ▸ dvd_zero _)
  have p0 : algebraMap D F π ≠ 0 := (map_ne_zero_iff _ inj).2 hπ.ne_zero
  have nm : ∀ {a b}, ¬ π ∣ a → ¬ π ∣ b → ¬ π ∣ a * b := fun h h' e => (hπ.dvd_or_dvd e).elim h h'
  have dec : ∀ x : F, x ≠ 0 → ∃ (k : ℤ) (a b : D), ¬ π ∣ a ∧ ¬ π ∣ b ∧ x * algebraMap D F b = algebraMap D F π ^ k * algebraMap D F a := fun x hx => by
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := D) x
    obtain ⟨i, a, h1, rfl⟩ := WfDvdMonoid.max_power_factor (show a ≠ 0 by rintro rfl; simp at hx) hπ.irreducible
    obtain ⟨j, b, h2, rfl⟩ := WfDvdMonoid.max_power_factor (nonZeroDivisors.ne_zero hb) hπ.irreducible
    refine ⟨i - j, a, b, h1, h2, ?_⟩
    have := nz b h2
    simp only [map_mul, map_pow, zpow_sub₀ p0, zpow_natCast]; field_simp
  let V : ValuationSubring F :=
    { carrier := {x | ∃ a b, ¬ π ∣ b ∧ x * algebraMap D F b = algebraMap D F a}
      one_mem' := ⟨1, 1, hπ.not_dvd_one, one_mul _⟩
      zero_mem' := ⟨0, 1, hπ.not_dvd_one, by simp⟩
      mul_mem' := fun ⟨a, b, h, e⟩ ⟨a', b', h', e'⟩ => ⟨a * a', b * b', nm h h', by rw [map_mul, map_mul, ← e, ← e']; ring⟩
      add_mem' := fun ⟨a, b, h, e⟩ ⟨a', b', h', e'⟩ => ⟨a * b' + a' * b, b * b', nm h h', by rw [map_add, map_mul, map_mul, map_mul, ← e, ← e']; ring⟩
      neg_mem' := fun ⟨a, b, h, e⟩ => ⟨-a, b, h, by rw [map_neg, ← e]; ring⟩
      mem_or_inv_mem' := fun x => by
        by_cases hx : x = 0
        · exact Or.inl ⟨0, 1, hπ.not_dvd_one, by simp [hx]⟩
        obtain ⟨k, a, b, h1, h2, e⟩ := dec x hx
        obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
        · exact Or.inl ⟨π ^ n * a, b, h2, by simpa using e⟩
        · refine Or.inr ⟨π ^ n * b, a, h1, ?_⟩
          rw [zpow_neg, zpow_natCast] at e
          rw [map_mul, map_pow]; field_simp at e ⊢; linear_combination -e }
  have m : ∀ a, algebraMap D F a ∈ V := fun a => ⟨a, 1, hπ.not_dvd_one, by simp⟩
  have u : ∀ a, ¬ π ∣ a → V.valuation (algebraMap D F a) = 1 := fun a h => (SpecializationValuationComparison.eq_iff _ _).2 ⟨m a, by
    rw [SpecializationValuationComparison.lt_iff, not_or, not_not]; exact ⟨nz a h, 1, a, h, by simp [nz a h]⟩⟩
  refine ⟨V, m, u, (SpecializationValuationComparison.lt_iff _ _).2 (Or.inr fun ⟨a, b, h, e⟩ => h ⟨a, inj ?_⟩), fun x hx => ?_⟩
  · rw [map_mul, ← e]; field_simp
  · obtain ⟨k, a, b, h1, h2, e⟩ := dec x hx
    exact ⟨k, by simpa [u a h1, u b h2] using congrArg V.valuation e⟩
theorem div (k : Type) [Field k] {D Ω : Type} [CommRing D] [IsDomain D] [WfDvdMonoid D] [Algebra k D] [Field Ω] [IsAlgClosed Ω] [Algebra D Ω] [FaithfulSMul D Ω]
    [Algebra.IsAlgebraic D Ω] {l : ℕ} (hl : l.Prime) (π w : D) (j : ℕ) (hπ : Prime π) (hw : ¬ π ∣ w) (hj : ¬ l ∣ j) (y : Ω) (hy : y ^ l = algebraMap D Ω (π ^ j * w))
    (σ : Ω ≃ₐ[D] Ω) : ∃ (O : ValuationSubring Ω) (h : Ω ≃ₐ[D] Ω), IsClosedEquicharRankOneValuedField Ω O ∧ (∀ a, algebraMap D Ω a ∈ O) ∧ h y = σ y ∧ (∀ a, h a ∈ O ↔ a ∈ O) ∧
      ∀ a ∈ O, O.valuation (h a - a) < 1 := by
  letI := FractionRing.liftAlgebra D Ω
  have := FractionRing.isScalarTower_liftAlgebra D Ω
  set F := FractionRing D
  have : Algebra.IsAlgebraic F Ω := Algebra.IsAlgebraic.extendScalars (IsFractionRing.injective D _)
  have : IsAlgClosure F Ω := ⟨inferInstance, inferInstance⟩
  obtain ⟨V, m, u, p1, hd⟩ := val (F := F) π hπ
  obtain ⟨O, hO⟩ := SpecializationValuationComparison.ext_ex (algebraMap F Ω) V
  have p0 : algebraMap D F π ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective D F)).2 hπ.ne_zero
  have v0 : 0 < V.valuation (algebraMap D F π) := by simpa [pos_iff_ne_zero] using p0
  have hm : ∀ a, algebraMap D Ω a ∈ O := fun a => by rw [IsScalarTower.algebraMap_apply D F Ω, hO]; exact m a
  have y0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow hl.ne_zero, eq_comm, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective D Ω)] at hy
    exact mul_ne_zero (pow_ne_zero _ hπ.ne_zero) (by rintro rfl; simp at hw) hy
  rw [IsScalarTower.algebraMap_apply D F Ω] at hy
  obtain ⟨h, h1, h2⟩ := ram O l hl.pos y y0 _ hy (fun c i i0 il e => by
      have c0 : c ≠ 0 := by rintro rfl; simp [y0] at e
      obtain ⟨n, hn⟩ := hd c c0
      have : O.valuation (algebraMap F Ω (algebraMap D F (π ^ j * w) ^ i / c ^ l)) = 1 := by
        rw [map_div₀, map_pow, map_pow, ← hy, map_div₀, map_pow _ (algebraMap F Ω c), ← e, ← map_pow, ← pow_mul, ← pow_mul, mul_comm, div_self (by simp [y0])]
      rw [SpecializationValuationComparison.eq_of _ hO, map_div₀, div_eq_one_iff_eq (by simp [c0])] at this
      simp only [map_mul, map_pow, u w hw, hn, mul_one] at this
      simp only [← zpow_natCast, ← zpow_mul] at this
      have h3 : (l : ℤ) ∣ (j * i : ℕ) := ⟨n, by rw [mul_comm (l : ℤ), ← (zpow_right_inj₀ v0 p1.ne).1 this]; simp⟩
      exact ((Nat.Prime.dvd_mul hl).1 (Int.natCast_dvd_natCast.1 h3)).elim hj (Nat.not_dvd_of_pos_of_lt i0 il))
    (AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) fun x => by
      obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := D) x
      simp [← IsScalarTower.algebraMap_apply])
  refine ⟨O, h.restrictScalars D, ⟨inferInstance, ?_, GrdNineADropBasic_res_algClosed O, exists_pow_mem_span_of_mem_maximalIdeal V O (by ext x; exact hO x) _ hd, ?_⟩, hm, h1, h2⟩
  · rintro rfl
    exact ((SpecializationValuationComparison.lt_iff _ _).1 p1).elim p0 fun h => h ((hO _).1 trivial)
  · let i := ((algebraMap D Ω).codRestrict O hm).comp (algebraMap k D)
    have := charP_of_injective_ringHom (O.subtype.comp i).injective (ringChar k)
    have := charP_of_injective_ringHom ((residue O).comp i).injective (ringChar k)
    rw [ringChar.eq Ω (ringChar k), ringChar.eq (ResidueField O) (ringChar k)]
end PadicSections.G.FunctionFieldLanglands.PurityRamificationValuation
