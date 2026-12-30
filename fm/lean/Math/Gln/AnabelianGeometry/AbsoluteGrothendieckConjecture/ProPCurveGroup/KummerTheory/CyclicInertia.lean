import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.PlaceStabilizer.ClosedSubgroup

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M] [Algebra (RatFunc k) M]
  [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
  {Ω : Type} [Field Ω] [Algebra M Ω] [Algebra k Ω] [IsScalarTower k M Ω]

omit [CharZero k] [IsAlgClosed k] [FiniteDimensional (RatFunc k) M] [IsScalarTower k (RatFunc k) M] in
theorem eq_of_algebraMap_mul_eq {a b : k} {r : Ω} (hr : r ≠ 0) (h : algebraMap k Ω a * r = algebraMap k Ω b * r) :
    a = b := (algebraMap k Ω).injective (mul_right_cancel₀ hr h)

theorem exists_isPrimitiveRoot_of_pos {n : ℕ} (hn : 0 < n) : ∃ c : k, IsPrimitiveRoot c n := by
  haveI : NeZero (n : k) := ⟨Nat.cast_ne_zero.2 hn.ne'⟩
  obtain ⟨ζ, hz⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic n k)
    (Polynomial.degree_cyclotomic_pos n _ hn).ne'
  exact ⟨ζ, Polynomial.isRoot_cyclotomic_iff.1 hz⟩

theorem exists_rootOfUnity_mul_of_pow_eq {n : ℕ} (hn : 0 < n) {r s : Ω} (hr0 : r ≠ 0) (hs : s ^ n = r ^ n) :
    ∃ ζ : k, ζ ^ n = 1 ∧ s = algebraMap k Ω ζ * r := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨c, hc⟩ := exists_isPrimitiveRoot_of_pos (k := k) hn
  have hz : (s / r) ^ n = 1 := by rw [div_pow, hs, div_self (pow_ne_zero _ hr0)]
  obtain ⟨i, -, hi⟩ := (hc.map_of_injective (algebraMap k Ω).injective).eq_pow_of_pow_eq_one hz
  refine ⟨c ^ i, by rw [← pow_mul, mul_comm, pow_mul, hc.pow_eq_one, one_pow], ?_⟩
  rw [map_pow, hi, div_mul_cancel₀ _ hr0]

theorem pow_apply_eq_algebraMap_pow_mul {γ : Ω ≃ₐ[M] Ω} {r : Ω} {c : k} (h : γ r = algebraMap k Ω c * r) (n : ℕ) :
    (γ ^ n) r = algebraMap k Ω (c ^ n) * r := by
  induction n with
  | zero => rw [pow_zero, pow_zero, map_one, one_mul]; rfl
  | succ n ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, algEquiv_fixes_constant, h, map_pow, map_pow, pow_succ, mul_assoc]

variable [IsGalois M Ω]

theorem stabiliser_cyclic_mod_open_subgroup {O : ValuationSubring Ω} {V : Place k M} (hO : O.comap (algebraMap M Ω) = V.1) {t : M}
    (ht : IsUnif V t) (N : Subgroup (Ω ≃ₐ[M] Ω)) (hN : IsOpen (N : Set (Ω ≃ₐ[M] Ω))) {r : Ω} {n : ℕ}
    (hn : 0 < n) (hr : r ^ n = algebraMap M Ω t) :
    ∃ (ν : Ω ≃ₐ[M] Ω) (ζ : k), stabilisesValuationRing O ν ∧ IsPrimitiveRoot ζ n ∧ ν r = algebraMap k Ω ζ * r ∧
      ∀ δ : Ω ≃ₐ[M] Ω, stabilisesValuationRing O δ → ∃ i : ℕ, δ⁻¹ * ν ^ i ∈ N ∧ δ r = algebraMap k Ω (ζ ^ i) * r := by
  have hk : ∀ c : k, algebraMap k Ω c ∈ O := fun c => by
    rw [IsScalarTower.algebraMap_apply k M Ω, ← ValuationSubring.mem_comap, hO]; exact V.2.1 c
  have ht0 : algebraMap M Ω t ≠ 0 := (map_ne_zero_iff _ (algebraMap M Ω).injective).2 ht.1
  have hr0 : r ≠ 0 := by
    rintro rfl; rw [zero_pow hn.ne'] at hr; exact ht0 hr.symm
  have htl : O.valuation (algebraMap M Ω t) < 1 := by
    have h := ht.2.1
    rw [← hO] at h
    exact (comap_valuation_lt_one_iff₆ _ O t).1 h
  have hU : (N : Set (Ω ≃ₐ[M] Ω)) ∩ {σ : Ω ≃ₐ[M] Ω | σ r = r} ∈ nhds (1 : Ω ≃ₐ[M] Ω) :=
    (hN.inter (open_eval (F := M) r fun w => w = r)).mem_nhds ⟨N.one_mem, rfl⟩
  rw [InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois] at hU
  obtain ⟨L, hL⟩ := hU
  have hrL : r ∈ L.toIntermediateField := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup L.toIntermediateField, IntermediateField.mem_fixedField_iff]
    exact fun σ hσ => (hL hσ).2
  obtain ⟨s, e, hs1, hs2, he1, -, hv, hj, hres, hP2, hP3, hP4⟩ := stabiliser_action_finite_level (k := k) hO ht L.toIntermediateField
  haveI : NeZero e := ⟨he1.ne'⟩
  obtain ⟨c, hc⟩ := exists_isPrimitiveRoot_of_pos (k := k) he1
  obtain ⟨ν, hν1, hν2⟩ := hP4 c hc.pow_eq_one
  obtain ⟨j, hjx⟩ := hj r hrL hr0
  have hu0 : O.valuation s ≠ 0 := (Valuation.ne_zero_iff _).2 hs2
  have hu1 : O.valuation s < 1 := by
    by_contra h
    have h' := one_le_pow₀ (n := e) (not_lt.1 h)
    rw [← hv] at h'
    exact absurd htl (not_lt.2 h')
  have hje : j * n = e := by
    apply zpow_right_injective₀ (lt_of_le_of_ne zero_le (Ne.symm hu0)) (ne_of_lt hu1)
    simp only
    rw [zpow_mul, ← hjx, zpow_natCast, ← map_pow, hr, zpow_natCast]
    exact hv
  have hepos : (0 : ℤ) < e := by exact_mod_cast he1
  have hnpos : (0 : ℤ) < n := by exact_mod_cast hn
  have hj0 : 0 < j := by nlinarith
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hj0.le
  have hej : e = j * n := by exact_mod_cast hje.symm
  have hsj : s ^ j ≠ 0 := pow_ne_zero _ hs2
  have hv1 : O.valuation (r / s ^ j) = 1 := by
    rw [map_div₀, map_pow, hjx, zpow_natCast, div_self (pow_ne_zero _ hu0)]
  obtain ⟨a, ha0, ha⟩ := hres _ (div_mem hrL (pow_mem hs1 j)) hv1
  have h3 := actsByConstant_mul hk (acts_unit hk hν1 ha0 ha) (actsByConstant_pow hk hν2 j)
  rw [one_mul, div_mul_cancel₀ _ hsj] at h3
  obtain ⟨ζ, -, hζ⟩ := exists_rootOfUnity_mul_of_pow_eq (k := k) hn hr0 (s := ν r) (by rw [← map_pow, hr, AlgEquiv.commutes])
  have h4 : ζ = c ^ j := by
    unfold actsByConstant at h3
    rw [hζ, mul_div_cancel_right₀ _ hr0] at h3
    exact eq_of_congruentToConstant_algebraMap hk h3
  refine ⟨ν, ζ, hν1, h4 ▸ hc.pow he1 hej, hζ, fun δ hδ => ?_⟩
  obtain ⟨b, hb1, hb2⟩ := hP2 δ hδ
  obtain ⟨i, -, hi⟩ := hc.eq_pow_of_pow_eq_one hb1
  have hb0 : b ≠ 0 := by rw [← hi]; exact pow_ne_zero _ (hc.ne_zero he1.ne')
  have hA := acts_npow hk hν1 hs2 hν2 i
  rw [hi] at hA
  have hC := acts_comp hk (stabilisesValuationRing_inv hδ) hs2 (actsByConstant_inv hk hδ hs2 hb0 hb2) hA
  rw [inv_mul_cancel₀ hb0] at hC
  have hνi : stabilisesValuationRing O (ν ^ i) := (valuationRingStabiliser O).pow_mem hν1 i
  have h5 := hL ((IntermediateField.mem_fixingSubgroup_iff _ _).2
    (hP3 _ (stabilisesValuationRing_mul (stabilisesValuationRing_inv hδ) hνi) hC))
  refine ⟨i, h5.1, ?_⟩
  have h6 : δ.symm ((ν ^ i) r) = r := h5.2
  rw [AlgEquiv.symm_apply_eq] at h6
  rw [← h6, pow_apply_eq_algebraMap_pow_mul hζ]

end
end AbsoluteGrothendieck.CurveSurfaceGroup
