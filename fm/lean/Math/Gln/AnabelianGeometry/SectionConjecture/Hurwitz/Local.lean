import Gln.AnabelianGeometry.SectionConjecture.Statement.ConstantReduction

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂.Hurwitz₂
open scoped IntermediateField

variable {k L : Type} [Field k] [Field L] [Algebra k L] {w : ValuationSubring L}

theorem ord_zero : ord w 0 = 0 := by
  unfold ord; split_ifs <;> simp

theorem ord_mul (h : IsDiscreteValuationRing w) {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    ord w (x * y) = ord w x + ord w y := by
  simp only [ord, dite_eq_left h, map_mul]
  rw [WithZero.log_mul (by simpa using hx) (by simpa using hy)]
  ring

theorem ord_pow (h : IsDiscreteValuationRing w) (x : L) (n : ℕ) : ord w (x ^ n) = n * ord w x := by
  simp only [ord, dite_eq_left h, map_pow, WithZero.log_pow]
  simp

theorem ord_inv (h : IsDiscreteValuationRing w) (x : L) : ord w x⁻¹ = -ord w x := by
  simp only [ord, dite_eq_left h, map_inv₀, WithZero.log_inv]

theorem mem_iff (h : IsDiscreteValuationRing w) (x : L) : x ∈ w ↔ 0 ≤ ord w x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [ord_zero]
  simp only [ord, dite_eq_left h, Left.nonneg_neg_iff]
  rw [WithZero.log_le_iff_le_exp (by simpa using hx), WithZero.exp_zero]
  constructor
  · intro hw
    exact (IsDiscreteValuationRing.maximalIdeal w).valuation_le_one (K := L) ⟨x, hw⟩
  · intro hw
    obtain ⟨a, rfl⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hw
    exact a.2

theorem ord_deriv (h : IsDiscreteValuationRing w) (hw : IsPlace k w) {π x d : L} {e : ℕ} (he : 0 < e) (hπ : ord w π = 1)
    (hD : KaehlerDifferential.D k L π ≠ 0)
    (hb : ∀ b ∈ w, ∃ c ∈ w, KaehlerDifferential.D k L b = c • KaehlerDifferential.D k L π)
    (hx : ord w x = e) (hd : KaehlerDifferential.D k L x = d • KaehlerDifferential.D k L π) (hd0 : d ≠ 0) :
    (e : ℤ) - 1 ≤ ord w d ∧ (CharZero k → ord w d = e - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, e = m + 1 := ⟨e - 1, by omega⟩
  have hπ0 : π ≠ 0 := by rintro rfl; simp [ord_zero] at hπ
  have hx0 : x ≠ 0 := by rintro rfl; rw [ord_zero] at hx; omega
  obtain ⟨u, rfl⟩ : ∃ u, x = u * π ^ (m + 1) := ⟨x / π ^ (m + 1), by field_simp⟩
  have hu0 : u ≠ 0 := left_ne_zero_of_mul hx0
  have hu : ord w u = 0 := by
    rw [ord_mul h hu0 (pow_ne_zero _ hπ0), ord_pow h, hπ] at hx
    omega
  have huw : u ∈ w := (mem_iff h u).2 hu.ge
  have hπw : π ∈ w := (mem_iff h π).2 (by omega)
  obtain ⟨c, hc, hcu⟩ := hb u huw
  have hdy : d = π ^ m * (π * c + ((m + 1 : ℕ) : L) * u) := by
    apply smul_left_injective L hD
    simp only
    rw [← hd, Derivation.leibniz, Derivation.leibniz_pow, hcu, ← Nat.cast_smul_eq_nsmul L, smul_smul, smul_smul, smul_smul,
      ← add_smul]
    congr 1
    simp only [Nat.add_sub_cancel]
    ring
  set y := π * c + ((m + 1 : ℕ) : L) * u with hy
  have hy0 : y ≠ 0 := by rintro h0; rw [h0, mul_zero] at hdy; exact hd0 hdy
  have hyw : y ∈ w := add_mem (mul_mem hπw hc) (mul_mem (natCast_mem w _) huw)
  have hod : ord w d = m + ord w y := by
    rw [hdy, ord_mul h (pow_ne_zero _ hπ0) hy0, ord_pow h, hπ, mul_one]
  have hy1 := (mem_iff h y).1 hyw
  refine ⟨by push_cast; omega, fun _ => ?_⟩
  by_contra hne
  have h1 : y * π⁻¹ ∈ w := by
    rw [mem_iff h, ord_mul h hy0 (inv_ne_zero hπ0), ord_inv h, hπ]
    push_cast at hne
    omega
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have h2 : u * π⁻¹ ∈ w := by
    have := mul_mem (hw.mem ((m + 1 : ℕ) : k)⁻¹) (sub_mem h1 hc)
    convert this using 1
    have : ((m + 1 : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [map_inv₀, map_natCast, hy]
    field_simp
    ring
  rw [mem_iff h, ord_mul h hu0 (inv_ne_zero hπ0), ord_inv h, hπ, hu] at h2
  omega

theorem map_ne_zero {F : Type} [Field F] [Algebra k F] [Algebra F L] [IsScalarTower k F L] [Algebra.IsSeparable F L]
    {ω : Ω[F⁄k]} (hω : ω ≠ 0) : KaehlerDifferential.map k k F L ω ≠ 0 := by
  have : Algebra.FormallyEtale F L := Algebra.FormallyEtale.of_isSeparable F L
  intro h0
  have h1 : KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k F L (1 ⊗ₜ ω) = 0 := by
    rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply, KaehlerDifferential.mapBaseChange_tmul, h0, smul_zero]
  rw [LinearEquiv.map_eq_zero_iff, Module.FaithfullyFlat.one_tmul_eq_zero_iff] at h1
  exact hω h1

theorem finrank_adjoin {F : Type} [Field F] [Algebra k F] [Algebra F L] [IsScalarTower k F L] (f : F) :
    Module.finrank k⟮algebraMap F L f⟯ L = Module.finrank k⟮f⟯ F * Module.finrank F L := by
  rw [Module.finrank_mul_finrank]
  have h : k⟮f⟯.map (IsScalarTower.toAlgHom k F L) = k⟮algebraMap F L f⟯ := by
    rw [IntermediateField.adjoin_map]; simp
  rw [← h]
  symm
  exact Algebra.finrank_eq_of_equiv_equiv (k⟮f⟯.equivMap (IsScalarTower.toAlgHom k F L)).toRingEquiv (RingEquiv.refl L)
    (by ext; rfl)

end SectionsAndComplements.FunctionField₂.Hurwitz₂
