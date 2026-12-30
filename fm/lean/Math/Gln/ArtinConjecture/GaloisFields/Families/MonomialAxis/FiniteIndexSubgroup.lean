import Gln.ArtinConjecture.GaloisFields.Families.MonomialAxis.LocalHom
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.rk_ax

theorem isUnit_natCast {p : ℕ} [Fact p.Prime] {u : ℕ} (hu : ¬ p ∣ u) : IsUnit (u : ℤ_[p]) := by
  by_contra h
  have h1 : (u : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := (IsLocalRing.mem_maximalIdeal _).2 h
  rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_natCast] at h1
  first
    | exact hu ((ZMod.natCast_zmod_eq_zero_iff_dvd u p).1 h1)
    | exact hu ((ZMod.natCast_eq_zero_iff u p).1 h1)

theorem exists_pow_mem {p : ℕ} [Fact p.Prime] {d : ℕ} (H : Subgroup (Multiplicative (Fin d → ℤ_[p])))
    [H.FiniteIndex] : ∃ n : ℕ, ∀ z, z ^ p ^ n ∈ H := by
  obtain ⟨e, u, hu, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Subgroup.FiniteIndex.index_ne_zero (H := H)) p
    (Fact.out : p.Prime).one_lt.ne'
  obtain ⟨v, hv⟩ := isUnit_natCast (p := p) hu
  refine ⟨e, fun z => ?_⟩
  have hmem : (Multiplicative.ofAdd (((v⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • z.toAdd)) ^ H.index ∈ H :=
    Subgroup.pow_index_mem H _
  convert hmem using 1
  rw [he]
  apply Multiplicative.toAdd.injective
  simp only [toAdd_pow, toAdd_ofAdd]
  have : ((p ^ e * u : ℕ) : ℤ_[p]) * ((v⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = ((p ^ e : ℕ) : ℤ_[p]) := by
    rw [Nat.cast_mul, mul_assoc, ← hv, Units.mul_inv, mul_one]
  rw [← Nat.cast_smul_eq_nsmul ℤ_[p], ← Nat.cast_smul_eq_nsmul ℤ_[p], smul_smul, this]

end ArtinGaloisProofs.rk_ax
