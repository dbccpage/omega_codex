import Gln.ArtinConjecture.AllFieldsProofs.Selmer.LiftingObstruction.DeterminantLift
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LocalSurjectionJacobsonRadical
open IsLocalRing ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L

theorem isUnit_natCast_of_p {R : Type} [CommRing R] [IsLocalRing R] (p N : ℕ) (hp : p.Prime) (hN : ¬ p ∣ N)
    (hpm : ((p : ℕ) : R) ∈ maximalIdeal R) : IsUnit ((N : ℕ) : R) := by
  by_contra h
  have hNm : ((N : ℕ) : R) ∈ maximalIdeal R := h
  have hcop : Nat.Coprime p N := (Nat.Prime.coprime_iff_not_dvd hp).2 hN
  have hg := Nat.gcd_eq_gcd_ab p N
  rw [hcop.gcd_eq_one] at hg
  have h1 : (1 : R) = (p : R) * ((Nat.gcdA p N : ℤ) : R) + (N : R) * ((Nat.gcdB p N : ℤ) : R) := by
    have := congrArg (fun z : ℤ => (z : R)) hg
    push_cast at this
    exact this
  have : (1 : R) ∈ maximalIdeal R := by
    rw [h1]; exact add_mem (Ideal.mul_mem_right _ _ hpm) (Ideal.mul_mem_right _ _ hNm)
  exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 this)

theorem p_mem_max {p : ℕ} [Fact p.Prime] {E : PField p} (L : Dom E) (m : ℕ) :
    ((p : ℕ) : MvPowerSeries (Fin m) L) ∈ maximalIdeal (MvPowerSeries (Fin m) L) := by
  have hInts : ¬ IsUnit ((p : ℕ) : IntegerSubring₂ E) := by
    rintro ⟨u, hu⟩
    have h1 : ((u * u⁻¹ : (IntegerSubring₂ E)ˣ) : IntegerSubring₂ E) = 1 := by simp
    have hn : ‖(((p : ℕ) : IntegerSubring₂ E) : PadicAlgCl p)‖ < 1 := by
      have h := PadicAlgCl.norm_extends p ((p : ℕ) : ℚ_[p])
      rw [map_natCast] at h
      push_cast
      rw [h]; exact Padic.norm_p_lt_one
    have hv : ‖(((u⁻¹ : (IntegerSubring₂ E)ˣ) : IntegerSubring₂ E) : PadicAlgCl p)‖ ≤ 1 := (((u⁻¹ : (IntegerSubring₂ E)ˣ) : IntegerSubring₂ E)).2.2
    have e : ((((u : IntegerSubring₂ E) * ((u⁻¹ : (IntegerSubring₂ E)ˣ) : IntegerSubring₂ E)) : IntegerSubring₂ E) : PadicAlgCl p) = 1 := by
      rw [Units.mul_inv]; rfl
    rw [hu, Subring.coe_mul] at e
    have := congrArg norm e
    rw [norm_mul, norm_one] at this
    have hpos : 0 ≤ ‖(((p : ℕ) : IntegerSubring₂ E) : PadicAlgCl p)‖ := norm_nonneg _
    nlinarith
  have hL : ¬ IsUnit ((p : ℕ) : L.R) := by
    intro h
    apply hInts
    have : algebraMap (IntegerSubring₂ E) L.R ((p : ℕ) : IntegerSubring₂ E) = ((p : ℕ) : L.R) := map_natCast _ _
    rw [← this] at h
    exact isUnit_of_map_unit (algebraMap (IntegerSubring₂ E) L.R) _ h
  rw [mem_maximalIdeal, mem_nonunits_iff]
  intro h
  apply hL
  have := h.map (MvPowerSeries.constantCoeff (σ := Fin m) (R := L.R))
  simpa using this

end ArtinAllFieldsProofs.LocalSurjectionJacobsonRadical
