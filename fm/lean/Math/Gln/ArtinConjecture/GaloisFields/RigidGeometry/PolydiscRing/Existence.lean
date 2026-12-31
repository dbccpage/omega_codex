import Gln.ArtinConjecture.GaloisFields.RigidGeometry.PolydiscRing.SubstitutionRange
set_option autoImplicit false
noncomputable section
open LocalLiftingRing LocalLiftingRing.A CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing MvPowerSeries

namespace ArtinGaloisProofs.PointPowerSeriesRing
variable {p : ℕ} [Fact p.Prime] (E : Cf p) {d : ℕ} (t : ℕ)

theorem ker_le (fd : FiniteDimensional ℚ_[p] E) (ht : 0 < t) :
    RingHom.ker (psi E t ht (d := d)) ≤ maximalIdeal (mvPowerSeriesCompleteLocal fd (Fin d ⊕ Fin d)).R := fun g hg => by
  by_contra h
  have hu : IsUnit g := by
    by_contra h'
    exact h h'
  have := hu.map (psi E t ht)
  rw [RingHom.mem_ker.1 hg] at this
  exact not_isUnit_zero this

def PolydiscModel (fd : FiniteDimensional ℚ_[p] E) (ht : 0 < t) : CompleteNoetherianLocalAlgebra E :=
  quotientCompleteLocal (mvPowerSeriesCompleteLocal fd (Fin d ⊕ Fin d)) (RingHom.ker (psi E t ht (d := d))) (ker_le E t fd ht)

def polydiscModelEmbedding (fd : FiniteDimensional ℚ_[p] E) (ht : 0 < t) : (PolydiscModel E t fd ht (d := d)).R →+* MvPowerSeries (Fin d) E :=
  RingHom.kerLift (psi E t ht)

theorem polydiscModelEmbedding_mk (fd : FiniteDimensional ℚ_[p] E) (ht : 0 < t) (g : MvPowerSeries (Fin d ⊕ Fin d) (OE E)) :
    polydiscModelEmbedding E t fd ht (Ideal.Quotient.mk _ g) = psi E t ht g := rfl

theorem isPt_Q (fd : FiniteDimensional ℚ_[p] E) (ht : 0 < t) :
    ArtinGalois.DeformationLinkStatements.IsPt E d t (PolydiscModel E t fd ht) (polydiscModelEmbedding E t fd ht) where
  inj := RingHom.kerLift_injective _
  lin o := by
    change psi E t ht (C o) = _
    rw [psi_C]
    rfl
  rng f := by
    rw [← range_psi E t ht f]
    constructor
    · rintro ⟨g, rfl⟩
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective g
      exact ⟨g, rfl⟩
    · rintro ⟨g, rfl⟩
      exact ⟨Ideal.Quotient.mk _ g, rfl⟩

theorem isPt_zero (fd : FiniteDimensional ℚ_[p] E) :
    ArtinGalois.DeformationLinkStatements.IsPt E d 0 (mvPowerSeriesCompleteLocal fd (Fin d)) (MvPowerSeries.map (toE E)) where
  inj f g h := MvPowerSeries.ext fun n => integers_toField_injective E (by
    have := congrArg (coeff n) h
    erw [coeff_map, coeff_map] at this
    exact this)
  lin o := by
    change MvPowerSeries.map (toE E) (C o) = _
    rw [map_C]
    rfl
  rng f := by
    simp only [Nat.div_zero, Finset.sum_const_zero, pow_zero, mul_one]
    constructor
    · rintro ⟨g, rfl⟩ a
      erw [coeff_map]
      exact nle _
    · intro h
      refine ⟨fun a => ⟨((coeff a f : E) : Ql p), mem_coefficientRing_iff.2 ⟨SetLike.coe_mem _, h a⟩⟩, ?_⟩
      exact MvPowerSeries.ext fun a => rfl

theorem exists_pt (fd : FiniteDimensional ℚ_[p] E) (t : ℕ) : ∃ A ι, ArtinGalois.DeformationLinkStatements.IsPt E d t A ι := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact ⟨_, _, isPt_zero E fd⟩
  · exact ⟨_, _, isPt_Q E t fd ht⟩

end ArtinGaloisProofs.PointPowerSeriesRing
