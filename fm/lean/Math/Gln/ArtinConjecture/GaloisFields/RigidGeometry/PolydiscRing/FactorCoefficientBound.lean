import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.IntermediateStatements
import Gln.ArtinConjecture.GaloisFields.RigidGeometry.PolydiscRing.IntegersNormal
set_option autoImplicit false
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace ArtinGaloisProofs.PointRingIrreducibility
variable {p : ℕ} [Fact p.Prime]

noncomputable def Ψ {E : Cf p} (d : ℕ) (π : Ql p) :
    MvPowerSeries (Fin d) E →+* MvPowerSeries (Fin d) (Ql p) :=
  (MvPowerSeries.rescale fun _ => π).comp (MvPowerSeries.map (algebraMap E (Ql p)))

theorem coeff_Ψ {E : Cf p} (d : ℕ) (π : Ql p) (f : MvPowerSeries (Fin d) E) (a : Fin d →₀ ℕ) :
    MvPowerSeries.coeff a (Ψ d π f) = π ^ (∑ i, a i) * ((MvPowerSeries.coeff a f : E) : Ql p) := by
  simp [Ψ, MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_map, Finsupp.prod_pow, Finset.prod_pow_eq_pow_sum]

theorem Ψ_inj {E : Cf p} (d : ℕ) {π : Ql p} (hπ : π ≠ 0) : Function.Injective (Ψ (E := E) d π) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  ext a
  have := congrArg (MvPowerSeries.coeff a) hf
  rw [coeff_Ψ, map_zero] at this
  have h2 := (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hπ)
  simpa using h2

theorem bound {E : Cf p} (fd : FiniteDimensional ℚ_[p] E) {d t : ℕ} (ht : 1 ≤ t) {A : CompleteNoetherianLocalAlgebra E}
    {ι : A.R →+* MvPowerSeries (Fin d) E} (hA : ArtinGalois.DeformationLinkStatements.IsPt E d t A ι) [IsDomain A.R]
    (Φ : A.R[X]) (hΦ : Φ.Monic) (f : (FractionRing A.R)[X]) (hf : f.Monic)
    (hd : f ∣ Φ.map (algebraMap A.R (FractionRing A.R))) (k : ℕ) (x y : A.R) (hy : y ≠ 0)
    (hxy : f.coeff k * algebraMap A.R _ y = algebraMap A.R _ x)
    (s : MvPowerSeries (Fin d) E) (hs : s * ι y = ι x) (a : Fin d →₀ ℕ) :
    ‖((MvPowerSeries.coeff a s : E) : Ql p)‖ ^ t * ‖(p : Ql p)‖ ^ (∑ i, a i) ≤ 1 := by
  obtain ⟨π, hπ⟩ := IsAlgClosed.exists_pow_nat_eq (p : Ql p) (by omega : 0 < t)
  have hnπ : ‖π‖ ^ t = ‖(p : Ql p)‖ := by rw [← norm_pow, hπ]
  have hπ1 : ‖π‖ ≤ 1 := by
    by_contra h
    push Not at h
    have : 1 < ‖π‖ ^ t := one_lt_pow₀ h (by omega)
    linarith [LocalLiftingRing.norm_l (l := p)]
  have hπ0 : π ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hπ
    exact LocalLiftingRing.l_ne (l := p) hπ.symm
  let E' : Cf p := E ⊔ IntermediateField.adjoin ℚ_[p] {π}
  have fd' : FiniteDimensional ℚ_[p] E' := by
    have : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] {π}) :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral π)
    exact IntermediateField.finiteDimensional_sup _ _
  have hπE : π ∈ E' := le_sup_right (a := E) (IntermediateField.mem_adjoin_simple_self ℚ_[p] π)
  have hEE : ∀ c : E, (c : Ql p) ∈ E' := fun c => le_sup_left (b := IntermediateField.adjoin ℚ_[p] {π}) c.2
  obtain ⟨hN, hIC⟩ := integers_isNoetherianRing_and_integrallyClosed E' fd'
  let mW : MvPowerSeries (Fin d) (OE E') →+* MvPowerSeries (Fin d) (Ql p) := MvPowerSeries.map (OE E').subtype
  have hmW : Function.Injective mW := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    ext n
    have := congrArg (MvPowerSeries.coeff n) hw
    simp only [mW, MvPowerSeries.coeff_map, map_zero] at this
    simpa using Subtype.ext this
  have mem : ∀ z, Ψ d π (ι z) ∈ mW.range := fun z => by
    refine ⟨fun n => ⟨MvPowerSeries.coeff n (Ψ d π (ι z)), ?_⟩, ?_⟩
    · rw [coeff_Ψ, LocalLiftingRing.mem_coefficientRing_iff]
      refine ⟨mul_mem (pow_mem hπE _) (hEE _), ?_⟩
      have hb := (hA.rng (ι z)).1 ⟨z, rfl⟩ n
      have hle : t * ∑ i, n i / t ≤ ∑ i, n i := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => Nat.mul_div_le (n i) t
      have h3 : ‖π‖ ^ (∑ i, n i) ≤ ‖(p : Ql p)‖ ^ (∑ i, n i / t) := by
        rw [← hnπ, ← pow_mul]; exact pow_le_pow_of_le_one (norm_nonneg _) hπ1 hle
      rw [norm_mul, norm_pow]
      calc ‖π‖ ^ (∑ i, n i) * _ ≤ ‖(p : Ql p)‖ ^ (∑ i, n i / t) * ‖((MvPowerSeries.coeff n (ι z) : E) : Ql p)‖ :=
            mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
        _ ≤ 1 := by rw [mul_comm]; exact hb
    · ext n
      simp only [mW]
      rfl
  have : IsIntegrallyClosed mW.range :=
    IsIntegrallyClosed.of_equiv (RingEquiv.ofBijective mW.rangeRestrict ⟨fun u v h => hmW (congrArg Subtype.val h),
      mW.rangeRestrict_surjective⟩)
  let φ : A.R →+* mW.range := ((Ψ d π).comp ι).codRestrict mW.range mem
  have hφ : Function.Injective φ := fun u v h => hA.inj (Ψ_inj d hπ0 (congrArg Subtype.val h))
  obtain ⟨f'', -, -, -, hc⟩ := gaussCoeff φ hφ Φ hΦ f hf hd
  have e := congrArg Subtype.val (hc k x y hxy)
  simp only [Subring.coe_mul, φ, RingHom.codRestrict_apply, RingHom.comp_apply] at e
  have hne : Ψ d π (ι y) ≠ 0 := fun h0 => hy (hA.inj (Ψ_inj d hπ0 (by rw [h0, map_zero, map_zero])))
  have e' : Ψ d π s = (f''.coeff k : MvPowerSeries (Fin d) (Ql p)) :=
    mul_right_cancel₀ hne (by rw [← map_mul, hs, e])
  obtain ⟨w, hw⟩ := (f''.coeff k).2
  have hca := congrArg (MvPowerSeries.coeff a) e'
  rw [coeff_Ψ, ← hw] at hca
  simp only [mW, MvPowerSeries.coeff_map, Subring.coe_subtype] at hca
  have h1 : ‖π‖ ^ (∑ i, a i) * ‖((MvPowerSeries.coeff a s : E) : Ql p)‖ ≤ 1 := by
    rw [← norm_pow, ← norm_mul, hca]; exact LocalLiftingRing.nle _
  have h2 := pow_le_one₀ (by positivity) h1 (n := t)
  rw [mul_pow, ← pow_mul, mul_comm (∑ i, a i) t, pow_mul, hnπ] at h2
  linarith

end ArtinGaloisProofs.PointRingIrreducibility
