import Gln.ArtinConjecture.GaloisFields.Algebra.PowerSeriesNormality.TensorRingHom
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.TensorReducedPrincipalKernel
open Polynomial

section
variable {A₀ R T : Type} [CommRing A₀] [CommRing R] [CommRing T] [Algebra A₀ T]
  (α : A₀ ≃+* PowerSeries R) (P : R[X]) {I : Ideal R} (hP : P.IsDistinguishedAt I) [IsAdicComplete I R]
  (hT : algebraMap A₀ T (α.symm (P : PowerSeries R)) = 0)
include hP hT

theorem fin_R [Module.Finite A₀ T] :
    letI : Algebra R T := ((algebraMap A₀ T).comp (α.symm.toRingHom.comp PowerSeries.C)).toAlgebra
    Module.Finite R T := by
  let _ : Algebra R T := ((algebraMap A₀ T).comp (α.symm.toRingHom.comp PowerSeries.C)).toAlgebra
  let χT : PowerSeries R →+* T := (algebraMap A₀ T).comp α.symm.toRingHom
  have hχC : χT.comp PowerSeries.C = algebraMap R T := rfl
  let x : T := χT PowerSeries.X
  have hPx : P.eval₂ (algebraMap R T) x = 0 := by
    rw [← hχC, ← ev χT P]; exact hT
  let θ : R[X] ⧸ Ideal.span {P} →+* T :=
    Ideal.Quotient.lift _ (Polynomial.eval₂RingHom (algebraMap R T) x) (fun a ha => by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      simp [hPx])
  let π : A₀ →+* R[X] ⧸ Ideal.span {P} :=
    hP.algEquivQuotient.symm.toRingEquiv.toRingHom.comp ((Ideal.Quotient.mk _).comp α.toRingHom)
  have hθπ : θ.comp π = algebraMap A₀ T := by
    ext a
    obtain ⟨q, hq⟩ := surj hP (α a)
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.1 hq
    have e1 : Ideal.Quotient.mk (Ideal.span {(P : PowerSeries R)}) (α a) = Ideal.Quotient.mk _ (q : PowerSeries R) :=
      Ideal.Quotient.eq.2 hq
    simp only [π, RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    rw [e1]
    erw [symm_mk hP q]
    simp only [θ, Ideal.Quotient.lift_mk, coe_eval₂RingHom]
    rw [← hχC, ← ev χT q]
    have : a = α.symm ((q : PowerSeries R) + s * (P : PowerSeries R)) := by
      rw [hs, add_sub_cancel, RingEquiv.symm_apply_apply]
    conv_rhs => rw [this]
    simp only [χT, RingHom.coe_comp, Function.comp_apply, map_add, map_mul]
    rw [hT, mul_zero, add_zero]; rfl
  have h1 : θ.Finite := by
    have : (θ.comp π).Finite := by rw [hθπ]; exact RingHom.finite_algebraMap.2 inferInstance
    exact RingHom.Finite.of_comp_finite this
  have h2 : (algebraMap R (R[X] ⧸ Ideal.span {P})).Finite :=
    RingHom.finite_algebraMap.2 hP.monic.finite_quotient
  have h3 : θ.comp (algebraMap R (R[X] ⧸ Ideal.span {P})) = algebraMap R T := by
    ext r
    change θ (Ideal.Quotient.mk _ (Polynomial.C r)) = _
    simp [θ]
  exact RingHom.finite_algebraMap.1 (h3 ▸ h1.comp h2)

theorem faith [NoZeroDivisors R] [NoZeroDivisors A₀] [IsDomain T] (g : A₀) (hg0 : g ≠ 0)
    (hgK : algebraMap A₀ T g = 0) (hK : (RingHom.ker (algebraMap A₀ T)).height ≤ 1)
    (u : PowerSeries R) (hu : IsUnit u) (hgP : α g = P * u) :
    letI : Algebra R T := ((algebraMap A₀ T).comp (α.symm.toRingHom.comp PowerSeries.C)).toAlgebra
    RingHom.ker (algebraMap R T) = ⊥ := by
  let _ : Algebra R T := ((algebraMap A₀ T).comp (α.symm.toRingHom.comp PowerSeries.C)).toAlgebra
  rw [eq_bot_iff]
  intro r hr
  rw [Ideal.mem_bot]
  by_contra hr0
  haveI : Nontrivial R := ⟨⟨r, 0, hr0⟩⟩
  have hr' : α.symm (PowerSeries.C r) ∈ RingHom.ker (algebraMap A₀ T) := hr
  haveI : (RingHom.ker (algebraMap A₀ T)).IsPrime := RingHom.ker_isPrime _
  haveI : (RingHom.ker (algebraMap A₀ T)).FiniteHeight :=
    Ideal.finiteHeight_iff_lt.2 (Or.inr (lt_of_le_of_lt hK (by simp)))
  have hmin : RingHom.ker (algebraMap A₀ T) ∈ (Ideal.span {g}).minimalPrimes :=
    Ideal.mem_minimalPrimes_of_height_le (by rw [Ideal.span_le, Set.singleton_subset_iff]; exact hgK)
      (hK.trans (Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hg0)))
  obtain ⟨y, hy, hxy⟩ := Ideal.exists_mul_mem_of_mem_minimalPrimes hmin hr'
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 hxy
  have hb' : α b * ((P : PowerSeries R) * u) = PowerSeries.C r * α y := by
    rw [← hgP, ← map_mul, hb, map_mul, RingEquiv.apply_symm_apply]
  obtain ⟨q, hq⟩ := surj hP (α y)
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.1 hq
  set q0 := q %ₘ P with hyp470
  have hq0 : ((q0 : R[X]) : PowerSeries R) = (q : PowerSeries R) - (P : PowerSeries R) * ((q /ₘ P : R[X]) : PowerSeries R) := by
    have := congrArg (fun z : R[X] => (z : PowerSeries R)) (Polynomial.modByMonic_add_div q P)
    simp only [Polynomial.coe_add, Polynomial.coe_mul] at this
    rw [← this]; ring
  have hmem : ((Polynomial.C r * q0 : R[X]) : PowerSeries R) ∈ Ideal.span {(P : PowerSeries R)} := by
    refine Ideal.mem_span_singleton'.2 ⟨α b * u - PowerSeries.C r * s - PowerSeries.C r * ((q /ₘ P : R[X]) : PowerSeries R), ?_⟩
    rw [Polynomial.coe_mul, Polynomial.coe_C, hq0]
    linear_combination hb' - (PowerSeries.C r) * hs
  have hdvd : P ∣ Polynomial.C r * q0 := by
    have h0 : hP.algEquivQuotient (Ideal.Quotient.mk _ (Polynomial.C r * q0)) = 0 := by
      rw [Polynomial.IsDistinguishedAt.algEquivQuotient_apply]
      exact Ideal.Quotient.eq_zero_iff_mem.2 hmem
    rw [map_eq_zero_iff _ hP.algEquivQuotient.injective, Ideal.Quotient.eq_zero_iff_mem] at h0
    exact Ideal.mem_span_singleton.1 h0
  have hz : Polynomial.C r * q0 = 0 := by
    refine Polynomial.eq_zero_of_dvd_of_degree_lt hdvd ?_
    rw [Polynomial.degree_C_mul hr0]
    exact Polynomial.degree_modByMonic_lt q hP.monic
  have hq00 : q0 = 0 := by
    rcases mul_eq_zero.1 hz with h | h
    · exact absurd (Polynomial.C_eq_zero.1 h) hr0
    · exact h
  apply hy
  rw [hq00, Polynomial.coe_zero] at hq0
  obtain ⟨v, hv⟩ := hu
  refine Ideal.mem_span_singleton'.2 ⟨α.symm ((s + ((q /ₘ P : R[X]) : PowerSeries R)) * ↑(v⁻¹)), ?_⟩
  apply α.injective
  rw [map_mul, RingEquiv.apply_symm_apply, hgP, ← hv]
  have : α y = (s + ((q /ₘ P : R[X]) : PowerSeries R)) * (P : PowerSeries R) := by
    linear_combination -hs - hq0
  rw [this]
  calc (s + ((q /ₘ P : R[X]) : PowerSeries R)) * ↑v⁻¹ * (↑P * ↑v)
      = (s + ((q /ₘ P : R[X]) : PowerSeries R)) * ↑P * (↑v⁻¹ * ↑v) := by ring
    _ = _ := by rw [Units.inv_mul, mul_one]

end

end ArtinGaloisProofs.TensorReducedPrincipalKernel
