import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DiscreteValuationUnitLemmas
open PadicHodge

theorem disc_of_isDiscreteValuationRing {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {u : V}
    (hu : Irreducible u) (x : FractionRing V) : T.Disc u x := by
  by_cases hx : x = 0
  · exact Or.inl hx
  right
  obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors V) x
  have hb : (b : V) ≠ 0 := nonZeroDivisors.ne_zero b.2
  have ha : a ≠ 0 := by
    rintro rfl
    exact hx (by simp)
  obtain ⟨ka, wa, hwa⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hu
  obtain ⟨kb, wb, hwb⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb hu
  refine ⟨kb, ka, wa * wb⁻¹, ?_⟩
  have key : IsLocalization.mk' (FractionRing V) a b * algebraMap V (FractionRing V) (b : V) =
      algebraMap V (FractionRing V) a := IsLocalization.mk'_spec _ _ _
  have hwbU : IsUnit (algebraMap V (FractionRing V) (wb : V)) := (Units.isUnit wb).map _
  apply hwbU.mul_left_injective
  simp only
  rw [mul_assoc, ← map_mul, mul_comm (u ^ kb), ← hwb, key, ← map_mul, hwa]
  congr 1
  rw [Units.val_mul]
  have := wb.inv_mul
  linear_combination (-((wa : V) * u ^ ka)) * this

theorem not_isUnit_of_tiltNorm_lt_one {p : ℕ} [Fact p.Prime] {u : Fl p} (h : nF u < 1) : ¬ IsUnit u := by
  intro hu
  obtain ⟨v, hv⟩ := hu.map (PreTilt.untilt : Fl p →* PadicComplexIntegers₃ p)
  have h1 : ‖((v : PadicComplexIntegers₃ p) : ℂ_[p])‖ * ‖(((v⁻¹ : (PadicComplexIntegers₃ p)ˣ) : PadicComplexIntegers₃ p) : ℂ_[p])‖ = 1 := by
    rw [← norm_mul]
    have := congrArg (fun z : PadicComplexIntegers₃ p => ((z : PadicComplexIntegers₃ p) : ℂ_[p])) v.mul_inv
    rw [show ((v : PadicComplexIntegers₃ p) : ℂ_[p]) * (((v⁻¹ : (PadicComplexIntegers₃ p)ˣ) : PadicComplexIntegers₃ p) : ℂ_[p]) =
      (((v : PadicComplexIntegers₃ p) * ((v⁻¹ : (PadicComplexIntegers₃ p)ˣ) : PadicComplexIntegers₃ p) : PadicComplexIntegers₃ p) : ℂ_[p]) from rfl, this]
    simp
  have h2 : nF u = ‖((v : PadicComplexIntegers₃ p) : ℂ_[p])‖ := by
    show ‖((PreTilt.untilt u : PadicComplexIntegers₃ p) : ℂ_[p])‖ = _
    rw [← hv]
  have h3 := nOC (((v⁻¹ : (PadicComplexIntegers₃ p)ˣ) : PadicComplexIntegers₃ p))
  have h4 := norm_nonneg (((v⁻¹ : (PadicComplexIntegers₃ p)ˣ) : PadicComplexIntegers₃ p) : ℂ_[p])
  have h5 := norm_nonneg ((v : PadicComplexIntegers₃ p) : ℂ_[p])
  rw [h2] at h
  nlinarith

theorem isUnit_sub {R : Type} [CommRing R] {S : Subring R} [IsDomain S] [IsDiscreteValuationRing S]
    {ϖ : S} (hϖ : Irreducible ϖ) (hϖR : ¬ IsUnit (ϖ : R)) {y : S} (hy : IsUnit (y : R)) : IsUnit y := by
  by_contra hn
  have hm : y ∈ IsLocalRing.maximalIdeal S := (IsLocalRing.mem_maximalIdeal _).2 hn
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ, Ideal.mem_span_singleton'] at hm
  obtain ⟨c, hc⟩ := hm
  apply hϖR
  have e : (y : R) = (c : R) * (ϖ : R) := by rw [← hc]; rfl
  rw [e] at hy
  exact isUnit_of_mul_isUnit_right hy

theorem assoc_sub {R : Type} [CommRing R] [IsDomain R] {S : Subring R} [IsDomain S] [IsDiscreteValuationRing S]
    {ϖ : S} (hϖ : Irreducible ϖ) (hϖR : ¬ IsUnit (ϖ : R)) {y : S} (hy : Associated (y : R) (ϖ : R)) :
    Associated y ϖ := by
  obtain ⟨c, hc⟩ := hy
  have hmax := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ
  have hyn : ¬ IsUnit y := fun h => hϖR (by rw [← hc]; exact (h.map S.subtype).mul c.isUnit)
  have hm : y ∈ IsLocalRing.maximalIdeal S := (IsLocalRing.mem_maximalIdeal _).2 hyn
  rw [hmax, Ideal.mem_span_singleton'] at hm
  obtain ⟨d, hd⟩ := hm
  have hϖ0 : (ϖ : R) ≠ 0 := by
    intro h0
    exact hϖ.ne_zero (Subtype.ext h0)
  have hdU : IsUnit d := by
    by_contra hd'
    have hm' : d ∈ IsLocalRing.maximalIdeal S := (IsLocalRing.mem_maximalIdeal _).2 hd'
    rw [hmax, Ideal.mem_span_singleton'] at hm'
    obtain ⟨e, he⟩ := hm'
    apply hϖR
    have e1 : (y : R) = (e : R) * (ϖ : R) * (ϖ : R) := by rw [← hd, ← he]; rfl
    rw [e1] at hc
    have e2 : (ϖ : R) * ((e : R) * (ϖ : R) * (c : R)) = (ϖ : R) * 1 := by linear_combination hc
    have e3 := mul_left_cancel₀ hϖ0 e2
    exact IsUnit.of_mul_eq_one ((e : R) * (c : R)) (by linear_combination e3)
  exact Associated.symm ⟨hdU.unit, by rw [← hd, mul_comm]; rfl⟩

end ArtinAllFieldsProofs.DiscreteValuationUnitLemmas
