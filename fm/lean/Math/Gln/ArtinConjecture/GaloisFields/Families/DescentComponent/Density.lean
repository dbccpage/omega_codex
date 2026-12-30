import Gln.ArtinConjecture.GaloisFields.Families.DescentComponent.ComponentPrime
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
open NumberField Filter Polynomial
noncomputable section
namespace ArtinGaloisProofs.DescentMinimalPrime
open ArtinGalois.Fam ArtinGalois.Fam.SubfieldDescentStep ArtinGalois.Fam.DescentMinimalPrime
open DworkFamily.St (Fld Ql AbsGaloisRat Gal)

section Pt1
variable {B : Base} {D1 D2 : Datum B} {c : Coef B} {H : Type} (C : Cx D1 c H)
  (lm : bS D1 c →+* WeightDiamondIwasawaAlgebra D1 c) (hlm : ∀ s x, IsLimS D1 c s x ↔ lm s = x)
  (T2 : Cmp D2 c) (τT : bT D2 c →+* bT D1 c) (Θ : bT D1 c →+* bT D1 c)
  (Q : Ideal ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C ⧸ DescentLimitClosureIdeal C lm hlm T2 τT))
  (zq : (ArtinGaloisProofs.F8F_rec.base lm hlm).X C ⧸ DescentLimitClosureIdeal C lm hlm T2 τT →+* Ql B.p)

theorem apply_mk_pi0_eq_zero_of_mem_Qb (hQz : Q ≤ RingHom.ker zq) (t : bT D1 c) (ht : t ∈ Qb C lm hlm T2 τT Θ Q) :
    zq (Ideal.Quotient.mk _ (pi0 C lm hlm (Θ t))) = 0 :=
  RingHom.mem_ker.1 (hQz ((mem_Qb_iff_mk_mem C lm hlm T2 τT Θ Q t).1 ht))

theorem exists_factor_descentComponentPrime (lsurj : Function.Surjective lm) (hS : WeightRingProperties) (h61 : OccurringPointsClosed) (hC : C.FamilyComplexHypotheses)
    (hΘY : ∀ y ∈ LimitsOfDescents T2 τT, y.comp Θ ∈ LimitsOfDescents T2 τT) [Q.IsPrime] (y : bT D1 c →+* Ql B.p)
    (hy : Qb C lm hlm T2 τT Θ Q ≤ RingHom.ker y) :
    ∃ x : (ArtinGaloisProofs.F8F_rec.base lm hlm).X C ⧸ DescentComponentPrime C lm hlm T2 τT Θ Q →+* Ql B.p,
      x.comp ((Ideal.Quotient.mk _).comp (pi0 C lm hlm)) = y := by
  have hsurj : Function.Surjective ((Ideal.Quotient.mk (DescentComponentPrime C lm hlm T2 τT Θ Q)).comp (pi0 C lm hlm)) :=
    Ideal.Quotient.mk_surjective.comp (pi0_surj C lm hlm lsurj)
  have hker : ∀ t ∈ RingHom.ker ((Ideal.Quotient.mk (DescentComponentPrime C lm hlm T2 τT Θ Q)).comp (pi0 C lm hlm)), y t = 0 := by
    intro t ht
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
      pi0_mem_descentComponentPrime C lm hlm T2 τT Θ Q lsurj hS h61 hC hΘY] at ht
    exact hy ht
  let e := RingHom.quotientKerEquivOfSurjective hsurj
  refine ⟨(Ideal.Quotient.lift _ y hker).comp e.symm.toRingHom, RingHom.ext fun t => ?_⟩
  have : e.symm (((Ideal.Quotient.mk (DescentComponentPrime C lm hlm T2 τT Θ Q)).comp (pi0 C lm hlm)) t) = Ideal.Quotient.mk _ t := by
    rw [RingEquiv.symm_apply_eq]; rfl
  simp only [RingHom.comp_apply] at this ⊢
  simp only [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, this, Ideal.Quotient.lift_mk]

theorem exists_twistedPoint_descentComponentPrime_le_ker (lsurj : Function.Surjective lm) (hS : WeightRingProperties) (h61 : OccurringPointsClosed) (hC : C.FamilyComplexHypotheses)
    (hΘY : ∀ y ∈ LimitsOfDescents T2 τT, y.comp Θ ∈ LimitsOfDescents T2 τT) (hQz : Q ≤ RingHom.ker zq) :
    ∃ ψ1 : (ArtinGaloisProofs.F8F_rec.base lm hlm).X C →+* Ql B.p,
      ψ1.comp (pi0 C lm hlm) = ((zq.comp (Ideal.Quotient.mk _)).comp (pi0 C lm hlm)).comp Θ ∧
      DescentComponentPrime C lm hlm T2 τT Θ Q ≤ RingHom.ker ψ1 := by
  have hker : ∀ t ∈ RingHom.ker (pi0 C lm hlm), (((zq.comp (Ideal.Quotient.mk _)).comp (pi0 C lm hlm)).comp Θ) t = 0 :=
    fun t ht => apply_mk_pi0_eq_zero_of_mem_Qb C lm hlm T2 τT Θ Q zq hQz t (mem_Qb_of_pi0_eq_zero C lm hlm T2 τT Θ Q hS h61 hC hΘY t ht)
  let e := RingHom.quotientKerEquivOfSurjective (pi0_surj C lm hlm lsurj)
  let ψ1 := (Ideal.Quotient.lift _ _ hker).comp e.symm.toRingHom
  have hψ : ∀ t, ψ1 (pi0 C lm hlm t) = (((zq.comp (Ideal.Quotient.mk _)).comp (pi0 C lm hlm)).comp Θ) t := by
    intro t
    have : e.symm (pi0 C lm hlm t) = Ideal.Quotient.mk _ t := by rw [RingEquiv.symm_apply_eq]; rfl
    simp only [ψ1, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, this,
      Ideal.Quotient.lift_mk]
  refine ⟨ψ1, RingHom.ext hψ, fun u hu => ?_⟩
  obtain ⟨t, ht, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ (pi0_surj C lm hlm lsurj)).1 hu
  rw [RingHom.mem_ker, hψ]
  exact apply_mk_pi0_eq_zero_of_mem_Qb C lm hlm T2 τT Θ Q zq hQz t ht

end Pt1

section Dense
variable {B : Base} {D1 D2 : Datum B} {c : Coef B} {H : Type} (C : Cx D1 c H)
  (lm : bS D1 c →+* WeightDiamondIwasawaAlgebra D1 c) (hlm : ∀ s x, IsLimS D1 c s x ↔ lm s = x)
  (T2 : Cmp D2 c) (τT : bT D2 c →+* bT D1 c) (Θ Θ' : bT D1 c →+* bT D1 c)
  (Q : Ideal ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C ⧸ DescentLimitClosureIdeal C lm hlm T2 τT))

theorem limits_dense_descentComponentPrime [Q.IsPrime] (lsurj : Function.Surjective lm) (hS : WeightRingProperties) (h61 : OccurringPointsClosed) (hC : C.FamilyComplexHypotheses)
    (hΘY : ∀ y ∈ LimitsOfDescents T2 τT, y.comp Θ ∈ LimitsOfDescents T2 τT) (hΘ'Y : ∀ y ∈ LimitsOfDescents T2 τT, y.comp Θ' ∈ LimitsOfDescents T2 τT)
    (hΘΘ' : ∀ t, Θ (Θ' t) = t) (hΘ'Θ : ∀ t, Θ' (Θ t) = t)
    (hQm : Q ∈ minimalPrimes ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C ⧸ DescentLimitClosureIdeal C lm hlm T2 τT))
    (u : (ArtinGaloisProofs.F8F_rec.base lm hlm).X C ⧸ DescentComponentPrime C lm hlm T2 τT Θ Q)
    (hu : ∀ (χ : Arith D1) (x : (ArtinGaloisProofs.F8F_rec.base lm hlm).X C ⧸ DescentComponentPrime C lm hlm T2 τT Θ Q →+* Ql B.p) Fs,
      IsOfFinOrder χ.μ → LimOf χ (x.comp ((Ideal.Quotient.mk _).comp (pi0 C lm hlm))) Fs →
      (∀ᶠ n in NatHyperfilter₂, ∀ w : RamanujanSelberg.Pl D1.K, ¬ D1.LiesAbovePlaceSet₂ (D1.P ∪ D1.AuxiliaryPlaceSet₂ n) w → UnrAt w (Fs n)) → x u = 0) : u = 0 := by
  classical
  haveI := X_noeth C lm hlm hC
  haveI := isPrime_Qb C lm hlm T2 τT Θ Q
  obtain ⟨sb, hsbQ, hsb⟩ := exists_avoid (X := (ArtinGaloisProofs.F8F_rec.base lm hlm).X C ⧸ DescentLimitClosureIdeal C lm hlm T2 τT) ⊥ Q (by exact hQm)
  obtain ⟨s0, hs0⟩ := (Ideal.Quotient.mk_surjective.comp (pi0_surj C lm hlm lsurj)) sb
  simp only [Function.comp_apply] at hs0
  obtain ⟨t, rfl⟩ := (Ideal.Quotient.mk_surjective.comp (pi0_surj C lm hlm lsurj)) u
  simp only [Function.comp_apply]
  rw [Ideal.Quotient.eq_zero_iff_mem, pi0_mem_descentComponentPrime C lm hlm T2 τT Θ Q lsurj hS h61 hC hΘY]
  have hs1 : Θ' s0 ∉ Qb C lm hlm T2 τT Θ Q := by
    rw [mem_Qb_iff_mk_mem, hΘΘ', hs0]; exact hsbQ
  have hall : ∀ y ∈ LimitsOfDescents T2 τT, y (Θ' s0 * t) = 0 := by
    intro y hy
    rw [map_mul]
    by_cases hyQ : Qb C lm hlm T2 τT Θ Q ≤ RingHom.ker y
    · obtain ⟨x, hx⟩ := exists_factor_descentComponentPrime C lm hlm T2 τT Θ Q lsurj hS h61 hC hΘY y hyQ
      obtain ⟨⟨χ, hμ, Fs, hlim, hun⟩, -⟩ := hy
      have h0 := hu χ x Fs hμ (by rw [hx]; exact hlim) hun
      have : y t = 0 := by
        rw [← hx, RingHom.comp_apply]; exact h0
      rw [this, mul_zero]
    · obtain ⟨ψ, hψ⟩ := exists_lift_of_descentLimit C lm hlm T2 τT hS h61 hC (hΘ'Y y hy)
      have hψJ : ∀ a ∈ DescentLimitClosureIdeal C lm hlm T2 τT, ψ a = 0 := fun a ha =>
        (mem_descentLimitClosureIdeal C lm hlm T2 τT a).1 ha ψ (by rw [hψ]; exact hΘ'Y y hy)
      let ψb := Ideal.Quotient.lift _ ψ hψJ
      haveI : (RingHom.ker ψb).IsPrime := RingHom.ker_isPrime ψb
      have hnQ : ¬ Q ≤ RingHom.ker ψb := by
        intro hle
        apply hyQ
        intro t' ht'
        have h1 := hle ((mem_Qb_iff_mk_mem C lm hlm T2 τT Θ Q t').1 ht')
        rw [RingHom.mem_ker, Ideal.Quotient.lift_mk] at h1
        have h2 := RingHom.congr_fun hψ (Θ t')
        rw [RingHom.comp_apply, h1, RingHom.comp_apply, hΘ'Θ] at h2
        exact h2.symm
      have hsbP := hsb (RingHom.ker ψb) inferInstance bot_le hnQ
      rw [← hs0, RingHom.mem_ker, Ideal.Quotient.lift_mk] at hsbP
      have h3 := RingHom.congr_fun hψ s0
      rw [RingHom.comp_apply, hsbP, RingHom.comp_apply] at h3
      rw [← h3, zero_mul]
  exact ((isPrime_Qb C lm hlm T2 τT Θ Q).mem_or_mem (mem_Qb_of_forall_eq_zero C lm hlm T2 τT Θ Q hS h61 hC hΘY _ hall)).resolve_left hs1

end Dense
end ArtinGaloisProofs.DescentMinimalPrime
