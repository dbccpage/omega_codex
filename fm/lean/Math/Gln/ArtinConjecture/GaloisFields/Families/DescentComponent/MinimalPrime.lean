import Gln.ArtinConjecture.GaloisFields.Families.DescentComponent.PowerRoots
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.EtaleComponent
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.PowerRootsTransitivity
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.CoefficientIntegrality
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.ComponentUniqueness
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
open NumberField Filter Polynomial
noncomputable section
namespace ArtinGaloisProofs.DescentMinimalPrime
open ArtinGalois.Fam ArtinGalois.Fam.SubfieldDescentStep ArtinGalois.Fam.DescentMinimalPrime
open DworkFamily.St (Fld Ql AbsGaloisRat Gal)

theorem sm_eq_self_of_norm_eq_self {B : Base} {D : Datum B} {K1 K2 : Fld} [NumberField K1] [NumberField K2] {h1 : D.kF ≤ K1}
    {h12 : K1 ≤ K2} {h2 : K2 ≤ D.K} (L : DatumLiesOver (D.sub K1 h1 (h12.trans h2)) (D.sub K2 (h1.trans h12) h2)) (c : Coef B)
    (hν : ∀ g, L.ν g = g) (x : WeightDiamondIwasawaAlgebra D c) : L.sm c x = x := by
  have e : (⟨L.ν, L.cont⟩ : ContinuousMonoidHom (WeightGroup D × Dg D) (WeightGroup D × Dg D)) = ContinuousMonoidHom.id _ :=
    ContinuousMonoidHom.ext fun g => hν g
  show (ArtinSoluble.Iwasawa.push c.O ⟨L.ν, L.cont⟩).toRingHom (ArtinSoluble.Iwasawa.mapCoeff _ (RingHom.id c.O) x) = x
  erw [ArtinSoluble.Iwasawa.mapCoeff_id]
  show ArtinSoluble.Iwasawa.push c.O ⟨L.ν, L.cont⟩ x = x
  erw [e, ArtinSoluble.Iwasawa.push_id]


section Sub
variable {B : Base} {D : Datum B} {c : Coef B} {K1 K2 : Fld} [NumberField K1] [NumberField K2] {h1 : D.kF ≤ K1}
  {h12 : K1 ≤ K2} {h2 : K2 ≤ D.K} {H : Type} (C : Cx (D.sub K1 h1 (h12.trans h2)) c H)
  (lm : bS (D.sub K1 h1 (h12.trans h2)) c →+* WeightDiamondIwasawaAlgebra (D.sub K1 h1 (h12.trans h2)) c)
  (hlm : ∀ s x, IsLimS (D.sub K1 h1 (h12.trans h2)) c s x ↔ lm s = x)
  (T2 : Cmp (D.sub K2 (h1.trans h12) h2) c)
  (τT : bT (D.sub K2 (h1.trans h12) h2) c →+* bT (D.sub K1 h1 (h12.trans h2)) c)

theorem iota_algebraMap_eq_mk_JX (L : DatumLiesOver (D.sub K1 h1 (h12.trans h2)) (D.sub K2 (h1.trans h12) h2))
    (τ : ∀ n, AbstractLevelHeckeAlgebra (D.sub K2 (h1.trans h12) h2) c n →+* AbstractLevelHeckeAlgebra (D.sub K1 h1 (h12.trans h2)) c n) (hτ : IsBaseChangeHeckeMap L τ τT)
    (hsm : ∀ x, L.sm c x = x) (lm2 : bS (D.sub K2 (h1.trans h12) h2) c →+* WeightDiamondIwasawaAlgebra (D.sub K2 (h1.trans h12) h2) c)
    (lsurj2 : Function.Surjective lm2) (hlm2 : ∀ s x, IsLimS (D.sub K2 (h1.trans h12) h2) c s x ↔ lm2 s = x)
    (a : WeightDiamondIwasawaAlgebra (D.sub K2 (h1.trans h12) h2) c) :
    j0 C lm hlm T2 τT (algebraMap (WeightDiamondIwasawaAlgebra (D.sub K2 (h1.trans h12) h2) c) T2.A a) =
      Ideal.Quotient.mk (DescentLimitClosureIdeal C lm hlm T2 τT)
        (algebraMap (ArtinGaloisProofs.F8F_rec.base lm hlm).A ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C) a) := by
  obtain ⟨s', hs'⟩ := lsurj2 a
  have hl2 : IsLimS _ c s' a := (hlm2 s' a).2 hs'
  rw [← T2.compat s' a hl2, j0_pi]
  obtain ⟨s1, hs1, hl1⟩ := hτ.2.1 s' a hl2
  rw [hs1, pi0_levelwiseAlgebraMap, (hlm s1 _).1 hl1, hsm]


theorem z_props (hS : WeightRingProperties) (h61 : OccurringPointsClosed) (hC0 : C.FamilyComplexHypotheses)
    (zq : (ArtinGaloisProofs.F8F_rec.base lm hlm).X C ⧸ DescentLimitClosureIdeal C lm hlm T2 τT →+* Ql B.p) (x2 : T2.A →+* Ql B.p)
    (hzx : zq.comp (j0 C lm hlm T2 τT) = x2)
    (hιc : ∀ a : WeightDiamondIwasawaAlgebra (D.sub K2 (h1.trans h12) h2) c, j0 C lm hlm T2 τT (algebraMap (WeightDiamondIwasawaAlgebra (D.sub K2 (h1.trans h12) h2) c) T2.A a) =
      Ideal.Quotient.mk (DescentLimitClosureIdeal C lm hlm T2 τT) (algebraMap (ArtinGaloisProofs.F8F_rec.base lm hlm).A ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C) a))
    (χ2 : Arith (D.sub K2 (h1.trans h12) h2)) (hχ2 : χ2.IsOrigin) (hov2 : LiesOverCharacter χ2 (x2.comp T2.π))
    (χ0 : Arith (D.sub K1 h1 (h12.trans h2))) (hχ0 : χ0.IsOrigin)
    (lm2 : bS (D.sub K2 (h1.trans h12) h2) c →+* WeightDiamondIwasawaAlgebra (D.sub K2 (h1.trans h12) h2) c)
    (lsurj2 : Function.Surjective lm2) (hlm2 : ∀ s x, IsLimS (D.sub K2 (h1.trans h12) h2) c s x ↔ lm2 s = x) :
    (∀ t, (∀ y ∈ LimitsOfDescents T2 τT, y t = 0) → ((zq.comp (Ideal.Quotient.mk _)).comp (pi0 C lm hlm)) t = 0) ∧
    ((zq.comp (Ideal.Quotient.mk _)).comp (pi0 C lm hlm)).comp τT = x2.comp T2.π ∧
    C.OccursInDegree (D.sub K1 h1 (h12.trans h2)).β ((zq.comp (Ideal.Quotient.mk _)).comp (pi0 C lm hlm)) ∧
    LiesOverCharacter χ0 ((zq.comp (Ideal.Quotient.mk _)).comp (pi0 C lm hlm)) := by
  refine ⟨fun t ht => ?_, RingHom.ext fun t => ?_, ?_, ?_⟩
  · have : pi0 C lm hlm t ∈ DescentLimitClosureIdeal C lm hlm T2 τT := (pi0_mem_descentLimitClosureIdeal C lm hlm T2 τT hS h61 hC0 t).2 ht
    simp only [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 this, map_zero]
  · simp only [RingHom.comp_apply]
    rw [← j0_pi, ← RingHom.comp_apply zq, hzx]
  · exact ArtinGaloisProofs.F8F_rec.occurs_of_supportIdeal_le_ker C h61 hC0 _ ((zq.comp (Ideal.Quotient.mk _)).comp (Ideal.Quotient.mk _))
      fun u hu => by simp [Ideal.Quotient.eq_zero_iff_mem.2 hu]
  · obtain ⟨fS, hfS, hx2⟩ := hov2
    have hEv : EvSr χ0 fS := by
      refine ⟨hfS.1, fun g => ?_, hfS.2.2⟩
      have h := hfS.2.1 g
      rw [hχ2.1, hχ2.2] at h
      rw [hχ0.1, hχ0.2]
      exact h
    refine ⟨fS, hEv, fun s x hsx => ?_⟩
    obtain ⟨s', hs'⟩ := lsurj2 x
    have hl2 : IsLimS _ c s' x := (hlm2 s' x).2 hs'
    have h1 := hx2 s' x hl2
    have h2 : ((zq.comp (Ideal.Quotient.mk _)).comp (pi0 C lm hlm)) (levelwiseAlgebraMap _ c s) = x2 (T2.π (levelwiseAlgebraMap _ c s')) := by
      show zq (Ideal.Quotient.mk _ (pi0 C lm hlm (levelwiseAlgebraMap _ c s))) = x2 (T2.π (levelwiseAlgebraMap _ c s'))
      rw [pi0_levelwiseAlgebraMap, (hlm s x).1 hsx, T2.compat s' x hl2, ← hzx, RingHom.comp_apply]
      exact (congrArg zq (hιc x)).symm
    exact h2.trans h1

end Sub

section Core
variable {B : Base} {D : Datum B} {c : Coef B} {K1 K2 : Fld} [NumberField K1] [NumberField K2] {h1 : D.kF ≤ K1}
  {h12 : K1 ≤ K2} {h2 : K2 ≤ D.K} {H : Type} (C : Cx (D.sub K1 h1 (h12.trans h2)) c H)
  (lm : bS (D.sub K1 h1 (h12.trans h2)) c →+* WeightDiamondIwasawaAlgebra (D.sub K1 h1 (h12.trans h2)) c)
  (hlm : ∀ s x, IsLimS (D.sub K1 h1 (h12.trans h2)) c s x ↔ lm s = x)
  (T2 : Cmp (D.sub K2 (h1.trans h12) h2) c)
  (τT : bT (D.sub K2 (h1.trans h12) h2) c →+* bT (D.sub K1 h1 (h12.trans h2)) c)
  (Θ Θ' : bT (D.sub K1 h1 (h12.trans h2)) c →+* bT (D.sub K1 h1 (h12.trans h2)) c)
  (Q : Ideal ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C ⧸ DescentLimitClosureIdeal C lm hlm T2 τT))
  (zq : (ArtinGaloisProofs.F8F_rec.base lm hlm).X C ⧸ DescentLimitClosureIdeal C lm hlm T2 τT →+* Ql B.p)

theorem core_pre [CanP] (hUp : Up) (h63u : SimplePointUniqueComponent) (hS : WeightRingProperties) (lsurj : Function.Surjective lm) (hC0 : C.FamilyComplexHypotheses) [Q.IsPrime]
    (hQc : Q.comap (j0 C lm hlm T2 τT) = ⊥) (hQz : Q ≤ RingHom.ker zq)
    (hιc : ∀ a : WeightDiamondIwasawaAlgebra (D.sub K2 (h1.trans h12) h2) c, j0 C lm hlm T2 τT (algebraMap (WeightDiamondIwasawaAlgebra (D.sub K2 (h1.trans h12) h2) c) T2.A a) =
      Ideal.Quotient.mk (DescentLimitClosureIdeal C lm hlm T2 τT) (algebraMap (ArtinGaloisProofs.F8F_rec.base lm hlm).A ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C) a))
    (hιinj : Function.Injective (algebraMap (WeightDiamondIwasawaAlgebra (D.sub K2 (h1.trans h12) h2) c) T2.A))
    (hΘS : Θ.comp (levelwiseAlgebraMap _ c) = levelwiseAlgebraMap _ c) (hΘY : ∀ y ∈ LimitsOfDescents T2 τT, y.comp Θ ∈ LimitsOfDescents T2 τT)
    (hsimp1 : C.Simple (D.sub K1 h1 (h12.trans h2)).β (((zq.comp (Ideal.Quotient.mk _)).comp (pi0 C lm hlm)).comp Θ)) :
    ∃ ψ1 : (ArtinGaloisProofs.F8F_rec.base lm hlm).X C →+* Ql B.p,
      ψ1.comp (pi0 C lm hlm) = ((zq.comp (Ideal.Quotient.mk _)).comp (pi0 C lm hlm)).comp Θ ∧
      DescentComponentPrime C lm hlm T2 τT Θ Q ≤ RingHom.ker ψ1 ∧
      DescentComponentPrime C lm hlm T2 τT Θ Q ∈ minimalPrimes ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C) ∧
      Function.Injective ((Ideal.Quotient.mk (DescentComponentPrime C lm hlm T2 τT Θ Q)).comp
        (algebraMap (ArtinGaloisProofs.F8F_rec.base lm hlm).A ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C))) ∧
      ((∀ Q' ∈ minimalPrimes ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C), Q' ≤ RingHom.ker ψ1 → Q' = DescentComponentPrime C lm hlm T2 τT Θ Q) ∧
        IsLocalRing ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C ⧸ DescentComponentPrime C lm hlm T2 τT Θ Q) ∧
        Module.Finite (ArtinGaloisProofs.F8F_rec.base lm hlm).A ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C ⧸ DescentComponentPrime C lm hlm T2 τT Θ Q)) ∧
      ∃ g : (ArtinGaloisProofs.F8F_rec.base lm hlm).X C, ψ1 g ≠ 0 ∧ Algebra.Etale (ArtinGaloisProofs.F8F_rec.base lm hlm).A (Localization.Away g) := by
  have h61 := hUp.occurringPointsClosed₂
  obtain ⟨hmin, hinj⟩ := Qf_component_prime_spec C lm hlm T2 τT Θ Q lsurj hS h61 hC0 hΘY hΘS
    (algebraMap (WeightDiamondIwasawaAlgebra (D.sub K2 (h1.trans h12) h2) c) T2.A) hιinj hιc hQc
  obtain ⟨ψ1, hψ1, hψQ⟩ := exists_twistedPoint_descentComponentPrime_le_ker C lm hlm T2 τT Θ Q zq lsurj hS h61 hC0 hΘY hQz
  have hpt : C.Simple (D.sub K1 h1 (h12.trans h2)).β ((ArtinGaloisProofs.F8F_rec.base lm hlm).pt C ψ1) := by
    have e : (ArtinGaloisProofs.F8F_rec.base lm hlm).pt C ψ1 = ψ1.comp (pi0 C lm hlm) := rfl
    rw [e, hψ1]; exact hsimp1
  exact ⟨ψ1, hψ1, hψQ, hmin, hinj,
    ArtinGaloisProofs.FamilyInductionStep.call63u h63u D c K1 h1 (h12.trans h2) H C hC0 lm hlm _ ψ1 hmin hψQ hinj hpt,
    ArtinGaloisProofs.FamilyInductionStep.call63 hUp D c K1 h1 (h12.trans h2) H C hC0 lm hlm _ ψ1 hmin hψQ hinj hpt⟩

end Core


end ArtinGaloisProofs.DescentMinimalPrime
