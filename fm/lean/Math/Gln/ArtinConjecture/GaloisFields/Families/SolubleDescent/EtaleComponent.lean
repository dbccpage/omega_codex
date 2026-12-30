import Gln.ArtinConjecture.GaloisFields.Families.DescentComponent.Statement
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.EtaleQuotient
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.ComponentUniqueness
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.DomainQuotient
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Filter Polynomial
noncomputable section
namespace ArtinGaloisProofs.FamilyInductionStep
open ArtinGalois.Fam ArtinGalois.Fam.SubfieldDescentStep
open DworkFamily.St (Fld Ql AbsGaloisRat Gal)

theorem call63u [CanP] (h63u : SimplePointUniqueComponent) {B : Base} (D : Datum B) (c : Coef B) (K1 : Fld) [NumberField K1] (h1 : D.kF ≤ K1)
    (h' : K1 ≤ D.K) (H : Type) (C : Cx (D.sub K1 h1 h') c H) (hC : C.FamilyComplexHypotheses)
    (lm : bS (D.sub K1 h1 h') c →+* WeightDiamondIwasawaAlgebra (D.sub K1 h1 h') c)
    (hlm : ∀ s x, IsLimS (D.sub K1 h1 h') c s x ↔ lm s = x)
    (Q : Ideal ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C)) (y : (ArtinGaloisProofs.F8F_rec.base lm hlm).X C →+* Ql B.p)
    (hQmin : Q ∈ minimalPrimes ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C)) (hQy : Q ≤ RingHom.ker y)
    (hQinj : Function.Injective ((Ideal.Quotient.mk Q).comp
      (algebraMap (ArtinGaloisProofs.F8F_rec.base lm hlm).A ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C))))
    (hsimp : C.Simple (D.sub K1 h1 h').β ((ArtinGaloisProofs.F8F_rec.base lm hlm).pt C y)) :
    (∀ Q' ∈ minimalPrimes ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C), Q' ≤ RingHom.ker y → Q' = Q) ∧
      IsLocalRing ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C ⧸ Q) ∧
      Module.Finite (ArtinGaloisProofs.F8F_rec.base lm hlm).A ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C ⧸ Q) := by
  obtain ⟨a, b, d, -⟩ := h63u B (D.sub K1 h1 h') c H C hC (ArtinGaloisProofs.F8F_rec.base lm hlm) (Ql B.p) y hsimp Q hQmin hQy hQinj
  exact ⟨a, b, d⟩

theorem call63 [CanP] (hUp : Up) {B : Base} (D : Datum B) (c : Coef B) (K1 : Fld) [NumberField K1] (h1 : D.kF ≤ K1)
    (h' : K1 ≤ D.K) (H : Type) (C : Cx (D.sub K1 h1 h') c H) (hC : C.FamilyComplexHypotheses)
    (lm : bS (D.sub K1 h1 h') c →+* WeightDiamondIwasawaAlgebra (D.sub K1 h1 h') c)
    (hlm : ∀ s x, IsLimS (D.sub K1 h1 h') c s x ↔ lm s = x)
    (Q : Ideal ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C)) (y : (ArtinGaloisProofs.F8F_rec.base lm hlm).X C →+* Ql B.p)
    (hQmin : Q ∈ minimalPrimes ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C)) (hQy : Q ≤ RingHom.ker y)
    (hQinj : Function.Injective ((Ideal.Quotient.mk Q).comp
      (algebraMap (ArtinGaloisProofs.F8F_rec.base lm hlm).A ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C))))
    (hsimp : C.Simple (D.sub K1 h1 h').β ((ArtinGaloisProofs.F8F_rec.base lm hlm).pt C y)) :
    ∃ g : (ArtinGaloisProofs.F8F_rec.base lm hlm).X C, y g ≠ 0 ∧ Algebra.Etale (ArtinGaloisProofs.F8F_rec.base lm hlm).A (Localization.Away g) := by
  obtain ⟨g, hg, hgEt, -⟩ := hUp.f63 B (D.sub K1 h1 h') c H C hC (ArtinGaloisProofs.F8F_rec.base lm hlm) (Ql B.p) y hsimp
    (Or.inr ⟨Q, hQmin, hQy, hQinj⟩)
  exact ⟨g, hg, hgEt⟩

theorem isReduced_hecke_support {B : Base} (D : Datum B) (c : Coef B) (K1 : Fld) [NumberField K1] (h1 : D.kF ≤ K1)
    (h' : K1 ≤ D.K) (H : Type) (C : Cx (D.sub K1 h1 h') c H)
    (lm : bS (D.sub K1 h1 h') c →+* WeightDiamondIwasawaAlgebra (D.sub K1 h1 h') c)
    (hlm : ∀ s x, IsLimS (D.sub K1 h1 h') c s x ↔ lm s = x) : IsReduced ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C) := by
  refine (Ideal.isRadical_iff_quotient_reduced _).1 ?_
  rintro x ⟨n, hn⟩
  rw [Bse.OccurringPointsIdeal, Submodule.mem_sInf] at hn ⊢
  rintro P ⟨L, hL, z, rfl, hz⟩
  exact (RingHom.ker_isPrime z).mem_of_pow_mem n (hn _ ⟨L, hL, z, rfl, hz⟩)


theorem etale2 {B : Base} (D : Datum B) (c : Coef B) (K1 : Fld) [NumberField K1] (h1 : D.kF ≤ K1)
    (h' : K1 ≤ D.K) (H : Type) (C : Cx (D.sub K1 h1 h') c H)
    (lm : bS (D.sub K1 h1 h') c →+* WeightDiamondIwasawaAlgebra (D.sub K1 h1 h') c) (lsurj : Function.Surjective lm)
    (hlm : ∀ s x, IsLimS (D.sub K1 h1 h') c s x ↔ lm s = x)
    (Q : Ideal ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C)) [Q.IsPrime] (y : (ArtinGaloisProofs.F8F_rec.base lm hlm).X C →+* Ql B.p)
    (huQ : ∀ Q' ∈ minimalPrimes ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C), Q' ≤ RingHom.ker y → Q' = Q)
    (het : ∃ g : (ArtinGaloisProofs.F8F_rec.base lm hlm).X C, y g ≠ 0 ∧ Algebra.Etale (ArtinGaloisProofs.F8F_rec.base lm hlm).A (Localization.Away g))
    (x1 : (domainQuotient C lm hlm lsurj Q).A →+* Ql B.p) (hx1 : ∀ u, x1 (Ideal.Quotient.mk Q u) = y u) :
    ∀ (Q' : Ideal (domainQuotient C lm hlm lsurj Q).A) [Q'.IsPrime], Q' = RingHom.ker x1 →
      Algebra.IsEtaleAt (WeightDiamondIwasawaAlgebra (D.sub K1 h1 h') c) Q' := by
  intro Q' _ hQ'
  obtain ⟨g, hg, hgEt⟩ := het
  have := RingHom.ker_isPrime y
  have := isReduced_hecke_support D c K1 h1 h' H C lm hlm
  let π : (ArtinGaloisProofs.F8F_rec.base lm hlm).X C →+* (domainQuotient C lm hlm lsurj Q).A := Ideal.Quotient.mk Q
  let _ : Algebra (ArtinGaloisProofs.F8F_rec.base lm hlm).A (domainQuotient C lm hlm lsurj Q).A := (domainQuotient C lm hlm lsurj Q).alg
  refine etale_quot' (R := (ArtinGaloisProofs.F8F_rec.base lm hlm).A) (RingHom.ker y) Q huQ
    (ArtinGaloisProofs.FamilyInductionBase.isEtaleAt_of_away g hgEt (RingHom.ker y) (by rw [RingHom.mem_ker]; exact hg)) π
    Ideal.Quotient.mk_surjective (fun a => Ideal.Quotient.eq_zero_iff_mem) (fun r => rfl) Q' ?_
  intro a
  subst hQ'
  rw [RingHom.mem_ker, RingHom.mem_ker]
  exact Iff.of_eq (congrArg (· = 0) (hx1 a))
end ArtinGaloisProofs.FamilyInductionStep
