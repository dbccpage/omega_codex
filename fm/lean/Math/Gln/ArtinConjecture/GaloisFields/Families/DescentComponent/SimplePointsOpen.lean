import Gln.ArtinConjecture.GaloisFields.Families.DescentComponent.LimitStatement
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.DomainQuotient
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Filter Polynomial
noncomputable section
namespace ArtinGaloisProofs.OldPointSimple
open ArtinGalois.Fam
open DworkFamily.St (Fld Ql AbsGaloisRat Gal)

variable {B : Base} {D : Datum B} {c : Coef B} {H : Type}

theorem open_simple (h61 : OccurringPointsClosed) (h63 : SimplePointEtaleOverBase) (hS : WeightRingProperties) (C : Cx D c H) (hC : C.FamilyComplexHypotheses) (Z : Cmp D c)
    (hZ : Z.IsComp C.loci) (hinj : Function.Injective (algebraMap (WeightDiamondIwasawaAlgebra D c) Z.A)) (x : Z.A →+* Ql B.p)
    (hs : C.Simple D.β (x.comp Z.π)) :
    ∃ g : Z.A, x g ≠ 0 ∧ ∀ x' : Z.A →+* Ql B.p, x' g ≠ 0 → C.Simple D.β (x'.comp Z.π) := by
  obtain ⟨-, ⟨lm, hsurj, hlm⟩, -⟩ := hS B D c
  obtain ⟨Φ, hΦa, hΦ⟩ := ArtinGaloisProofs.FamilyInductionStep.lift_cmp lm hlm Z
  have hXI : ∀ u ∈ (ArtinGaloisProofs.F8F_rec.base lm hlm).OccurringPointsIdeal C, Φ u = 0 := by
    intro u hu
    rw [Bse.OccurringPointsIdeal, Submodule.mem_sInf] at hu
    have := hu (RingHom.ker ((algebraMap Z.A (FractionRing Z.A)).comp Φ))
      ⟨FractionRing Z.A, inferInstance, (algebraMap Z.A (FractionRing Z.A)).comp Φ, rfl, ?_⟩
    · rw [RingHom.mem_ker, RingHom.comp_apply] at this
      exact IsFractionRing.injective Z.A (FractionRing Z.A) (this.trans (map_zero _).symm)
    · have e : ((algebraMap Z.A (FractionRing Z.A)).comp Φ).comp (ArtinGaloisProofs.F8F_rec.base lm hlm).incl = Z.gen := by
        ext t; simp [Cmp.gen, hΦ]
      rw [e]; exact hZ.1
  let ψ : (ArtinGaloisProofs.F8F_rec.base lm hlm).X C →+* Z.A := Ideal.Quotient.lift ((ArtinGaloisProofs.F8F_rec.base lm hlm).OccurringPointsIdeal C) Φ hXI
  have hψt : ∀ t, ψ (Ideal.Quotient.mk _ ((ArtinGaloisProofs.F8F_rec.base lm hlm).incl t)) = Z.π t := fun t => hΦ t
  have hψa : ∀ a, ψ (algebraMap (ArtinGaloisProofs.F8F_rec.base lm hlm).A ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C) a) = algebraMap (WeightDiamondIwasawaAlgebra D c) Z.A a := fun a => hΦa a
  have hpt : ∀ x' : Z.A →+* Ql B.p, (ArtinGaloisProofs.F8F_rec.base lm hlm).pt C (x'.comp ψ) = x'.comp Z.π := fun x' =>
    RingHom.ext fun t => congrArg x' (hψt t)
  let P : Ideal ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C) := RingHom.ker ψ
  have hP : P.IsPrime := RingHom.ker_isPrime ψ
  have hPm : ∀ t, Ideal.Quotient.mk _ ((ArtinGaloisProofs.F8F_rec.base lm hlm).incl t) ∈ P ↔ Z.π t = 0 := fun t => by
    show ψ _ = 0 ↔ _
    rw [hψt]
  have hPmin : P ∈ minimalPrimes ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C) := by
    refine ⟨⟨hP, bot_le⟩, fun P'' hP'' hle => ?_⟩
    have := hP''.1
    have hk : RingHom.ker (ArtinGaloisProofs.FamilyInductionStep.domainQuotient C lm hlm hsurj P'').π ≤ RingHom.ker Z.π := by
      intro t ht
      exact RingHom.mem_ker.2 ((hPm t).1 (hle ((ArtinGaloisProofs.FamilyInductionStep.domainQuotient_apply_eq_zero_iff C lm hlm hsurj P'' t).1 ht)))
    have heq := hZ.2 _ (ArtinGaloisProofs.FamilyInductionStep.domainQuotient_inX_loci C lm hlm h61 hC hsurj P'') hk
    intro u hu
    obtain ⟨t, rfl⟩ := ArtinGaloisProofs.FamilyInductionStep.incl_surj' C lm hlm hsurj u
    have h0 : Z.π t = 0 := (hPm t).1 hu
    have : t ∈ RingHom.ker (ArtinGaloisProofs.FamilyInductionStep.domainQuotient C lm hlm hsurj P'').π := heq ▸ RingHom.mem_ker.2 h0
    exact (ArtinGaloisProofs.FamilyInductionStep.domainQuotient_apply_eq_zero_iff C lm hlm hsurj P'' t).1 this
  have hQi : Function.Injective ((Ideal.Quotient.mk P).comp (algebraMap (ArtinGaloisProofs.F8F_rec.base lm hlm).A ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C))) := by
    intro a a' h
    have h' := Ideal.Quotient.eq.1 h
    have h0 : ψ (algebraMap (ArtinGaloisProofs.F8F_rec.base lm hlm).A ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C) a - algebraMap (ArtinGaloisProofs.F8F_rec.base lm hlm).A ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C) a') = 0 := h'
    rw [map_sub, hψa, hψa, sub_eq_zero] at h0
    exact hinj h0
  obtain ⟨g, hg, -, hnb⟩ := h63 B D c H C hC (ArtinGaloisProofs.F8F_rec.base lm hlm) (Ql B.p) (x.comp ψ) (by rw [hpt]; exact hs)
    (Or.inr ⟨P, hPmin, fun u hu => by
      show x (ψ u) = 0
      rw [show ψ u = 0 from hu, map_zero], hQi⟩)
  refine ⟨ψ g, hg, fun x' hx' => ?_⟩
  have := (hnb (Ql B.p) (x'.comp ψ) hx').1
  rwa [hpt] at this

end ArtinGaloisProofs.OldPointSimple
