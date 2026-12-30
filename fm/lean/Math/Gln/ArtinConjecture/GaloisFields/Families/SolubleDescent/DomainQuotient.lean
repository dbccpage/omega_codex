import Gln.ArtinConjecture.GaloisFields.Statements.HidaFamilies.SimplePointComponents
import Gln.ArtinConjecture.GaloisFields.Families.Statements.IntermediateStatements
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.Recognition
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.ComponentUniqueness
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Filter Polynomial
noncomputable section
namespace ArtinGaloisProofs.FamilyInductionStep
open ArtinGalois.Fam
open DworkFamily.St (Fld Ql AbsGaloisRat Gal)

variable {B : Base} {D : Datum B} {c : Coef B} {H : Type} (C : Cx D c H)
  (lm : bS D c →+* WeightDiamondIwasawaAlgebra D c) (hlm : ∀ s x, IsLimS D c s x ↔ lm s = x)

theorem lift_cmp (Z : Cmp D c) : ∃ Φ : (ArtinGaloisProofs.F8F_rec.base lm hlm).T →+* Z.A,
    (∀ a, Φ (algebraMap (ArtinGaloisProofs.F8F_rec.base lm hlm).A _ a) = algebraMap (WeightDiamondIwasawaAlgebra D c) Z.A a) ∧
    ∀ t, Φ ((ArtinGaloisProofs.F8F_rec.base lm hlm).incl t) = Z.π t :=
  ArtinGaloisProofs.F8F_rec.lift_base (ArtinGaloisProofs.F8F_rec.base lm hlm) (algebraMap (WeightDiamondIwasawaAlgebra D c) Z.A) Z.π
    fun s => Z.compat s (lm s) ((hlm s _).2 rfl)

def domainQuotient (hsurj : Function.Surjective lm) (Q : Ideal ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C)) [Q.IsPrime] : Cmp D c where
  A := (ArtinGaloisProofs.F8F_rec.base lm hlm).X C ⧸ Q
  alg := inferInstanceAs (Algebra (ArtinGaloisProofs.F8F_rec.base lm hlm).A _)
  π := (Ideal.Quotient.mk Q).comp ((Ideal.Quotient.mk _).comp (ArtinGaloisProofs.F8F_rec.base lm hlm).incl)
  surj := (Ideal.Quotient.mk_surjective).comp ((Ideal.Quotient.mk_surjective).comp
    (ArtinGaloisProofs.F8F_rec.incl_surj (ArtinGaloisProofs.F8F_rec.base lm hlm) hsurj))
  compat s x hx := by
    show Ideal.Quotient.mk Q (Ideal.Quotient.mk _ ((ArtinGaloisProofs.F8F_rec.base lm hlm).incl (levelwiseAlgebraMap D c s))) = _
    rw [ArtinGaloisProofs.F8F_rec.incl_levelwiseAlgebraMap₂]
    have e : (ArtinGaloisProofs.F8F_rec.base lm hlm).s s = x := (hlm s x).1 hx
    rw [e]
    rfl

theorem comp_prime (Z : Cmp D c) (hZ : Z.LiesInOccurrenceLocus C.loci) :
    ∃ P : Ideal ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C), P.IsPrime ∧
      ∀ t, Ideal.Quotient.mk _ ((ArtinGaloisProofs.F8F_rec.base lm hlm).incl t) ∈ P ↔ Z.π t = 0 := by
  obtain ⟨Φ, -, hΦ⟩ := lift_cmp lm hlm Z
  have hXI : (ArtinGaloisProofs.F8F_rec.base lm hlm).OccurringPointsIdeal C ≤ RingHom.ker Φ := by
    intro u hu
    rw [Bse.OccurringPointsIdeal, Submodule.mem_sInf] at hu
    have := hu (RingHom.ker ((algebraMap Z.A (FractionRing Z.A)).comp Φ))
      ⟨FractionRing Z.A, inferInstance, (algebraMap Z.A (FractionRing Z.A)).comp Φ, rfl, ?_⟩
    · rw [RingHom.mem_ker, RingHom.comp_apply] at this
      exact RingHom.mem_ker.2 (IsFractionRing.injective Z.A (FractionRing Z.A) (this.trans (map_zero _).symm))
    · have e : ((algebraMap Z.A (FractionRing Z.A)).comp Φ).comp (ArtinGaloisProofs.F8F_rec.base lm hlm).incl = Z.gen := by
        ext t; simp [Cmp.gen, hΦ]
      rw [e]; exact hZ
  have hk : RingHom.ker (Ideal.Quotient.mk ((ArtinGaloisProofs.F8F_rec.base lm hlm).OccurringPointsIdeal C)) ≤ RingHom.ker Φ := by
    rw [Ideal.mk_ker]; exact hXI
  have := RingHom.ker_isPrime Φ
  refine ⟨(RingHom.ker Φ).map (Ideal.Quotient.mk _), Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hk, ?_⟩
  intro t
  rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, sup_eq_left.2 hk, RingHom.mem_ker, hΦ]

theorem domainQuotient_inX_loci (h61 : OccurringPointsClosed) (hC : C.FamilyComplexHypotheses) (hsurj : Function.Surjective lm) (Q : Ideal ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C))
    [Q.IsPrime] : (domainQuotient C lm hlm hsurj Q).LiesInOccurrenceLocus C.loci := by
  set Z := domainQuotient C lm hlm hsurj Q with hZ
  obtain ⟨Φ, hΦa, hΦt⟩ := lift_cmp lm hlm Z
  have hΦ : ∀ u, Φ u = (Ideal.Quotient.mk Q (Ideal.Quotient.mk _ u) : Z.A) := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero => rw [map_zero]; rfl
    | tmul a t =>
      have e : a ⊗ₜ[bS D c] t = algebraMap (ArtinGaloisProofs.F8F_rec.base lm hlm).A (ArtinGaloisProofs.F8F_rec.base lm hlm).T a *
          (ArtinGaloisProofs.F8F_rec.base lm hlm).incl t := by
        show a ⊗ₜ[bS D c] t = (a ⊗ₜ[bS D c] (1 : bT D c)) * ((1 : (ArtinGaloisProofs.F8F_rec.base lm hlm).A) ⊗ₜ[bS D c] t)
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [e, map_mul, hΦa, hΦt, map_mul, map_mul]
      rfl
    | add u v hu hv => rw [map_add, hu, hv, map_add, map_add]; rfl
  let yy : (ArtinGaloisProofs.F8F_rec.base lm hlm).T →+* FractionRing Z.A := (algebraMap Z.A (FractionRing Z.A)).comp Φ
  have hyy : (ArtinGaloisProofs.F8F_rec.base lm hlm).OccurringPointsIdeal C ≤ RingHom.ker yy := by
    intro u hu
    have h0 : Φ u = 0 := by rw [hΦ, Ideal.Quotient.eq_zero_iff_mem.2 hu]; exact map_zero _
    rw [RingHom.mem_ker, RingHom.comp_apply, h0, map_zero]
  have h := ArtinGaloisProofs.F8F_rec.occurs_of_supportIdeal_le_ker C h61 hC (ArtinGaloisProofs.F8F_rec.base lm hlm) yy hyy
  have e : yy.comp (ArtinGaloisProofs.F8F_rec.base lm hlm).incl = Z.gen := by
    ext t; simp [yy, Cmp.gen, hΦt]
  show C.OccursInDegree D.β Z.gen
  rw [← e]; exact h

theorem domainQuotient_apply_eq_zero_iff (hsurj : Function.Surjective lm) (Q : Ideal ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C)) [Q.IsPrime]
    (t : bT D c) : (domainQuotient C lm hlm hsurj Q).π t = 0 ↔
      Ideal.Quotient.mk _ ((ArtinGaloisProofs.F8F_rec.base lm hlm).incl t) ∈ Q :=
  Ideal.Quotient.eq_zero_iff_mem

theorem incl_surj' (hsurj : Function.Surjective lm) (u : (ArtinGaloisProofs.F8F_rec.base lm hlm).X C) :
    ∃ t, Ideal.Quotient.mk _ ((ArtinGaloisProofs.F8F_rec.base lm hlm).incl t) = u := by
  obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨t, rfl⟩ := ArtinGaloisProofs.F8F_rec.incl_surj (ArtinGaloisProofs.F8F_rec.base lm hlm) hsurj v
  exact ⟨t, rfl⟩

theorem domainQuotient_isComponent (h61 : OccurringPointsClosed) (hC : C.FamilyComplexHypotheses) (hsurj : Function.Surjective lm)
    (Q : Ideal ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C)) [Q.IsPrime] (hQ : Q ∈ minimalPrimes ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C)) :
    (domainQuotient C lm hlm hsurj Q).IsComp C.loci := by
  refine ⟨domainQuotient_inX_loci C lm hlm h61 hC hsurj Q, fun Z hZ hle => le_antisymm hle ?_⟩
  obtain ⟨P, hP, hPm⟩ := comp_prime C lm hlm Z hZ
  have hPQ : P ≤ Q := by
    intro u hu
    obtain ⟨t, rfl⟩ := incl_surj' C lm hlm hsurj u
    exact (domainQuotient_apply_eq_zero_iff C lm hlm hsurj Q t).1 (hle ((hPm t).1 hu))
  have hQP : Q ≤ P := hQ.2 ⟨hP, bot_le⟩ hPQ
  intro t ht
  exact (hPm t).1 (hQP ((domainQuotient_apply_eq_zero_iff C lm hlm hsurj Q t).1 ht))

theorem ker_eq_ker_domainQuotient (h61 : OccurringPointsClosed) (hC : C.FamilyComplexHypotheses) (hsurj : Function.Surjective lm)
    (Q : Ideal ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C)) [Q.IsPrime] (y : (ArtinGaloisProofs.F8F_rec.base lm hlm).X C →+* Ql B.p)
    (huniq : ∀ Q' ∈ minimalPrimes ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C), Q' ≤ RingHom.ker y → Q' = Q)
    (Z : Cmp D c) (hZ : Z.IsComp C.loci) (x' : Z.A →+* Ql B.p)
    (hx : x'.comp Z.π = (ArtinGaloisProofs.F8F_rec.base lm hlm).pt C y) :
    RingHom.ker Z.π = RingHom.ker (domainQuotient C lm hlm hsurj Q).π := by
  obtain ⟨P, hP, hPm⟩ := comp_prime C lm hlm Z hZ.1
  have hPmin : P ∈ minimalPrimes ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C) := by
    refine ⟨⟨hP, bot_le⟩, fun P'' hP'' hle => ?_⟩
    have := hP''.1
    have hk : RingHom.ker (domainQuotient C lm hlm hsurj P'').π ≤ RingHom.ker Z.π := by
      intro t ht
      exact RingHom.mem_ker.2 ((hPm t).1 (hle ((domainQuotient_apply_eq_zero_iff C lm hlm hsurj P'' t).1 ht)))
    have heq := hZ.2 _ (domainQuotient_inX_loci C lm hlm h61 hC hsurj P'') hk
    intro u hu
    obtain ⟨t, rfl⟩ := incl_surj' C lm hlm hsurj u
    have h0 : Z.π t = 0 := (hPm t).1 hu
    have : t ∈ RingHom.ker (domainQuotient C lm hlm hsurj P'').π := heq ▸ RingHom.mem_ker.2 h0
    exact (domainQuotient_apply_eq_zero_iff C lm hlm hsurj P'' t).1 this
  have hPy : P ≤ RingHom.ker y := by
    intro u hu
    obtain ⟨t, rfl⟩ := incl_surj' C lm hlm hsurj u
    have h0 : Z.π t = 0 := (hPm t).1 hu
    have e := RingHom.congr_fun hx t
    simp only [RingHom.comp_apply, h0, map_zero] at e
    exact RingHom.mem_ker.2 e.symm
  have hPQ := huniq P hPmin hPy
  subst hPQ
  ext t
  rw [RingHom.mem_ker, RingHom.mem_ker, domainQuotient_apply_eq_zero_iff, hPm]

theorem exists_local_finite_component (h63u : SimplePointUniqueComponent) (hC : C.FamilyComplexHypotheses) (Q : Ideal ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C))
    (y : (ArtinGaloisProofs.F8F_rec.base lm hlm).X C →+* Ql B.p) (hsimp : C.Simple D.β ((ArtinGaloisProofs.F8F_rec.base lm hlm).pt C y))
    (hQmin : Q ∈ minimalPrimes ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C)) (hQy : Q ≤ RingHom.ker y)
    (hQinj' : ∀ a b, Ideal.Quotient.mk Q (algebraMap (ArtinGaloisProofs.F8F_rec.base lm hlm).A ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C) a) =
      Ideal.Quotient.mk Q (algebraMap (ArtinGaloisProofs.F8F_rec.base lm hlm).A ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C) b) → a = b) :
    (∀ Q' ∈ minimalPrimes ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C), Q' ≤ RingHom.ker y → Q' = Q) ∧
      IsLocalRing ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C ⧸ Q) ∧
      Module.Finite (ArtinGaloisProofs.F8F_rec.base lm hlm).A ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C ⧸ Q) := by
  have hQinj : Function.Injective ((Ideal.Quotient.mk Q).comp
      (algebraMap (ArtinGaloisProofs.F8F_rec.base lm hlm).A ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C))) := fun a b h => hQinj' a b h
  obtain ⟨a, b, d, -⟩ := h63u B D c H C hC (ArtinGaloisProofs.F8F_rec.base lm hlm) (Ql B.p) y hsimp Q hQmin hQy hQinj
  exact ⟨a, b, d⟩

theorem isEtaleAt_of_unique_point [CanP] (hUp : Up) (hC : C.FamilyComplexHypotheses) (Q : Ideal ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C))
    (y : (ArtinGaloisProofs.F8F_rec.base lm hlm).X C →+* Ql B.p) (hsimp : C.Simple D.β ((ArtinGaloisProofs.F8F_rec.base lm hlm).pt C y))
    (hQmin : Q ∈ minimalPrimes ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C)) (hQy : Q ≤ RingHom.ker y)
    (hQinj' : ∀ a b, Ideal.Quotient.mk Q (algebraMap (ArtinGaloisProofs.F8F_rec.base lm hlm).A ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C) a) =
      Ideal.Quotient.mk Q (algebraMap (ArtinGaloisProofs.F8F_rec.base lm hlm).A ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C) b) → a = b) :
    @Algebra.IsEtaleAt (ArtinGaloisProofs.F8F_rec.base lm hlm).A _ _ _ _ (RingHom.ker y) (RingHom.ker_isPrime y) := by
  have hQinj : Function.Injective ((Ideal.Quotient.mk Q).comp
      (algebraMap (ArtinGaloisProofs.F8F_rec.base lm hlm).A ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C))) := fun a b h => hQinj' a b h
  obtain ⟨g, hg, hgEt, -⟩ := hUp.f63 B D c H C hC (ArtinGaloisProofs.F8F_rec.base lm hlm) (Ql B.p) y hsimp
    (Or.inr ⟨Q, hQmin, hQy, hQinj⟩)
  have := RingHom.ker_isPrime y
  exact ArtinGaloisProofs.FamilyInductionBase.isEtaleAt_of_away g hgEt (RingHom.ker y) (by rw [RingHom.mem_ker]; exact hg)
end ArtinGaloisProofs.FamilyInductionStep
