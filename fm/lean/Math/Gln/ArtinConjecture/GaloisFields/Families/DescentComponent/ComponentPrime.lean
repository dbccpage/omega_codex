import Gln.ArtinConjecture.GaloisFields.Families.DescentComponent.FaithfulComponent
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
open NumberField Filter Polynomial
noncomputable section
namespace ArtinGaloisProofs.DescentMinimalPrime
open ArtinGalois.Fam ArtinGalois.Fam.SubfieldDescentStep ArtinGalois.Fam.DescentMinimalPrime
open DworkFamily.St (Fld Ql AbsGaloisRat Gal)

section Tw
variable {B : Base} {D1 D2 : Datum B} {c : Coef B} {H : Type} (C : Cx D1 c H)
  (lm : bS D1 c →+* WeightDiamondIwasawaAlgebra D1 c) (hlm : ∀ s x, IsLimS D1 c s x ↔ lm s = x)
  (T2 : Cmp D2 c) (τT : bT D2 c →+* bT D1 c) (Θ : bT D1 c →+* bT D1 c)
  (Q : Ideal ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C ⧸ DescentLimitClosureIdeal C lm hlm T2 τT))

def Qb : Ideal (bT D1 c) :=
  (Q.comap ((Ideal.Quotient.mk (DescentLimitClosureIdeal C lm hlm T2 τT)).comp (pi0 C lm hlm))).comap Θ

theorem mem_Qb_iff_mk_mem (t : bT D1 c) :
    t ∈ Qb C lm hlm T2 τT Θ Q ↔ Ideal.Quotient.mk (DescentLimitClosureIdeal C lm hlm T2 τT) (pi0 C lm hlm (Θ t)) ∈ Q := Iff.rfl

theorem isPrime_Qb [Q.IsPrime] : (Qb C lm hlm T2 τT Θ Q).IsPrime := by
  unfold Qb; infer_instance

theorem mem_Qb_of_forall_eq_zero (hS : WeightRingProperties) (h61 : OccurringPointsClosed) (hC : C.FamilyComplexHypotheses) (hΘY : ∀ y ∈ LimitsOfDescents T2 τT, y.comp Θ ∈ LimitsOfDescents T2 τT)
    (t : bT D1 c) (ht : ∀ y ∈ LimitsOfDescents T2 τT, y t = 0) : t ∈ Qb C lm hlm T2 τT Θ Q := by
  rw [mem_Qb_iff_mk_mem]
  have : pi0 C lm hlm (Θ t) ∈ DescentLimitClosureIdeal C lm hlm T2 τT := by
    rw [pi0_mem_descentLimitClosureIdeal C lm hlm T2 τT hS h61 hC]
    intro y hy
    exact ht _ (hΘY y hy)
  rw [Ideal.Quotient.eq_zero_iff_mem.2 this]
  exact Q.zero_mem

theorem mem_Qb_of_pi0_eq_zero (hS : WeightRingProperties) (h61 : OccurringPointsClosed) (hC : C.FamilyComplexHypotheses) (hΘY : ∀ y ∈ LimitsOfDescents T2 τT, y.comp Θ ∈ LimitsOfDescents T2 τT)
    (t : bT D1 c) (ht : pi0 C lm hlm t = 0) : t ∈ Qb C lm hlm T2 τT Θ Q := by
  apply mem_Qb_of_forall_eq_zero C lm hlm T2 τT Θ Q hS h61 hC hΘY
  intro y hy
  obtain ⟨ψ, rfl⟩ := exists_lift_of_descentLimit C lm hlm T2 τT hS h61 hC hy
  rw [RingHom.comp_apply, ht, map_zero]

def DescentComponentPrime : Ideal ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C) := (Qb C lm hlm T2 τT Θ Q).map (pi0 C lm hlm)

theorem comap_descentComponentPrime (lsurj : Function.Surjective lm) (hS : WeightRingProperties) (h61 : OccurringPointsClosed) (hC : C.FamilyComplexHypotheses)
    (hΘY : ∀ y ∈ LimitsOfDescents T2 τT, y.comp Θ ∈ LimitsOfDescents T2 τT) :
    (DescentComponentPrime C lm hlm T2 τT Θ Q).comap (pi0 C lm hlm) = Qb C lm hlm T2 τT Θ Q := by
  unfold DescentComponentPrime
  rw [Ideal.comap_map_of_surjective _ (pi0_surj C lm hlm lsurj)]
  refine sup_eq_left.2 fun t ht => ?_
  exact mem_Qb_of_pi0_eq_zero C lm hlm T2 τT Θ Q hS h61 hC hΘY t (by simpa using ht)

theorem isPrime_Qf [Q.IsPrime] (lsurj : Function.Surjective lm) (hS : WeightRingProperties) (h61 : OccurringPointsClosed) (hC : C.FamilyComplexHypotheses)
    (hΘY : ∀ y ∈ LimitsOfDescents T2 τT, y.comp Θ ∈ LimitsOfDescents T2 τT) : (DescentComponentPrime C lm hlm T2 τT Θ Q).IsPrime := by
  haveI := isPrime_Qb C lm hlm T2 τT Θ Q
  unfold DescentComponentPrime
  refine Ideal.map_isPrime_of_surjective (pi0_surj C lm hlm lsurj) fun t ht => ?_
  exact mem_Qb_of_pi0_eq_zero C lm hlm T2 τT Θ Q hS h61 hC hΘY t (by simpa using ht)

theorem pi0_mem_descentComponentPrime (lsurj : Function.Surjective lm) (hS : WeightRingProperties) (h61 : OccurringPointsClosed) (hC : C.FamilyComplexHypotheses)
    (hΘY : ∀ y ∈ LimitsOfDescents T2 τT, y.comp Θ ∈ LimitsOfDescents T2 τT) (t : bT D1 c) :
    pi0 C lm hlm t ∈ DescentComponentPrime C lm hlm T2 τT Θ Q ↔ t ∈ Qb C lm hlm T2 τT Θ Q := by
  rw [← comap_descentComponentPrime C lm hlm T2 τT Θ Q lsurj hS h61 hC hΘY, Ideal.mem_comap]

theorem eq_zero_of_algebraMap_mem_Qf (lsurj : Function.Surjective lm) (hS : WeightRingProperties) (h61 : OccurringPointsClosed) (hC : C.FamilyComplexHypotheses)
    (hΘY : ∀ y ∈ LimitsOfDescents T2 τT, y.comp Θ ∈ LimitsOfDescents T2 τT) (hΘS : Θ.comp (levelwiseAlgebraMap D1 c) = levelwiseAlgebraMap D1 c)
    (ι : (ArtinGaloisProofs.F8F_rec.base lm hlm).A →+* T2.A) (hιinj : Function.Injective ι)
    (hι : ∀ a, j0 C lm hlm T2 τT (ι a) =
      Ideal.Quotient.mk (DescentLimitClosureIdeal C lm hlm T2 τT) (algebraMap (ArtinGaloisProofs.F8F_rec.base lm hlm).A ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C) a))
    (hQc : Q.comap (j0 C lm hlm T2 τT) = ⊥) (a : (ArtinGaloisProofs.F8F_rec.base lm hlm).A)
    (ha : algebraMap (ArtinGaloisProofs.F8F_rec.base lm hlm).A ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C) a ∈ DescentComponentPrime C lm hlm T2 τT Θ Q) : a = 0 := by
  obtain ⟨s, hs⟩ := lsurj a
  have e1 : algebraMap (ArtinGaloisProofs.F8F_rec.base lm hlm).A ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C) a = pi0 C lm hlm (levelwiseAlgebraMap D1 c s) := by
    rw [pi0_levelwiseAlgebraMap]; exact congrArg (algebraMap (ArtinGaloisProofs.F8F_rec.base lm hlm).A ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C)) hs.symm
  have h1 : levelwiseAlgebraMap D1 c s ∈ Qb C lm hlm T2 τT Θ Q := by
    rw [← pi0_mem_descentComponentPrime C lm hlm T2 τT Θ Q lsurj hS h61 hC hΘY, ← e1]; exact ha
  have e2 : Θ (levelwiseAlgebraMap D1 c s) = levelwiseAlgebraMap D1 c s := RingHom.congr_fun hΘS s
  rw [mem_Qb_iff_mk_mem, e2, ← e1] at h1
  have : ι a ∈ Q.comap (j0 C lm hlm T2 τT) := by
    rw [Ideal.mem_comap, hι a]; exact h1
  rw [hQc, Ideal.mem_bot] at this
  exact hιinj (this.trans (map_zero ι).symm)

theorem Qf_component_prime_spec [Q.IsPrime] (lsurj : Function.Surjective lm) (hS : WeightRingProperties) (h61 : OccurringPointsClosed) (hC : C.FamilyComplexHypotheses)
    (hΘY : ∀ y ∈ LimitsOfDescents T2 τT, y.comp Θ ∈ LimitsOfDescents T2 τT) (hΘS : Θ.comp (levelwiseAlgebraMap D1 c) = levelwiseAlgebraMap D1 c)
    (ι : (ArtinGaloisProofs.F8F_rec.base lm hlm).A →+* T2.A) (hιinj : Function.Injective ι)
    (hι : ∀ a, j0 C lm hlm T2 τT (ι a) =
      Ideal.Quotient.mk (DescentLimitClosureIdeal C lm hlm T2 τT) (algebraMap (ArtinGaloisProofs.F8F_rec.base lm hlm).A ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C) a))
    (hQc : Q.comap (j0 C lm hlm T2 τT) = ⊥) :
    DescentComponentPrime C lm hlm T2 τT Θ Q ∈ minimalPrimes ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C) ∧
    Function.Injective ((Ideal.Quotient.mk (DescentComponentPrime C lm hlm T2 τT Θ Q)).comp
      (algebraMap (ArtinGaloisProofs.F8F_rec.base lm hlm).A ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C))) := by
  obtain ⟨-, hD, -⟩ := ArtinGaloisProofs.f6_63u.base_normal (ArtinGaloisProofs.F8F_rec.base lm hlm)
  haveI := hD
  haveI : Module.Finite (ArtinGaloisProofs.F8F_rec.base lm hlm).A ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C) :=
    ArtinGalois.Fam.heckeSupportFiniteOverBase_holds B D1 c H C hC _
  haveI := isPrime_Qf C lm hlm T2 τT Θ Q lsurj hS h61 hC hΘY
  have hbot : (DescentComponentPrime C lm hlm T2 τT Θ Q).comap (algebraMap (ArtinGaloisProofs.F8F_rec.base lm hlm).A _) = ⊥ :=
    le_antisymm (fun a ha => eq_zero_of_algebraMap_mem_Qf C lm hlm T2 τT Θ Q lsurj hS h61 hC hΘY hΘS ι hιinj hι hQc a ha) bot_le
  refine ⟨min_of_comap_bot _ hbot, ?_⟩
  rw [injective_iff_map_eq_zero]
  intro a ha
  rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem] at ha
  exact eq_zero_of_algebraMap_mem_Qf C lm hlm T2 τT Θ Q lsurj hS h61 hC hΘY hΘS ι hιinj hι hQc a ha

end Tw
end ArtinGaloisProofs.DescentMinimalPrime
