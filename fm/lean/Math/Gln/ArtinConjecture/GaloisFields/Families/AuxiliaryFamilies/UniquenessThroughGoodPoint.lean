import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.Recognition
set_option autoImplicit false
open Filter Topology
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.AnchorFamilyExistence
open ArtinGalois.Fam ArtinGaloisProofs.F8F_rec
open DworkFamily.St (Ql)
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type}

structure GoodGenericQuotientFacts (C : Cx D c H) (b : Bse D c) (Z : Cmp D c) (Φ : b.T →+* Z.A) : Prop where
  incl : ∀ t, Φ (b.incl t) = Z.π t
  comp : RingHom.ker Φ ∈ (b.OccurringPointsIdeal C).minimalPrimes

variable {C : Cx D c H}

theorem occurs_of_good {L : Type} [Field L] {y : bT D c →+* L} (h : C.Good y) : C.OccursInDegree D.β y := h.2.1.1.2.1

theorem gen_eq (Z : Cmp D c) : Z.gen = (algebraMap Z.A (FractionRing Z.A)).comp Z.π := rfl

theorem good_gen (Z : Cmp D c) (J : Ideal Z.A) {L : Type} [Field L] (x : Z.A →+* L) (hne : ∃ a ∈ J, x a ≠ 0)
    (hJ : ∀ (L : Type) [Field L] (y : Z.A →+* L), C.Good (y.comp Z.π) ↔ ∃ a ∈ J, y a ≠ 0) : C.Good Z.gen := by
  obtain ⟨a, ha, hxa⟩ := hne
  refine (hJ _ (algebraMap Z.A (FractionRing Z.A))).2 ⟨a, ha, fun h => hxa ?_⟩
  rw [IsFractionRing.injective Z.A (FractionRing Z.A) (h.trans (map_zero _).symm), map_zero]

theorem ker_eq_of_injective_of_ker_le (b : Bse D c) {J : Ideal (bT D c)} (Zc : b.GoodFamilyComponent C J) (hfin : Module.Finite b.A Zc.Z)
    {R : Type} [CommRing R] [IsDomain R] (Φ : b.T →+* R) (hinj : Function.Injective (Φ.comp (algebraMap b.A b.T)))
    (hle : RingHom.ker Zc.π ≤ RingHom.ker Φ) : RingHom.ker Φ = RingHom.ker Zc.π := by
  haveI := hfin
  haveI : Algebra.IsIntegral b.A Zc.Z := Algebra.IsIntegral.of_finite _ _
  haveI : Nontrivial b.A := (algebraMap b.A Zc.Z).domain_nontrivial
  let Φ' : Zc.Z →+* R := Zc.π.liftOfSurjective Zc.surj ⟨Φ, hle⟩
  have hcomp : ∀ t, Φ' (Zc.π t) = Φ t := fun t =>
    RingHom.congr_fun (Zc.π.liftOfRightInverse_comp _ (Function.rightInverse_surjInv Zc.surj) ⟨Φ, hle⟩) t
  haveI := RingHom.ker_isPrime Φ'
  have hbot : RingHom.ker Φ' = ⊥ := by
    refine Ideal.eq_bot_of_comap_eq_bot (R := b.A) (eq_bot_iff.2 fun a ha => Ideal.mem_bot.2 (hinj ?_))
    rw [map_zero, RingHom.comp_apply, ← hcomp, Zc.hπ]
    exact RingHom.mem_ker.1 ha
  refine le_antisymm (fun a ha => RingHom.mem_ker.2 ?_) hle
  have h : Zc.π a ∈ RingHom.ker Φ' := RingHom.mem_ker.2 ((hcomp a).trans ha)
  rwa [hbot, Ideal.mem_bot] at h

theorem min_of_good (hC : C.FamilyComplexHypotheses) (h64 : SimplePointIdealCorollary) (b : Bse D c) {R : Type} [CommRing R] [IsDomain R] (Φ : b.T →+* R)
    (hinj : Function.Injective (Φ.comp (algebraMap b.A b.T)))
    (hgood : C.Good (((algebraMap R (FractionRing R)).comp Φ).comp b.incl)) :
    RingHom.ker Φ ∈ (b.OccurringPointsIdeal C).minimalPrimes := by
  have hX : b.OccurringPointsIdeal C ≤ RingHom.ker Φ :=
    sInf_le ⟨_, inferInstance, (algebraMap R (FractionRing R)).comp Φ,
      RingHom.ker_comp_of_injective _ (IsFractionRing.injective _ _), occurs_of_good hgood⟩
  haveI := RingHom.ker_isPrime Φ
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_minimalPrimes_le hX
  haveI : Q.IsPrime := hQ.1.1
  letI : Algebra b.A (b.T ⧸ Q) := ((Ideal.Quotient.mk Q).comp (algebraMap b.A b.T)).toAlgebra
  let Zc : b.GoodFamilyComponent C C.EisensteinClosureIdeal :=
    { Z := b.T ⧸ Q
      π := Ideal.Quotient.mk Q
      surj := Ideal.Quotient.mk_surjective
      hπ := fun a => rfl
      comp := by rw [Ideal.mk_ker]; exact hQ
      good := ⟨_, inferInstance, (algebraMap R (FractionRing R)).comp
        (Ideal.Quotient.lift Q Φ fun a ha => RingHom.mem_ker.1 (hQP ha)), goodAwayFromIdeal_of_good C _ hgood⟩ }
  obtain ⟨-, -, hfin, -, -⟩ := (h64 B D c H C hC C.EisensteinClosureIdeal b).2 Zc
  have hk : RingHom.ker Zc.π = Q := Ideal.mk_ker
  rw [ker_eq_of_injective_of_ker_le b Zc hfin Φ hinj (hk.trans_le hQP), hk]
  exact hQ

section
variable (l : bS D c →+* WeightDiamondIwasawaAlgebra D c) (hl : ∀ s x, IsLimS D c s x ↔ l s = x)

theorem exists_lift (Z : Cmp D c) : ∃ Φ : (base l hl).T →+* Z.A,
    (∀ a, Φ (algebraMap (base l hl).A (base l hl).T a) = algebraMap (WeightDiamondIwasawaAlgebra D c) Z.A a) ∧
      ∀ t, Φ ((base l hl).incl t) = Z.π t :=
  lift_base (base l hl) (algebraMap (WeightDiamondIwasawaAlgebra D c) Z.A) Z.π fun s => Z.compat s (l s) ((hl s _).2 rfl)

theorem ck (hC : C.FamilyComplexHypotheses) (h64 : SimplePointIdealCorollary) (Z : Cmp D c)
    (hinj : Function.Injective (algebraMap (WeightDiamondIwasawaAlgebra D c) Z.A)) (hgood : C.Good Z.gen) :
    ∃ Φ : (base l hl).T →+* Z.A, GoodGenericQuotientFacts C (base l hl) Z Φ := by
  obtain ⟨Φ, hΦa, hΦi⟩ := exists_lift l hl Z
  refine ⟨Φ, hΦi, min_of_good hC h64 (base l hl) Φ (fun u v h => hinj ((hΦa u).symm.trans (h.trans (hΦa v)))) ?_⟩
  convert hgood using 1
  ext t; exact congrArg (algebraMap Z.A (FractionRing Z.A)) (hΦi t)

theorem ker_le_iff (hls : Function.Surjective l) {Z Z' : Cmp D c} {Φ : (base l hl).T →+* Z.A}
    {Φ' : (base l hl).T →+* Z'.A} (h : ∀ t, Φ ((base l hl).incl t) = Z.π t)
    (h' : ∀ t, Φ' ((base l hl).incl t) = Z'.π t) :
    RingHom.ker Φ ≤ RingHom.ker Φ' ↔ RingHom.ker Z.π ≤ RingHom.ker Z'.π := by
  constructor
  · intro H' t ht
    rw [RingHom.mem_ker, ← h'] ; exact H' (RingHom.mem_ker.2 ((h t).trans ht))
  · intro H' x hx
    obtain ⟨t, rfl⟩ := incl_surj (base l hl) hls x
    rw [RingHom.mem_ker, h'] ; exact H' ((h t).symm.trans hx)

include hl in
theorem isComp_of_good_genericPoint (hC : C.FamilyComplexHypotheses) (h64 : SimplePointIdealCorollary) (hls : Function.Surjective l) (Z : Cmp D c)
    (hinj : Function.Injective (algebraMap (WeightDiamondIwasawaAlgebra D c) Z.A)) (hgood : C.Good Z.gen) : Z.IsComp C.loci := by
  obtain ⟨Φ, hi, hmin⟩ := ck l hl hC h64 Z hinj hgood
  refine ⟨occurs_of_good hgood, fun Z' hX hle => le_antisymm hle ?_⟩
  obtain ⟨Φ', -, hi'⟩ := exists_lift l hl Z'
  have hle' : RingHom.ker Φ' ≤ RingHom.ker Φ := (ker_le_iff l hl hls hi' hi).2 hle
  let y : (base l hl).T →+* FractionRing Z'.A := (algebraMap Z'.A (FractionRing Z'.A)).comp Φ'
  have hy : y.comp (base l hl).incl = Z'.gen := by
    ext t; exact congrArg (algebraMap Z'.A (FractionRing Z'.A)) (hi' t)
  have hX' : (base l hl).OccurringPointsIdeal C ≤ RingHom.ker Φ' :=
    sInf_le ⟨_, inferInstance, y, RingHom.ker_comp_of_injective _ (IsFractionRing.injective _ _), by rw [hy]; exact hX⟩
  exact (ker_le_iff l hl hls hi hi').1 (hmin.2 ⟨RingHom.ker_isPrime Φ', hX'⟩ hle')

include hl in
set_option maxHeartbeats 800000 in
theorem ker_eq_of_point (hC : C.FamilyComplexHypotheses) (h64 : SimplePointIdealCorollary) (hls : Function.Surjective l) (Z Z' : Cmp D c)
    (hinj : Function.Injective (algebraMap (WeightDiamondIwasawaAlgebra D c) Z.A)) (hgood : C.Good Z.gen)
    (hinj' : Function.Injective (algebraMap (WeightDiamondIwasawaAlgebra D c) Z'.A)) (hgood' : C.Good Z'.gen)
    {L : Type} [Field L] (y : Z.A →+* L) (y' : Z'.A →+* L) (he : y.comp Z.π = y'.comp Z'.π)
    (hy : C.Good (y.comp Z.π)) : RingHom.ker Z.π = RingHom.ker Z'.π := by
  obtain ⟨Φ, hi, hmin⟩ := ck l hl hC h64 Z hinj hgood
  obtain ⟨Φ', hi', hmin'⟩ := ck l hl hC h64 Z' hinj' hgood'
  have e : y'.comp Φ' = y.comp Φ := by
    refine RingHom.ext fun x => ?_
    obtain ⟨t, rfl⟩ := incl_surj (base l hl) hls x
    rw [RingHom.comp_apply, RingHom.comp_apply, hi, hi']
    exact (RingHom.congr_fun he t).symm
  have hc : (y.comp Φ).comp (base l hl).incl = y.comp Z.π := by
    ext t; exact congrArg y (hi t)
  obtain ⟨Q, -, hu⟩ := (h64 B D c H C hC C.EisensteinClosureIdeal (base l hl)).1 L (y.comp Φ) (by rw [hc]; exact goodAwayFromIdeal_of_good C _ hy)
  have h1 := hu _ ⟨hmin, fun a ha => by rw [RingHom.mem_ker, RingHom.comp_apply, RingHom.mem_ker.1 ha, map_zero]⟩
  have h2 := hu _ ⟨hmin', by rw [← e]; exact fun a ha => by rw [RingHom.mem_ker, RingHom.comp_apply, ha, map_zero]⟩
  exact le_antisymm ((ker_le_iff l hl hls hi hi').1 (h1.trans h2.symm).le)
    ((ker_le_iff l hl hls hi' hi).1 (h2.trans h1.symm).le)

end
end ArtinGaloisProofs.AnchorFamilyExistence
