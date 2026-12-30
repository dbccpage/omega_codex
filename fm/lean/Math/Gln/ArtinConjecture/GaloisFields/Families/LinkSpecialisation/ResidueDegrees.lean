import Gln.ArtinConjecture.GaloisFields.Families.LinkSpecialisation.LyingOver

set_option autoImplicit false
set_option linter.style.haveILetI false

open scoped Classical NumberField Polynomial
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BImp ArtinGalois.BNodes
noncomputable section
namespace ArtinGaloisProofs.IntegralLiftHeckePoint

section ResidueDegree₂
open scoped NumberField

theorem card_subring_pow {Ω : Type} [CommRing Ω] [IsDomain Ω] (R R' : Subring Ω) (h : R ≤ R') [Finite R'] :
    ∃ d, Nat.card R' = Nat.card R ^ d := by
  haveI : Finite R := Finite.Set.subset (R' : Set Ω) h
  haveI := Fintype.ofFinite R
  haveI := Fintype.ofFinite R'
  letI : Field R := Fintype.fieldOfDomain R
  letI : Algebra R R' := (Subring.inclusion h).toAlgebra
  refine ⟨Module.finrank R R', ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Module.card_eq_pow_finrank (K := R) (V := R')

def resMap (k : DworkFamily.St.Fld) (P : Ideal DworkFamily.St.Zb) : 𝓞 k →+* DworkFamily.St.Zb ⧸ P :=
  (Ideal.Quotient.mk P).comp (algebraMap (𝓞 k) DworkFamily.St.Zb)

theorem qN_eq_card_range_resMap (k : DworkFamily.St.Fld) (P : Ideal DworkFamily.St.Zb) : DworkFamily.St.qN k P = Nat.card (resMap k P).range := by
  have hk : RingHom.ker (resMap k P) = P.under (𝓞 k) := by
    ext a
    simp only [RingHom.mem_ker, resMap, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    rfl
  unfold DworkFamily.St.qN
  rw [← hk]
  exact Nat.card_congr (RingHom.quotientKerEquivRange _).toEquiv

theorem range_mono {k k' : DworkFamily.St.Fld} (h : k ≤ k') (P : Ideal DworkFamily.St.Zb) :
    (resMap k P).range ≤ (resMap k' P).range := by
  rintro _ ⟨a, rfl⟩
  refine ⟨NumberField.RingOfIntegers.mapRingHom (IntermediateField.inclusion h).toRingHom a, ?_⟩
  rfl

theorem resDeg_holds : ResDeg := by
  intro p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 K0 _ hK0 hSol P hP hp f hf
  haveI := hP
  have h12 : K0 ⊔ d2.k ⊔ d9.F ≤ d9.K := by
    rw [ArtinGalois.Data.I9.K, ArtinGalois.Data.Kf]
    exact le_sup_left.trans' (sup_le_sup_right (sup_le_sup_right hSol.1 _) _)
  have h23 : d9.K ≤ d9.K ⊔ d6.Mt := le_sup_left
  have m12 := range_mono h12 P
  have m23 := range_mono h23 P
  rw [qN_eq_card_range_resMap, qN_eq_card_range_resMap] at hf ⊢
  rw [qN_eq_card_range_resMap]
  set R1 := (resMap (K0 ⊔ d2.k ⊔ d9.F) P).range
  set R2 := (resMap d9.K P).range
  set R3 := (resMap (d9.K ⊔ d6.Mt) P).range
  have two : ∀ R : Subring (DworkFamily.St.Zb ⧸ P), Finite R → 2 ≤ Nat.card R := fun R hR => by
    haveI := hR
    have : (0 : R) ≠ 1 := by
      intro h; exact zero_ne_one (congrArg Subtype.val h)
    haveI : Nontrivial R := ⟨⟨0, 1, this⟩⟩
    exact Finite.one_lt_card
  by_cases hq : Nat.card R1 = 0
  · have hR1 : Infinite R1 := (Nat.card_eq_zero.mp hq).resolve_left (fun h => h.elim ⟨0, zero_mem _⟩)
    have hR2 : Nat.card R2 = 0 := by
      haveI : Infinite R2 := Infinite.of_injective (Subring.inclusion m12) (Subring.inclusion_injective m12)
      exact Nat.card_eq_zero_of_infinite
    have hf0 : f ≠ 0 := by
      rintro rfl
      rw [pow_zero] at hf
      haveI : Finite R3 := Nat.finite_of_card_ne_zero (by rw [hf]; exact one_ne_zero)
      have := two R3 inferInstance
      omega
    refine ⟨f, 1, (mul_one f).symm, ?_, ?_⟩
    · rw [hR2, hq, zero_pow hf0]
    · rw [hf, hR2, hq, zero_pow hf0, pow_one]
  · haveI : Finite R1 := Nat.finite_of_card_ne_zero hq
    have hq2 := two R1 inferInstance
    haveI : Finite R3 := Nat.finite_of_card_ne_zero (by rw [hf]; exact pow_ne_zero _ hq)
    haveI : Finite R2 := Finite.Set.subset (R3 : Set _) m23
    obtain ⟨a, ha⟩ := card_subring_pow R1 R2 m12
    obtain ⟨b, hb⟩ := card_subring_pow R2 R3 m23
    refine ⟨a, b, ?_, ha, hb⟩
    rw [hb, ha, ← pow_mul] at hf
    exact (Nat.pow_right_injective hq2 hf).symm

end ResidueDegree₂

theorem pointX1_of_hat (hH : IntegralExtensionHeckeMap) : ArtinGalois.BNodes34.PointX1 :=
  pointX1_of_split resDeg_holds linkSpecialisationAtFirstPoint_holds hH

end ArtinGaloisProofs.IntegralLiftHeckePoint
