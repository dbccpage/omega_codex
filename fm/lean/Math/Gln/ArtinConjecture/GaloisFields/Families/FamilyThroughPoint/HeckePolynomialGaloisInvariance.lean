import Gln.ArtinConjecture.GaloisFields.Families.GaloisInvariance.HeckePolynomialStatement
import Gln.ArtinConjecture.GaloisFields.Families.InvariantForms.GaloisAction
import Gln.ArtinConjecture.GaloisFields.Families.LevelZeroPoints.LevelMaps
import Gln.ArtinConjecture.GaloisFields.Families.InvariantFamily.GaloisActionPlaces
set_option autoImplicit false
open scoped Classical Pointwise
open NumberField IsDedekindDomain Filter
noncomputable section
namespace ArtinGaloisProofs.f2_21inv2
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)
variable {B : Base} {D : Datum B} {c : Coef B}

theorem map_qz_natCast {R : Type} [CommRing R] (f : R →+* R) (N : ℕ) (e : ℤ) : f (ringZPow (N : R) e) = ringZPow (N : R) e := by
  unfold ringZPow
  split_ifs
  · rw [map_pow, map_natCast]
  · rw [map_pow]
    congr 1
    by_cases hu : IsUnit (N : R)
    · obtain ⟨u, hu⟩ := hu
      rw [← hu, Ring.inverse_unit]
      refine left_inv_eq_right_inv (a := (u : R)) ?_ u.mul_inv
      conv_lhs => arg 2; rw [hu, ← map_natCast f N, ← hu]
      rw [← map_mul, Units.inv_mul, map_one]
    · rw [Ring.inverse_non_unit _ hu, map_zero]

theorem galK_and_mem_gal_of_mem_gal {g : AbsGaloisRat} (hg : g ∈ Gal D.kF) (hG : D.IsGal) : GalK D g ∧ g ∈ Gal B.E := by
  have hE : B.E ≤ D.kF := le_sup_left
  have hF : D.F ≤ D.kF := le_sup_right
  have h1 : g ∈ Gal D.F := IntermediateField.fixingSubgroup_antitone hF hg
  exact ⟨⟨h1, hG g h1⟩, IntermediateField.fixingSubgroup_antitone hE hg⟩

theorem mem_Rn {g : AbsGaloisRat} (hK : GalK D g) (w : RamanujanSelberg.Pl D.K) (n : ℕ) :
    D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) (mvF g w) ↔ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w :=
  ArtinGaloisProofs.f7_72.mv_in hK (ArtinGaloisProofs.f7_72.mvF_spec w) _

theorem absNorm_mvF {g : AbsGaloisRat} (hK : GalK D g) (w : RamanujanSelberg.Pl D.K) :
    Ideal.absNorm (mvF g w).asIdeal = Ideal.absNorm w.asIdeal :=
  ArtinGaloisProofs.f2_22.mv_absNorm hK (ArtinGaloisProofs.f7_72.mvF_spec w)

theorem actT_T_eq_T_mvF {n : ℕ} {g : AbsGaloisRat} (hK : GalK D g) (hE : g ∈ Gal B.E) (w : PlaceOutsideLevel D n) (i : ℕ) (h : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) (mvF g w.1)) :
    ArtinGaloisProofs.f7_71.heckeGaloisAction n hK (T D c n w i) = T D c n ⟨mvF g w.1, h⟩ i := by
  by_cases hi : 0 < i ∧ i ≤ D.N
  · exact (ArtinGaloisProofs.f7_71.heckeGaloisAction_heckeOperator hK w hi.1 hi.2).1 hE
  · unfold T
    rw [dif_neg hi, dif_neg hi]
    split_ifs <;> simp

def cf (D : Datum B) (c : Coef B) (w : ℕ → RamanujanSelberg.Pl D.K) (i : ℕ) : bT D c :=
  show ∀ n, AbstractLevelHeckeAlgebra D c n from fun n =>
    if h : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) (w n) then (LevelHeckePolynomial D c n ⟨w n, h⟩).coeff i else if i = 0 then 1 else 0

theorem actRel_cf {g : AbsGaloisRat} (hK : GalK D g) (hE : g ∈ Gal B.E) (w : ℕ → RamanujanSelberg.Pl D.K) (i : ℕ) :
    ActRel g (cf D c w i) (cf D c (fun n => mvF g (w n)) i) := fun n => by
  obtain ⟨P, hP⟩ := Ideal.Quotient.mk_surjective ((cf D c w i).at n)
  refine ⟨P, hP, ?_⟩
  rw [← ArtinGaloisProofs.f7_71.heckeGaloisAction_mk hK, show AbstractLevelHeckeAlgebra.mk D c P = (cf D c w i).at n from hP]
  show ArtinGaloisProofs.f7_71.heckeGaloisAction n hK (cf D c w i n) = cf D c (fun n => mvF g (w n)) i n
  simp only [cf]
  by_cases h : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) (w n)
  · have h' : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) (mvF g (w n)) := fun e => h ((mem_Rn hK _ _).1 e)
    rw [dif_pos h, dif_pos h']
    simp only [LevelHeckePolynomial, Polynomial.finsetSum_coeff, map_sum, Polynomial.coeff_monomial]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rw [map_mul, map_mul, map_pow, map_neg, map_one, map_qz_natCast, actT_T_eq_T_mvF hK hE ⟨w n, h⟩ j h', absNorm_mvF hK]
    · exact map_zero _
  · have h' : ¬ ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) (mvF g (w n)) := fun e => h fun e' => e ((mem_Rn hK _ _).2 e')
    rw [dif_neg h, dif_neg h']
    split_ifs <;> simp

theorem gen_inv [CanP] (hC : CanHyp) {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0) {g : AbsGaloisRat} (hK : GalK D g)
    {t t' : bT D c} (h : ActRel g t t') : 𝓕.π t' = 𝓕.π t := by
  obtain ⟨H, C, hG, -⟩ := hC B D c 𝔊 𝓕.ok.1 𝓕.can
  subst hG
  have hg : C.Good 𝓕.toCmp.gen := 𝓕.good
  exact IsFractionRing.injective 𝓕.A (FractionRing 𝓕.A) (hg.2.1.2.1 g hK t t' h)

end ArtinGaloisProofs.f2_21inv2

open DworkFamily.St (AbsGaloisRat Gal) in
theorem ArtinGalois.Fam.heckePolynomialGaloisInvariant_holds : ArtinGalois.Fam.HeckePolynomialGaloisInvariant := by
  unfold ArtinGalois.Fam.HeckePolynomialGaloisInvariant
  intro _ hC B D c 𝔊 φ0 𝓕 hG γ hγ w
  obtain ⟨hK, hE⟩ := ArtinGaloisProofs.f2_21inv2.galK_and_mem_gal_of_mem_gal hγ hG
  show (LimitHeckePolynomial₂ D c _).map 𝓕.πT = (LimitHeckePolynomial₂ D c w).map 𝓕.πT
  simp only [ArtinGalois.Fam.LimitHeckePolynomial₂, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  show (Polynomial.monomial i (ArtinGaloisProofs.f2_21inv2.cf D c _ i)).map 𝓕.πT = (Polynomial.monomial i (ArtinGaloisProofs.f2_21inv2.cf D c w i)).map 𝓕.πT
  rw [Polynomial.map_monomial, Polynomial.map_monomial]
  refine congrArg (Polynomial.monomial i) ?_
  exact congrArg (algebraMap 𝓕.A 𝓕.TT) (ArtinGaloisProofs.f2_21inv2.gen_inv hC 𝓕 hK (ArtinGaloisProofs.f2_21inv2.actRel_cf hK hE w i))
