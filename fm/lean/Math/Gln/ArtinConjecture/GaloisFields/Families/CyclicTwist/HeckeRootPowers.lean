import Gln.ArtinConjecture.GaloisFields.Families.CyclicTwist.PointStatement
import Gln.ArtinConjecture.GaloisFields.Families.FamilyBaseChange.HeckePolynomialPowers
import Gln.ArtinConjecture.GaloisFields.Families.OccurringSystems.SatakeParametersOfPoint
import Gln.ArtinConjecture.GaloisFields.Families.BasePointBaseChange.HeckePolynomials
import Gln.ArtinConjecture.GaloisFields.Families.ArithmeticPoints.QuadraticRelation
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicBaseChange.PlacesBelow
import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.PlacesBelow
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.WeakTransfers
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.DescendedCuspSystem
open ArtinGalois.Fam ArtinGalois.Fam.SubfieldDescentStep ArtinGalois.Fam.DescentMinimalPrime
open DworkFamily.St (Fld Ql AbsGaloisRat Gal IsFrob Zb)

theorem pull {K K' : Fld} [NumberField K] [NumberField K'] (h : K ≤ K') {P : RamanujanSelberg.Pl K → Prop}
    (hP : ∀ᶠ v in cofinite, P v) : ∀ᶠ w : RamanujanSelberg.Pl K' in cofinite, P (AutomorphicTensorProduct.und h w) := by
  let _ := ArtinGaloisProofs.F8B_loc.alg h
  refine (ArtinGaloisProofs.WeakTransferDataEquality.under_ae (F := K) (K := K') hP).mono fun w hw => ?_
  rwa [← ArtinGaloisProofs.F8T_form.eq_placeBelow_of_liesOver h (ArtinGaloisProofs.F8B_loc.liesOver_under₄ h w)]

theorem isobaric_satake_card_eq_rank {K : Fld} [NumberField K] (S : RamanujanSelberg.RealIsobaricSum K) {w : RamanujanSelberg.Pl K} {a : Multiset ℂ} (h : S.HasIsobaricSatakeParameters w a) :
    a.card = S.rank := by
  obtain ⟨b, hb, rfl⟩ := h
  rw [Multiset.card_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Multiset.card_map, (hb i).1]

section key
variable {B : Base} {D1 D2 : Datum B} {c : Coef B}

theorem map_heckeCoeff_eq_powerCoeff {L : DatumLiesOver D1 D2} {τ : ∀ n, AbstractLevelHeckeAlgebra D2 c n →+* AbstractLevelHeckeAlgebra D1 c n} {τT : bT D2 c →+* bT D1 c}
    (hτ : IsBaseChangeHeckeMap L τ τT) {T2 : Cmp D2 c} {z : bT D1 c →+* Ql B.p}
    (hcl : ∀ t, (∀ y ∈ LimitsOfDescents T2 τT, y t = 0) → z t = 0) {w' : RamanujanSelberg.Pl D2.K} {w : RamanujanSelberg.Pl D1.K} {e : ℕ}
    (hov : LiesOverWithResidueDegree w' w e) (hw : Off D1 fun _ => w) (hw' : Off D2 fun _ => w') (k : ℕ) :
    z (τT ((LimitHeckePolynomial₂ D2 c fun _ => w').coeff k)) = ArtinGaloisProofs.F9o_uniq.rootPowerCoeff D1.N e ((LimitHeckePolynomial₂ D1 c fun _ => w).map z) k := by
  rw [← ArtinGaloisProofs.F9o_uniq.map_rootPowerCoeff, ← sub_eq_zero, ← map_sub]
  refine hcl _ fun y hy => ?_
  obtain ⟨⟨χ, -, Fs, ⟨f, -, hlim⟩, -⟩, -⟩ := hy
  refine tendsto_nhds_unique (hlim _) (tendsto_const_nhds.congr' ?_)
  filter_upwards [hτ.2.2, hw, hw'] with n hn hwn hw'n
  have h1 := ArtinGaloisProofs.F9o_uniq.coeff_at (hn.1 ⟨w', hw'n⟩ ⟨w, hwn⟩ e hov) (f n) k
  have e1 : prT D1 c n (τT ((LimitHeckePolynomial₂ D2 c fun _ => w').coeff k)) = τ n ((LevelHeckePolynomial D2 c n ⟨w', hw'n⟩).coeff k) := by
    rw [show prT D1 c n (τT ((LimitHeckePolynomial₂ D2 c fun _ => w').coeff k)) = τ n (prT D2 c n ((LimitHeckePolynomial₂ D2 c fun _ => w').coeff k))
      from hτ.1 _ n, ← coeff_map, ArtinGaloisProofs.F9o_uniq.map_heckePolynomial_levelProj (fun _ => w') n hw'n]
  have e2 : prT D1 c n (ArtinGaloisProofs.F9o_uniq.rootPowerCoeff D1.N e (LimitHeckePolynomial₂ D1 c fun _ => w) k) =
      ArtinGaloisProofs.F9o_uniq.rootPowerCoeff D1.N e (LevelHeckePolynomial D1 c n ⟨w, hwn⟩) k := by
    rw [ArtinGaloisProofs.F9o_uniq.map_rootPowerCoeff, ArtinGaloisProofs.F9o_uniq.map_heckePolynomial_levelProj (fun _ => w) n hwn]
  show (0 : Ql B.p) = f n (prT D1 c n (_ - _))
  rw [map_sub, e1, e2, map_sub, ← coeff_map, h1, sub_self]

theorem sat_rel (hO : CoefficientRingProperties) {L : DatumLiesOver D1 D2} {τ : ∀ n, AbstractLevelHeckeAlgebra D2 c n →+* AbstractLevelHeckeAlgebra D1 c n} {τT : bT D2 c →+* bT D1 c}
    (hτ : IsBaseChangeHeckeMap L τ τT) {T2 : Cmp D2 c} {x2 : T2.A →+* Ql B.p} {z : bT D1 c →+* Ql B.p}
    (hcl : ∀ t, (∀ y ∈ LimitsOfDescents T2 τT, y t = 0) → z t = 0) (hzτ : z.comp τT = x2.comp T2.π) (hN : D2.N = D1.N)
    {χ : Arith D2} {φ2 : RamanujanSelberg.G D2.K D2.N → ℂ} (hpt : IsOldFormLimitPoint χ (x2.comp T2.π) φ2)
    {w' : RamanujanSelberg.Pl D2.K} {w : RamanujanSelberg.Pl D1.K} {e : ℕ} (hov : LiesOverWithResidueDegree w' w e) (hw : Off D1 fun _ => w)
    (hw' : Off D2 fun _ => w') (hS0 : ¬ D1.LiesAbovePlaceSet₂ D1.S0 w) {a : Multiset ℂ} (hc : a.card = D1.N)
    (ha : ∀ j, 0 < j → j ≤ D1.N → ArtinGalois.CohomologicalHeckeSystems.ev D1 w j a = B.iC (z (heckeOperatorFamily w j)))
    {a' : Multiset ℂ} (ha' : HasSatakeParameters₂ w' φ2 a') (hc' : a'.card = D2.N) : a' = a.map (· ^ e) := by
  have hP : (LimitHeckePolynomial₂ D1 c fun _ => w).map z = hp B a := ArtinGaloisProofs.GenEigenLimitMap.map_HW_eq_heckePolynomial hS0 z a hc ha
  have hQ : (LimitHeckePolynomial₂ D2 c fun _ => w').map (x2.comp T2.π) = hp B a' := ArtinGaloisProofs.OldPointHeckePolynomials.map_HW_const_eq_satake_poly hO hpt.2 hw' ha'
  have hPR : PowRoots D1.N e ((LimitHeckePolynomial₂ D1 c fun _ => w).map z) ((LimitHeckePolynomial₂ D2 c fun _ => w').map (x2.comp T2.π)) := by
    refine ArtinGaloisProofs.F9o_uniq.of_coeff (fun L _ _ y => ArtinGaloisProofs.FamilyInductionBase.limitHeckePolynomial_exists_eq_prod z y (fun _ => w)) fun k => ?_
    rw [coeff_map, ← hzτ, RingHom.comp_apply, map_heckeCoeff_eq_powerCoeff hτ hcl hov hw hw' k]
  have h := ArtinGaloisProofs.HeckePointsOverArithmetic.pow_rel (RingHom.id _) hPR a (by rw [Polynomial.map_id, hP]) hc
  rw [Polynomial.map_id, hQ] at h
  exact ArtinGaloisProofs.OldPointHeckePolynomials.hp_inj w' hc' (by rw [Multiset.card_map, hc, hN]) h

end key
end ArtinGaloisProofs.DescendedCuspSystem
