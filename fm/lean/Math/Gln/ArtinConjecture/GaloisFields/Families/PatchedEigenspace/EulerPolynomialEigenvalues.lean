import Gln.ArtinConjecture.GaloisFields.Families.PatchedEigenspace.ClassAtPoint
import Gln.ArtinConjecture.GaloisFields.LFunctions.EulerPolynomials.SatakeParameters
set_option autoImplicit false
open NumberField Matrix ArtinSoluble ArtinSoluble.Z
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FieldExtensionEigenCoefficients

theorem iota_eq {J : ArtinGalois.Fam.Base} {B : ArtinSoluble.Z.Base J.p} (hB : ArtinGalois.ZZ.FitsZ B) (z : ℂ) :
    B.ι z = algebraMap (PadicAlgCl J.p) ℂ_[J.p] (J.iC.symm z) := by
  have := hB.ι (J.iC.symm z)
  rw [RingEquiv.apply_symm_apply] at this
  exact this

theorem eig_coef {J : ArtinGalois.Fam.Base} {B : ArtinSoluble.Z.Base J.p} (hB : ArtinGalois.ZZ.FitsZ B) {D : ArtinGalois.Fam.Datum J}
    {c : ArtinGalois.Fam.Coef J} {n : ℕ} {χ : ArtinGalois.Fam.Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ}
    {f : ArtinGalois.Fam.AbstractLevelHeckeAlgebra D c n →+* PadicAlgCl J.p} {π : Form} (hF : ArtinGalois.Fam.IsForm n χ φ) (hE : ArtinGalois.Fam.EvF n χ φ f)
    (hO : ArtinGalois.ZZ.IsOf π φ) {v : QPlace} {w : RamanujanSelberg.Pl D.K} (hw : ArtinGalois.Z.Under D.K v w)
    (hoff : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w) {j : ℕ} (hj : j ≤ π.N) :
    algebraMap (PadicAlgCl J.p) ℂ_[J.p] (f (ArtinGalois.Fam.AbstractLevelHeckeAlgebra.mk D c (ArtinGalois.Fam.HeckeGenerator n w j))) =
      (-1) ^ j * (Ideal.absNorm w.asIdeal : ℂ_[J.p]) ^ (j * (π.N - j) / 2) * (π.H B.ι v).coeff j := by
  obtain ⟨pos, cusp, odd, sph, k, inf, rfl⟩ := hO
  obtain ⟨-, ψ, hψ, hψ0, a, ha⟩ := hF.2.2.2.1 w hoff
  have hsat : ArtinGalois.Fam.SatAt w φ a := ⟨ψ, hψ, hψ0, ha⟩
  set π0 : Form := ⟨D.K, ⟨D.N, pos, φ, cusp⟩, 0, odd, sph, k, inf⟩ with hπ0
  have hpl : π0.pl v = w := IsDedekindDomain.HeightOneSpectrum.ext hw.symm
  obtain ⟨-, heul, -, -⟩ := ArtinGaloisProofs.EulerPolynomialBaseChange.euler_satAt (π := π0) (w := w) rfl hsat
  have hN : π0.N = D.N := rfl
  have hH : (π0.H B.ι v).coeff j = B.ι ((-1) ^ j * a.esymm j) := by
    rw [Form.H, Polynomial.coeff_map, hpl, heul, ofRoots_coeff]
  rw [hH, hN, map_mul, map_pow, map_neg, map_one,
    show ∀ X Y : ℂ_[J.p], (-1 : ℂ_[J.p]) ^ j * X * ((-1) ^ j * Y) = ((-1) ^ j * (-1) ^ j) * (X * Y) from
      fun X Y => by ring, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · have hX : ArtinGalois.Fam.HeckeGenerator n w 0 = (1 : MvPolynomial (ArtinGalois.Fam.Gen D n) (ArtinGalois.Fam.LevelWeightDiamondAlgebra D c n)) := by
      unfold ArtinGalois.Fam.HeckeGenerator
      rw [dif_pos hoff, dif_neg (by omega), if_pos rfl]
    rw [hX]
    have h1 : ArtinGalois.Fam.AbstractLevelHeckeAlgebra.mk D c (1 : MvPolynomial (ArtinGalois.Fam.Gen D n) (ArtinGalois.Fam.LevelWeightDiamondAlgebra D c n)) = 1 := map_one _
    rw [h1, map_one, map_one]
    simp [Multiset.esymm, Multiset.powersetCard_zero_left]
  · have hjN : j ≤ D.N := hj
    have hT : ArtinGalois.Fam.AbstractLevelHeckeAlgebra.mk D c (ArtinGalois.Fam.HeckeGenerator n w j) = ArtinGalois.Fam.T D c n ⟨w, hoff⟩ j := by
      unfold ArtinGalois.Fam.HeckeGenerator ArtinGalois.Fam.T
      rw [dif_pos hoff, dif_pos ⟨hj0, hjN⟩, dif_pos ⟨hj0, hjN⟩]
    rw [hT, hE.2 ⟨w, hoff⟩ j a hj0 hjN hsat, ← iota_eq hB, map_mul, map_pow]
    congr 1
    obtain ⟨t, ht⟩ : 2 ∣ j * (D.N - j) := by
      have hodd : Odd D.N := ⟨J.b, J.hp⟩
      rcases Nat.even_or_odd j with hje | hjo
      · exact Dvd.dvd.mul_right hje.two_dvd _
      · refine Dvd.dvd.mul_left ?_ _
        have := Nat.Odd.sub_odd hodd hjo
        exact this.two_dvd
    rw [ht, Nat.mul_div_cancel_left _ two_pos, pow_mul]
    congr 1
    rw [← map_pow]
    have hq : ((Real.sqrt (RamanujanSelberg.q w) : ℂ)) ^ 2 = ((Ideal.absNorm w.asIdeal : ℕ) : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by unfold RamanujanSelberg.q; positivity)]
      unfold RamanujanSelberg.q
      simp
    rw [hq, map_natCast]
end ArtinGaloisProofs.FieldExtensionEigenCoefficients
