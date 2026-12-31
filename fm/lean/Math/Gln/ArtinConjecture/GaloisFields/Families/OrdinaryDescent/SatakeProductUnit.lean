import Gln.ArtinConjecture.GaloisFields.Families.OrdinaryDescent.Statement
import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.PlacesBelow
import Gln.ArtinConjecture.GaloisFields.Parts.AuxiliaryFamily
import Gln.ArtinConjecture.GaloisFields.Families.FamilyBaseChange.SymmetricFunctionIntegrality
import Gln.ArtinConjecture.GaloisFields.Families.BasePointForm.OrdinaryPoint
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.HeckePolynomialSplitting
import Gln.ArtinConjecture.GaloisFields.LocalFields.CoefficientRings.FiniteExtensionIntegers
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DihedralDescent.PlacesAndFrobenius
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CyclicDescentOldform
open ArtinGalois.Fam ArtinGalois.Fam.FixedComponentDescentParts
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep cyc)
open LocalCorrespondence (lf)

variable {B : Base}

theorem esN (a : Multiset ℂ) (hca : a.card = B.p) : a.esymm B.p = a.prod := by
  simp [Multiset.esymm, ← hca, Multiset.powersetCard_self]

theorem prod_inv_mem {D D' : Datum B} {c : Coef B} (hT : BaseChangeTowerProperties) (hK : D.K ≤ D'.K) (hR : Reach D.K D'.K)
    (hS0p : D'.S0p) {χ' : Arith D'} {φ : RamanujanSelberg.G D.K D.N → ℂ} {φ' : RamanujanSelberg.G D'.K D'.N → ℂ} {y : bT D' c →+* Ql B.p}
    (hlim : LimOf χ' y fun _ => φ') (hy : ∀ t, y t ∈ Oof B c.Ep) (hbc : IsCuspidalBaseChange₃ φ φ') (w : RamanujanSelberg.Pl D.K)
    (hw : (B.p : 𝓞 D.K) ∉ w.asIdeal) (a : Multiset ℂ) (ha : SatAt w φ a)
    (hx : B.iC.symm a.prod ∈ Oof B c.Ep) : (B.iC.symm a.prod)⁻¹ ∈ Oof B c.Ep := by
  haveI := ArtinGaloisProofs.F8T_form.tcK D
  obtain ⟨P, hP⟩ := ArtinGaloisProofs.F8T_form.ex_lies w
  haveI := hP.1
  let w' : RamanujanSelberg.Pl D'.K := ArtinGaloisProofs.DescentsExistUnique.plU D'.K P
  have hov : PlaceLiesAbove w' w := ⟨P, hP.1, rfl, hP.2⟩
  have hund : AutomorphicTensorProduct.und hK w' = w := (ArtinGaloisProofs.F8T_form.eq_placeBelow_of_liesOver hK hov).symm
  obtain ⟨d, hd⟩ := ArtinGaloisProofs.F8T_form.exists_liesOverWithResidueDegree_below hK w'
  rw [hund] at hd
  have hp' : (B.p : 𝓞 D'.K) ∉ w'.asIdeal := by
    intro hm
    apply hw
    have h1 : (B.p : Zb) ∈ P := by
      have h2 : (B.p : 𝓞 D'.K) ∈ P.under (𝓞 D'.K) := hm
      simpa [Ideal.under, Ideal.mem_comap] using h2
    rw [← hP.2]
    simpa [Ideal.under, Ideal.mem_comap] using h1
  have hd0 : d ≠ 0 := by
    rintro rfl
    have h3 := hd.2
    rw [pow_zero, Ideal.absNorm_eq_one_iff] at h3
    exact w'.isPrime.ne_top h3
  have ha' : SatAt w' φ' (a.map (· ^ d)) := (hT B D.K D'.K D.N B.fp.out.pos hR φ φ' hbc).1 w' w d a hd ha
  have hoff := ArtinGaloisProofs.FamilyInductionBase.off_const hS0p w' hp'
  obtain ⟨f, hf, hl⟩ := hlim
  have hca : a.card = B.p := by obtain ⟨ψ, -, -, hsat⟩ := ha; exact hsat.1
  let t : bT D' c := fun n => if h : ¬ D'.LiesAbovePlaceSet₂ (↑D'.S0 ∪ D'.AuxiliaryPlaceSet₂ n) w' then
    AbstractLevelHeckeAlgebra.mk D' c (MvPolynomial.X (Sum.inr ⟨w', h⟩)) else 0
  have hev : ∀ᶠ n in NatHyperfilter₂, f n (t n) = (B.iC.symm a.prod ^ d)⁻¹ := by
    filter_upwards [hoff, hf] with n hn hn'
    have e := congrArg (f n) (ArtinGaloisProofs.AnchorFamilyExistence.inl_inr (c := c) (⟨w', hn⟩ : PlaceOutsideLevel D' n))
    rw [map_mul, map_one, ← ArtinGaloisProofs.AnchorFamilyExistence.inl_T, show (lastIndex₂ D').val + 1 = D'.N from Nat.sub_add_cancel B.fp.out.pos,
      hn'.2.2 ⟨w', hn⟩ _ _ B.fp.out.pos le_rfl ha'] at e
    simp only [t, dif_pos hn]
    rw [eq_inv_of_mul_eq_one_right e, Nat.sub_self, mul_zero, pow_zero, one_mul,
      esN _ ((a.card_map (· ^ d)).trans hca), Multiset.prod_map_pow, Multiset.map_id', map_pow]
  have hlimv : y t = (B.iC.symm a.prod ^ d)⁻¹ :=
    tendsto_nhds_unique (hl t) (tendsto_const_nhds.congr' (hev.mono fun n h => h.symm))
  have h1 := hy t
  rw [hlimv] at h1
  rw [ArtinGaloisProofs.F8R_O.mem_Oof] at hx h1 ⊢
  refine ⟨inv_mem hx.1, ?_⟩
  rcases eq_or_ne (B.iC.symm a.prod) 0 with h0 | h0
  · rw [h0, inv_zero, norm_zero]; exact zero_le_one
  · have hpos : 0 < ‖B.iC.symm a.prod‖ ^ d := pow_pos (norm_pos_iff.2 h0) d
    have h2 : 1 ≤ ‖B.iC.symm a.prod‖ ^ d := by
      rw [norm_inv, norm_pow] at h1; exact (inv_le_one₀ hpos).1 h1.2
    have h3 : 1 ≤ ‖B.iC.symm a.prod‖ := (one_le_pow_iff_of_nonneg (norm_nonneg _) hd0).1 h2
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ h3

end ArtinGaloisProofs.CyclicDescentOldform
