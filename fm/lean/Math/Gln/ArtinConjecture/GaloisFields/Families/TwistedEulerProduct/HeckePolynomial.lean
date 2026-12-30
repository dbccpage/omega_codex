import Gln.ArtinConjecture.GaloisFields.Families.TwistedEulerProduct.PolynomialLimits
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.HeckePolynomialSplitting
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TwistedEulerPolynomials₂
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep cyc)

variable [CanP] {B : Base} {D : Datum B} {c : Coef B}

theorem exists_satake_limit_heckePolynomial (hU : Up) (hF : FamilyThroughAnchorTheorems) {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0) :
    IsIntegrallyClosed 𝓕.TT ∧ (∀ h : 𝓕.TT, h ≠ 0 → ∃ χ x Fs, 𝓕.Appr χ x Fs ∧ x h ≠ 0) ∧
    (∀ t : bT D c, (∀ᶠ n in NatHyperfilter₂, t.at n = 0) → 𝓕.π t = 0) ∧
    (∀ χ x Fs w, 𝓕.Appr χ x Fs → Off D w → ∃ a : ℕ → Multiset ℂ, (∀ᶠ n in NatHyperfilter₂, SatAt (w n) (Fs n) (a n)) ∧
      PolynomialTendsto (fun n => hp B (a n)) ((𝓕.FamilyHeckePolynomial w).map x)) := by
  obtain ⟨H, C, rfl, h0, -⟩ := hU.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  obtain ⟨-, h2⟩ := hF B D c H C 𝓕.can h0
  obtain ⟨-, -, -, -, -, -, hic, -, -, hd, -, hz, hoff, -⟩ := h2 φ0 𝓕
  exact ⟨hic, hd, hz, hoff⟩

omit [CanP] in
theorem exp_zero (B : Base) : (((B.p * (B.p - 1) / 2 : ℕ) : ℤ) - ((B.p * B.b : ℕ) : ℤ)) = 0 := by
  have h1 : B.p - 1 = 2 * B.b := by rw [B.hp]; omega
  have h2 : B.p * (B.p - 1) / 2 = B.p * B.b := by
    rw [h1, show B.p * (2 * B.b) = 2 * (B.p * B.b) by ring, Nat.mul_div_cancel_left _ (by norm_num)]
  rw [h2, sub_self]

theorem coeff_N (n : ℕ) (w : PlaceOutsideLevel D n) : (LevelHeckePolynomial D c n w).coeff D.N = (-1) ^ D.N * T D c n w D.N := by
  simp only [LevelHeckePolynomial, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_self, if_true]
  have : (((D.N * (D.N - 1) / 2 : ℕ) : ℤ) - ((D.N * B.b : ℕ) : ℤ)) = 0 := exp_zero B
  rw [this]
  simp [ringZPow]

theorem t_N_unit (n : ℕ) (w : PlaceOutsideLevel D n) : IsUnit (T D c n w D.N) := by
  have hpos : 0 < D.N ∧ D.N ≤ D.N := ⟨by have := B.h7; unfold Datum.N; omega, le_rfl⟩
  have hT : T D c n w D.N = AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inl (w, lastIndex₂ D))) := by
    rw [T, dif_pos hpos]
    rfl
  rw [hT]
  refine IsUnit.of_mul_eq_one (AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inr w))) ?_
  show (Ideal.Quotient.mk (heckeRelationIdeal D c n) (MvPolynomial.X (Sum.inl (w, lastIndex₂ D))) *
    Ideal.Quotient.mk (heckeRelationIdeal D c n) (MvPolynomial.X (Sum.inr w)) : MvPolynomial (Gen D n) (LevelWeightDiamondAlgebra D c n) ⧸ heckeRelationIdeal D c n) = 1
  rw [← map_mul, ← map_one (Ideal.Quotient.mk (heckeRelationIdeal D c n))]
  exact Ideal.Quotient.eq.2 (Ideal.subset_span ⟨w, rfl⟩)

theorem lc_unit (n : ℕ) (w : PlaceOutsideLevel D n) : IsUnit ((LevelHeckePolynomial D c n w).coeff D.N) := by
  rw [coeff_N]
  exact ((isUnit_neg_one (α := AbstractLevelHeckeAlgebra D c n)).pow _).mul (t_N_unit n w)

theorem ht_coeff_zero {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0) (w : ℕ → RamanujanSelberg.Pl D.K) :
    (𝓕.FamilyHeckePolynomial w).coeff 0 = 1 := by
  rw [FamilyThroughAnchor.FamilyHeckePolynomial, coeff_map, ArtinGaloisProofs.FamilyInductionBase.coeff_zero_limitHeckePolynomial, map_one]

theorem ht_natDegree {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0) (w : ℕ → RamanujanSelberg.Pl D.K) :
    (𝓕.FamilyHeckePolynomial w).natDegree ≤ D.N :=
  (natDegree_map_le).trans (ArtinGaloisProofs.FamilyInductionBase.natDegree_limitHeckePolynomial_le w)

theorem ht_lc_unit (hU : Up) (hF : FamilyThroughAnchorTheorems) {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0)
    {w : ℕ → RamanujanSelberg.Pl D.K} (hw : Off D w) : IsUnit ((𝓕.FamilyHeckePolynomial w).coeff D.N) := by
  obtain ⟨-, -, hz, -⟩ := exists_satake_limit_heckePolynomial hU hF 𝓕
  set a : bT D c := (LimitHeckePolynomial₂ D c w).coeff D.N with ha
  let u : bT D c := fun n => Ring.inverse (a n)
  have hev : ∀ᶠ n in NatHyperfilter₂, (a * u - 1 : bT D c).at n = 0 := by
    filter_upwards [hw] with n hn
    show a n * Ring.inverse (a n) - 1 = 0
    have han : a n = (LevelHeckePolynomial D c n ⟨w n, hn⟩).coeff D.N := by
      rw [ha, ArtinGaloisProofs.FamilyInductionBase.coeff_limitHeckePolynomial, if_pos (Finset.mem_range.2 (Nat.lt_succ_self _))]
      show (if h : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) (w n) then (LevelHeckePolynomial D c n ⟨w n, h⟩).coeff D.N else
        if D.N = 0 then 1 else 0) = _
      rw [dif_pos hn]
    rw [han, Ring.mul_inverse_cancel _ (lc_unit n _), sub_self]
  have h1 := hz _ hev
  rw [map_sub, map_mul, map_one, sub_eq_zero] at h1
  rw [FamilyThroughAnchor.FamilyHeckePolynomial, coeff_map]
  refine IsUnit.of_mul_eq_one (𝓕.πT u) ?_
  rw [← map_mul, FamilyThroughAnchor.πT, RingHom.comp_apply, map_mul, h1, map_one]

end ArtinGaloisProofs.TwistedEulerPolynomials₂
