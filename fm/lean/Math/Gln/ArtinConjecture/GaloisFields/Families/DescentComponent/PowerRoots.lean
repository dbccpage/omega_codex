import Gln.ArtinConjecture.GaloisFields.Families.DescentComponent.PointRestriction
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
open NumberField Filter Polynomial
noncomputable section
namespace ArtinGaloisProofs.DescentMinimalPrime
open ArtinGalois.Fam ArtinGalois.Fam.SubfieldDescentStep ArtinGalois.Fam.DescentMinimalPrime
open DworkFamily.St (Fld Ql AbsGaloisRat Gal)

section Pow
variable {B : Base} {D1 D2 : Datum B} {c : Coef B}

def dI (τT : bT D2 c →+* bT D1 c) (w2 : ℕ → RamanujanSelberg.Pl D2.K) (w : ℕ → RamanujanSelberg.Pl D1.K) (f i : ℕ) : bT D1 c :=
  (-1) ^ i * τT (ArtinGaloisProofs.FamilyInductionBase.cst w2 i) -
    MvPolynomial.aeval (fun j : Fin D1.N => (-1) ^ (j.val + 1) * ArtinGaloisProofs.FamilyInductionBase.cst (c := c) w (j.val + 1))
      (ArtinGaloisProofs.F8R_T.pr D1.N f i)

theorem neg_one_sq' {R : Type} [CommRing R] (k : ℕ) : ((-1 : R) ^ k) * (-1) ^ k = 1 := by
  rw [← mul_pow]; simp

theorem dI_eq_zero_of_limOf (L : DatumLiesOver D1 D2) (τ : ∀ n, AbstractLevelHeckeAlgebra D2 c n →+* AbstractLevelHeckeAlgebra D1 c n) (τT : bT D2 c →+* bT D1 c) (hτ : IsBaseChangeHeckeMap L τ τT)
    (w2 : ℕ → RamanujanSelberg.Pl D2.K) (w : ℕ → RamanujanSelberg.Pl D1.K) (f : ℕ) (hoff : Off D2 w2)
    (hov : ∀ᶠ n in NatHyperfilter₂, LiesOverWithResidueDegree (w2 n) (w n) f)
    (hIn : ∀ n, ¬ D2.LiesAbovePlaceSet₂ (↑D2.S0 ∪ D2.AuxiliaryPlaceSet₂ n) (w2 n) → LiesOverWithResidueDegree (w2 n) (w n) f → ¬ D1.LiesAbovePlaceSet₂ (↑D1.S0 ∪ D1.AuxiliaryPlaceSet₂ n) (w n))
    (χ : Arith D1) (y : bT D1 c →+* Ql B.p) (Fs : ℕ → RamanujanSelberg.G D1.K D1.N → ℂ) (hy : LimOf χ y Fs) (i : ℕ) :
    y (dI τT w2 w f i) = 0 := by
  obtain ⟨fs, -, hlim⟩ := hy
  refine tendsto_nhds_unique (hlim (dI τT w2 w f i)) (tendsto_const_nhds.congr' ?_)
  filter_upwards [hτ.2.2, hoff, hov] with n hn hn2 hnov
  have hn1 := hIn n hn2 hnov
  obtain ⟨α, hα1, hα2⟩ := hn.1 ⟨w2 n, hn2⟩ ⟨w n, hn1⟩ f hnov (Ql B.p) (fs n)
  let g : bT D1 c →+* Ql B.p := (fs n).comp (Pi.evalRingHom (fun n => AbstractLevelHeckeAlgebra D1 c n) n)
  have hg : ∀ t : bT D1 c, fs n (t n) = g t := fun t => rfl
  have h1 : ∀ k, g (ArtinGaloisProofs.FamilyInductionBase.cst (c := c) w k) = (-1) ^ k * ArtinGaloisProofs.F8R_T.es α k := by
    intro k
    show fs n (ArtinGaloisProofs.FamilyInductionBase.cst (c := c) w k n) = _
    simp only [ArtinGaloisProofs.FamilyInductionBase.cst, dif_pos hn1]
    rw [← ArtinGaloisProofs.F8R_T.coeff_prod', ← hα1, coeff_map]
  have h2 : ∀ k, g (τT (ArtinGaloisProofs.FamilyInductionBase.cst (c := c) w2 k)) = (-1) ^ k * ArtinGaloisProofs.F8R_T.es (fun j => α j ^ f) k := by
    intro k
    show fs n ((τT (ArtinGaloisProofs.FamilyInductionBase.cst (c := c) w2 k)).at n) = _
    rw [hτ.1]
    simp only [bT.at, ArtinGaloisProofs.FamilyInductionBase.cst, dif_pos hn2]
    rw [← ArtinGaloisProofs.F8R_T.coeff_prod', ← hα2, coeff_map, coeff_map]
  symm
  rw [hg, dI, map_sub, ArtinGaloisProofs.F8R_T.map_aeval_int, map_mul, map_pow, map_neg, map_one, h2]
  have h3 : (fun j : Fin D1.N => g ((-1) ^ (j.val + 1) * ArtinGaloisProofs.FamilyInductionBase.cst (c := c) w (j.val + 1))) =
      fun j : Fin D1.N => ArtinGaloisProofs.F8R_T.es α (j.val + 1) := by
    funext j
    rw [map_mul, map_pow, map_neg, map_one, h1, ← mul_assoc, neg_one_sq', one_mul]
  rw [h3, ArtinGaloisProofs.F8R_T.aeval_esymm_powerPolynomial, ← mul_assoc, neg_one_sq', one_mul, sub_self]

end Pow

section PowT
variable {B : Base} {D1 D2 : Datum B} {c : Coef B}

theorem cst_zero {D : Datum B} (w : ℕ → RamanujanSelberg.Pl D.K) : ArtinGaloisProofs.FamilyInductionBase.cst (c := c) w 0 = 1 := by
  have h := ArtinGaloisProofs.FamilyInductionBase.coeff_limitHeckePolynomial (c := c) w 0
  rw [ArtinGaloisProofs.FamilyInductionBase.coeff_zero_limitHeckePolynomial, if_pos (by simp)] at h
  exact h.symm

theorem powRoots_gen {R : Type} [CommRing R] (T2 : Cmp D2 c) (τT : bT D2 c →+* bT D1 c) (πT : bT D1 c →+* R)
    (hπ : ∀ t, (∀ y ∈ LimitsOfDescents T2 τT, y t = 0) → πT t = 0)
    (L : DatumLiesOver D1 D2) (τ : ∀ n, AbstractLevelHeckeAlgebra D2 c n →+* AbstractLevelHeckeAlgebra D1 c n) (hτ : IsBaseChangeHeckeMap L τ τT)
    (hN : D2.N = D1.N) (w2 : ℕ → RamanujanSelberg.Pl D2.K) (w : ℕ → RamanujanSelberg.Pl D1.K) (f : ℕ) (hoff : Off D2 w2)
    (hov : ∀ᶠ n in NatHyperfilter₂, LiesOverWithResidueDegree (w2 n) (w n) f)
    (hIn : ∀ n, ¬ D2.LiesAbovePlaceSet₂ (↑D2.S0 ∪ D2.AuxiliaryPlaceSet₂ n) (w2 n) → LiesOverWithResidueDegree (w2 n) (w n) f → ¬ D1.LiesAbovePlaceSet₂ (↑D1.S0 ∪ D1.AuxiliaryPlaceSet₂ n) (w n)) :
    PowRoots D1.N f ((LimitHeckePolynomial₂ D1 c w).map πT) (((LimitHeckePolynomial₂ D2 c w2).map τT).map πT) := by
  refine ArtinGaloisProofs.F8R_T.powRoots_of _ _ (fun k => πT ((-1) ^ k * ArtinGaloisProofs.FamilyInductionBase.cst (c := c) w k))
    (fun k => πT ((-1) ^ k * τT (ArtinGaloisProofs.FamilyInductionBase.cst (c := c) w2 k))) (fun k => ?_) (fun k => ?_) ?_ ?_ ?_
  · rw [coeff_map, ArtinGaloisProofs.FamilyInductionBase.coeff_limitHeckePolynomial]
    simp only [Finset.mem_range, Nat.lt_succ_iff]
    split_ifs with hk
    · rw [map_mul, map_pow, map_neg, map_one, ← mul_assoc, neg_one_sq', one_mul]
    · exact map_zero _
  · rw [coeff_map, coeff_map, ArtinGaloisProofs.FamilyInductionBase.coeff_limitHeckePolynomial, hN]
    simp only [Finset.mem_range, Nat.lt_succ_iff]
    split_ifs with hk
    · rw [map_mul, map_pow, map_neg, map_one, ← mul_assoc, neg_one_sq', one_mul]
    · rw [map_zero, map_zero]
  · simp [cst_zero]
  · simp [cst_zero]
  · intro i _ _
    have h0 : πT (dI τT w2 w f i) = 0 := by
      apply hπ
      rintro y ⟨⟨χ, -, Fs, hlim, -⟩, -⟩
      exact dI_eq_zero_of_limOf L τ τT hτ w2 w f hoff hov hIn χ y Fs hlim i
    rw [dI, map_sub, sub_eq_zero] at h0
    exact h0.trans (ArtinGaloisProofs.F8R_T.map_aeval_int πT _ _)

end PowT
end ArtinGaloisProofs.DescentMinimalPrime
