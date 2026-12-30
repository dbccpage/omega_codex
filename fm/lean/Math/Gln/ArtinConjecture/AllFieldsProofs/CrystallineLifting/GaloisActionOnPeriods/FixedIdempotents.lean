import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.GaloisActionOnPeriods.Defs
set_option autoImplicit false
open scoped Matrix Polynomial
noncomputable section
namespace ArtinAllFieldsProofs.PeriodGaloisAction
open ArtinSoluble.L Polynomial
variable {p : ℕ} [Fact p.Prime]

theorem e0_fix {E : PField p} (hE : IsTotallyRamifiedCoefficientField E) {e₀ e₁ : PadicHodge.AinfWithCoefficients p (PadicHodge.OE E)} (he : AreEmbeddingIdempotents E e₀ e₁)
    (g : PadicHodge.Γ p) (hg : ∀ x ∈ K0 p, g x = x) : (PadicHodge.mσ (PadicHodge.OE E) g).R e₀ = e₀ := by
  classical
  obtain ⟨e00, es, eφ, s0⟩ := he
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hpp : p < p ^ 2 := by nlinarith
  have h1p : 1 ≤ p ^ 2 := by nlinarith
  have hMpos : 0 < p ^ 2 - 1 := by omega
  have hMp : p ^ 2 - 1 + 1 = p ^ 2 := Nat.sub_add_cancel h1p
  have hNZ : NeZero ((p ^ 2 - 1 : ℕ) : PadicHodge.Fl p) := ⟨by
    intro h0
    have h1 : ((p ^ 2 - 1 + 1 : ℕ) : PadicHodge.Fl p) = 1 := by rw [Nat.cast_add, h0, zero_add, Nat.cast_one]
    rw [hMp, Nat.cast_pow, CharP.cast_eq_zero, zero_pow two_ne_zero] at h1
    exact zero_ne_one h1⟩
  obtain ⟨ζ, hζroot⟩ := PadicHodge.fl1.root (Polynomial.cyclotomic (p ^ 2 - 1) (PadicHodge.Fl p)) (Polynomial.cyclotomic.monic _ _)
    (by rw [Polynomial.natDegree_cyclotomic]; exact Nat.totient_pos.2 hMpos)
  have hζ : IsPrimitiveRoot ζ (p ^ 2 - 1) := Polynomial.isRoot_cyclotomic_iff.1 hζroot
  have hpow : ∀ a : PadicHodge.Fl p, a ^ (p ^ 2 - 1) = 1 → a ^ p ^ 2 = a := fun a ha => by
    rw [← hMp, pow_succ, ha, one_mul]
  have hnp : ‖((p : PadicHodge.PadicComplexIntegers₃ p) : ℂ_[p])‖ < 1 := by
    have := PadicHodge.tiltNorm_pFlat_lt_one₂ (PadicHodge.fl1 (p := p))
    simpa [PadicHodge.nF, (PadicHodge.fl1 (p := p)).pb] using this
  have hinj : ∀ a b : PadicHodge.Fl p, a ^ (p ^ 2 - 1) = 1 → b ^ (p ^ 2 - 1) = 1 →
      PreTilt.untilt a = PreTilt.untilt b → a = b := by
    intro a b ha hb hab
    have hc : PreTilt.coeff 0 a = PreTilt.coeff 0 b := by
      rw [← PreTilt.mk_untilt_eq_coeff_zero, ← PreTilt.mk_untilt_eq_coeff_zero, hab]
    have hn : PadicHodge.nF (a - b) < 1 := lt_of_le_of_lt (((PadicHodge.fl1 (p := p)).coeff a b).1 hc) (by simpa using hnp)
    have hy : (a - b) ^ p ^ 2 = a - b := by rw [sub_pow_char_pow, hpow a ha, hpow b hb]
    exact sub_eq_zero.1 (PadicHodge.eq_zero_of_pow_eq_self_of_tiltNorm_lt_one PadicHodge.fl1 two_pos hy hn)
  set w : ℂ_[p] := ((PreTilt.untilt ζ : PadicHodge.PadicComplexIntegers₃ p) : ℂ_[p]) with hw
  have hwM : w ^ (p ^ 2 - 1) = 1 := by
    have : (PreTilt.untilt ζ) ^ (p ^ 2 - 1) = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
    rw [hw, ← SubmonoidClass.coe_pow, this]; rfl
  have hNZ' : NeZero ((p ^ 2 - 1 : ℕ) : PadicAlgCl p) := ⟨by exact_mod_cast hMpos.ne'⟩
  obtain ⟨r₀, hr₀⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic (p ^ 2 - 1) (PadicAlgCl p))
    (by rw [Polynomial.degree_cyclotomic]; exact_mod_cast (Nat.totient_pos.2 hMpos).ne')
  have hr : IsPrimitiveRoot r₀ (p ^ 2 - 1) := Polynomial.isRoot_cyclotomic_iff.1 hr₀
  have hr' : IsPrimitiveRoot (algebraMap (PadicAlgCl p) ℂ_[p] r₀) (p ^ 2 - 1) :=
    hr.map_of_injective (algebraMap (PadicAlgCl p) ℂ_[p]).injective
  have : NeZero (p ^ 2 - 1) := ⟨hMpos.ne'⟩
  obtain ⟨i, _, hi⟩ := hr'.eq_pow_of_pow_eq_one hwM
  set z := r₀ ^ i with hz
  have hzM : z ^ (p ^ 2 - 1) = 1 := by rw [hz, ← pow_mul, mul_comm, pow_mul, hr.pow_eq_one, one_pow]
  have hzw : (z : ℂ_[p]) = w := by rw [PadicComplex.coe_eq, hz, map_pow, hi]
  have hzK : z ∈ K0 p := IntermediateField.subset_adjoin _ _ hzM
  have hz1 : ‖z‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) hMpos.ne').1 (by rw [← norm_pow, hzM, norm_one])
  let zO : PadicHodge.OE E := ⟨z, hE.2.1 hzK, le_of_eq hz1⟩
  have E0 : PadicHodge.aR p (PadicHodge.OE E) zO * e₀ = PadicHodge.iR p (PadicHodge.OE E) (PadicHodge.tm ζ) * e₀ := s0 zO ζ hzM hζ.pow_eq_one hzw.symm
  have hgζ : PadicHodge.σF g ζ = ζ := by
    apply hinj _ _ (by rw [← map_pow, hζ.pow_eq_one, map_one]) hζ.pow_eq_one
    apply Subtype.ext
    rw [PadicHodge.untilt_σF]
    change PadicHodge.σC g w = w
    rw [← hzw, PadicComplex.coe_eq, ← PadicComplex.coe_eq, PadicHodge.σC_coe, hg z hzK]
  have hσtm : (PadicHodge.σA g) (PadicHodge.tm ζ) = PadicHodge.tm ζ := by
    change WittVector.map (PadicHodge.σF g) (WittVector.teichmuller p ζ) = _
    rw [WittVector.map_teichmuller, hgζ]
  have hσa : (PadicHodge.mσ (PadicHodge.OE E) g).R (PadicHodge.aR p (PadicHodge.OE E) zO) = PadicHodge.aR p (PadicHodge.OE E) zO := by rw [PadicHodge.Mor.morphism_map_coeff]; rfl
  have hφa : (PadicHodge.mφ p (PadicHodge.OE E)).R (PadicHodge.aR p (PadicHodge.OE E) zO) = PadicHodge.aR p (PadicHodge.OE E) zO := by rw [PadicHodge.Mor.morphism_map_coeff]; rfl
  set e₀' := (PadicHodge.mσ (PadicHodge.OE E) g).R e₀ with he₀'
  set e₁' := (PadicHodge.mσ (PadicHodge.OE E) g).R e₁ with he₁'
  have E1 : PadicHodge.aR p (PadicHodge.OE E) zO * e₀' = PadicHodge.iR p (PadicHodge.OE E) (PadicHodge.tm ζ) * e₀' := by
    have := congrArg (PadicHodge.mσ (PadicHodge.OE E) g).R E0
    rw [map_mul, map_mul, hσa, PadicHodge.Mor.morphism_map_ainf] at this
    rw [this]; congr 2
  have hφi : (PadicHodge.mφ p (PadicHodge.OE E)).R (PadicHodge.iR p (PadicHodge.OE E) (PadicHodge.tm ζ)) = PadicHodge.iR p (PadicHodge.OE E) (PadicHodge.tm (ζ ^ p)) := by
    rw [PadicHodge.Mor.morphism_map_ainf]; congr 1; exact PadicHodge.frobenius_teichmuller_ainf ζ
  have F0 : PadicHodge.aR p (PadicHodge.OE E) zO * e₁ = PadicHodge.iR p (PadicHodge.OE E) (PadicHodge.tm (ζ ^ p)) * e₁ := by
    have := congrArg (PadicHodge.mφ p (PadicHodge.OE E)).R E0
    rwa [map_mul, map_mul, hφa, hφi, eφ] at this
  have he1' : e₁' = (PadicHodge.mφ p (PadicHodge.OE E)).R e₀' := by rw [he₁', he₀', ← eφ, PadicHodge.σR_φR]
  have F1 : PadicHodge.aR p (PadicHodge.OE E) zO * e₁' = PadicHodge.iR p (PadicHodge.OE E) (PadicHodge.tm (ζ ^ p)) * e₁' := by
    have := congrArg (PadicHodge.mφ p (PadicHodge.OE E)).R E1
    rwa [map_mul, map_mul, hφa, hφi, ← he1'] at this
  have hy : (ζ - ζ ^ p) ^ p ^ 2 = ζ - ζ ^ p := by
    rw [sub_pow_char_pow, hpow ζ hζ.pow_eq_one, ← pow_mul, mul_comm, pow_mul, hpow ζ hζ.pow_eq_one]
  have hy0 : ζ - ζ ^ p ≠ 0 := by
    intro h0
    have h1 : ζ ^ p = ζ := (sub_eq_zero.1 h0).symm
    have hζ0 : ζ ≠ 0 := hζ.ne_zero hMpos.ne'
    have h2 : ζ ^ (p - 1) = 1 := by
      apply mul_left_cancel₀ hζ0
      rw [← pow_succ', Nat.sub_add_cancel (by omega), h1, mul_one]
    have := Nat.le_of_dvd (by omega) (hζ.dvd_of_pow_eq_one _ h2)
    omega
  have hyu : IsUnit (ζ - ζ ^ p) := by
    have hn : ¬ PadicHodge.nF (ζ - ζ ^ p) < 1 := fun h' => hy0 (PadicHodge.eq_zero_of_pow_eq_self_of_tiltNorm_lt_one PadicHodge.fl1 two_pos hy h')
    have h1 : PadicHodge.nF (ζ - ζ ^ p) = 1 := le_antisymm (PadicHodge.tiltNorm_apply_le_one PadicHodge.fl1 _) (not_lt.1 hn)
    have hd : (ζ - ζ ^ p) ∣ 1 := ((PadicHodge.fl1 (p := p)).dvd _ _).2 (by rw [h1]; simp [PadicHodge.nF])
    exact isUnit_of_dvd_one hd
  have hdu : IsUnit (PadicHodge.iR p (PadicHodge.OE E) (PadicHodge.tm ζ) - PadicHodge.iR p (PadicHodge.OE E) (PadicHodge.tm (ζ ^ p))) := by
    rw [← map_sub]
    apply IsUnit.map
    rw [(PadicHodge.ai (p := p)).unit, ← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply,
      WittVector.constantCoeff_apply, PadicHodge.tm, PadicHodge.tm, WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero]
    exact hyu
  have Z0 : e₀ * e₁' = 0 := by
    apply hdu.mul_right_eq_zero.1
    linear_combination (-e₁') * E0 + e₀ * F1
  have Z1 : e₁ * e₀' = 0 := by
    apply hdu.mul_right_eq_zero.1
    linear_combination (-e₁) * E1 + e₀' * F0
  have es' : e₀' + e₁' = 1 := by rw [he₀', he₁', ← map_add, es, map_one]
  linear_combination (-e₀') * es + Z1 + e₀ * es' - Z0

section maps
variable {T T' : Type} [CommRing T] [CommRing T'] (f : T →+* T') {N : ℕ}

theorem Cm_map (a : Fin N → T) : (FirstRowCompanionMatrix a).map f = FirstRowCompanionMatrix (fun i => f (a i)) := by
  ext i j; simp only [FirstRowCompanionMatrix, Matrix.map_apply, Matrix.of_apply]; split_ifs <;> simp

theorem idempotentDiagonalPowerMatrix_map (x₀ x₁ y : T) (l₀ l₁ : Fin N → ℕ) :
    (IdempotentDiagonalPowerMatrix x₀ x₁ y l₀ l₁).map f = IdempotentDiagonalPowerMatrix (f x₀) (f x₁) (f y) l₀ l₁ := by
  ext i j; by_cases e : i = j <;> simp [IdempotentDiagonalPowerMatrix, Matrix.diagonal_apply, e]

theorem mixedCompanionMatrix_map (x₀ x₁ y : T) (a : Fin N → T) (l₀ l₁ : Fin N → ℕ) :
    (MixedCompanionMatrix x₀ x₁ y a l₀ l₁).map f = MixedCompanionMatrix (f x₀) (f x₁) (f y) (fun i => f (a i)) l₀ l₁ := by
  rw [MixedCompanionMatrix, MixedCompanionMatrix, Matrix.map_mul, idempotentDiagonalPowerMatrix_map, Matrix.map_add _ (map_add f), ← Cm_map]
  congr 2
  · ext i j; simp
  · ext i j; by_cases e : i = j <;> simp [Matrix.one_apply, e]
end maps

theorem AB_fix {n : ℕ} {E : PField p} {e₀ e₁ : PadicHodge.AinfWithCoefficients p (PadicHodge.OE E)} (h : Fin (n + 1) → ℤ) (w : ℕ)
    (a : Fin (n + 1) → PadicHodge.OE E) (g : PadicHodge.Γ p) (h0 : (PadicHodge.mσ (PadicHodge.OE E) g).R e₀ = e₀)
    (h1 : (PadicHodge.mσ (PadicHodge.OE E) g).R e₁ = e₁) :
    (CompanionDiagonalPeriodMatrix E e₀ e₁ h w a).map (PadicHodge.mσ (PadicHodge.OE E) g).B = CompanionDiagonalPeriodMatrix E e₀ e₁ h w a := by
  rw [CompanionDiagonalPeriodMatrix, mixedCompanionMatrix_map, PadicHodge.Mor.morphism_map_toBmax, PadicHodge.Mor.morphism_map_toBmax, h0, h1, map_natCast]
  congr 2; funext i
  rw [PadicHodge.Mor.morphism_map_toBmax, PadicHodge.Mor.morphism_map_coeff]; rfl

theorem ring_inverse_map {R : Type} [CommRing R] (f f' : R →+* R) (hf : ∀ y, f' (f y) = y) (d : R) :
    f (Ring.inverse d) = Ring.inverse (f d) := by
  by_cases hu : IsUnit d
  · have hfu : IsUnit (f d) := hu.map f
    have e1 : f (Ring.inverse d) * f d = 1 := by rw [← map_mul, Ring.inverse_mul_cancel d hu, map_one]
    calc f (Ring.inverse d) = f (Ring.inverse d) * (f d * Ring.inverse (f d)) := by
          rw [Ring.mul_inverse_cancel _ hfu, mul_one]
      _ = Ring.inverse (f d) := by rw [← mul_assoc, e1, one_mul]
  · have hfu : ¬ IsUnit (f d) := fun h' => hu (by simpa [hf] using h'.map f')
    rw [Ring.inverse_non_unit _ hu, Ring.inverse_non_unit _ hfu, map_zero]

theorem mat_inv_map {R : Type} [CommRing R] {N : ℕ} (f f' : R →+* R) (hf : ∀ y, f' (f y) = y)
    (M : Matrix (Fin N) (Fin N) R) : (M⁻¹).map f = (M.map f)⁻¹ := by
  rw [Matrix.inv_def, Matrix.inv_def]
  have hdet : (M.map f).det = f M.det := by rw [RingHom.map_det]; rfl
  have hadj : M.adjugate.map f = (M.map f).adjugate := RingHom.map_adjugate f M
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, hdet, ring_inverse_map f f' hf]
  rw [← hadj]; rfl

theorem phi_pow_comm {E : PField p} (g : PadicHodge.Γ p) (k : ℕ) (y : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) :
    (PadicHodge.mσ (PadicHodge.OE E) g).B (((PadicHodge.mφ p (PadicHodge.OE E)).B ^ k : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E) →+* PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) y) =
      ((PadicHodge.mφ p (PadicHodge.OE E)).B ^ k : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E) →+* PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) ((PadicHodge.mσ (PadicHodge.OE E) g).B y) := by
  induction k generalizing y with
  | zero => simp
  | succ k ih => rw [pow_succ, RingHom.mul_def, RingHom.comp_apply, RingHom.comp_apply, ih, PadicHodge.σB_φB]

theorem frobeniusIteratePolynomial_map_galois {E : PField p} (g : PadicHodge.Γ p) (k : ℕ) (q : (PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E))[X]) :
    (frobeniusIteratePolynomial E k q).map (PadicHodge.mσ (PadicHodge.OE E) g).B = frobeniusIteratePolynomial E k (q.map (PadicHodge.mσ (PadicHodge.OE E) g).B) := by
  simp only [frobeniusIteratePolynomial, Polynomial.map_expand, Polynomial.map_map]
  congr 2; ext y; exact phi_pow_comm g k y

theorem σB_inv {E : PField p} (g : PadicHodge.Γ p) (y : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) :
    (PadicHodge.mσ (PadicHodge.OE E) g⁻¹).B ((PadicHodge.mσ (PadicHodge.OE E) g).B y) = y := by
  rw [← PadicHodge.σB_mul, inv_mul_cancel, PadicHodge.σB_one]

theorem frobeniusProductMatrix_map_galois_eq {n : ℕ} {E : PField p} {e₀ e₁ : PadicHodge.AinfWithCoefficients p (PadicHodge.OE E)} (h : Fin (n + 1) → ℤ) (w : ℕ)
    (a : Fin (n + 1) → PadicHodge.OE E) (k : ℕ) (g : PadicHodge.Γ p) (h0 : (PadicHodge.mσ (PadicHodge.OE E) g).R e₀ = e₀)
    (h1 : (PadicHodge.mσ (PadicHodge.OE E) g).R e₁ = e₁) :
    (XnT E e₀ e₁ h w a k).map (Polynomial.map (PadicHodge.mσ (PadicHodge.OE E) g).B) = XnT E e₀ e₁ h w a k := by
  have hσr : ∀ r, (PadicHodge.mσ (PadicHodge.OE E) g).B (PadicHodge.rB p _ r) = PadicHodge.rB p _ ((PadicHodge.mσ (PadicHodge.OE E) g).R r) := fun r => PadicHodge.Mor.morphism_map_toBmax _ r
  have ha : ∀ x : PadicHodge.OE E, (PadicHodge.mσ (PadicHodge.OE E) g).B (PadicHodge.rB p _ (PadicHodge.aR p _ x)) = PadicHodge.rB p _ (PadicHodge.aR p _ x) := fun x => by
    rw [hσr, PadicHodge.Mor.morphism_map_coeff]; rfl
  have hRa : ∀ x : PadicHodge.OE E, (PadicHodge.mσ (PadicHodge.OE E) g).R (PadicHodge.aR p _ x) = PadicHodge.aR p _ x := fun x => by
    rw [PadicHodge.Mor.morphism_map_coeff]; rfl
  let Ψ := Polynomial.mapRingHom (PadicHodge.mσ (PadicHodge.OE E) g).B
  have hΨ : ∀ M : Matrix (Fin (n + 1)) (Fin (n + 1)) (PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E))[X],
      M.map (Polynomial.map (PadicHodge.mσ (PadicHodge.OE E) g).B) = Ψ.mapMatrix M := fun M => rfl
  have hA : (MixedCompanionMatrix (C (PadicHodge.rB p _ e₀)) (C (PadicHodge.rB p _ e₁)) (C (p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) - X)
      (fun i => C (PadicHodge.rB p _ (PadicHodge.aR p _ (a i)))) (shiftedWeightDifference h w) (shiftedWeightGap h w)).map Ψ =
      MixedCompanionMatrix (C (PadicHodge.rB p _ e₀)) (C (PadicHodge.rB p _ e₁)) (C (p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) - X)
        (fun i => C (PadicHodge.rB p _ (PadicHodge.aR p _ (a i)))) (shiftedWeightDifference h w) (shiftedWeightGap h w) := by
    rw [mixedCompanionMatrix_map]
    simp only [Ψ, Polynomial.coe_mapRingHom, Polynomial.map_C, Polynomial.map_sub, Polynomial.map_X, hσr, h0, h1,
      map_natCast, Polynomial.map_natCast, hRa]
  have hF : ∀ j, Ψ.mapMatrix ((MixedCompanionMatrix (C (PadicHodge.rB p _ e₀)) (C (PadicHodge.rB p _ e₁)) (C (p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) - X)
      (fun i => C (PadicHodge.rB p _ (PadicHodge.aR p _ (a i)))) (shiftedWeightDifference h w) (shiftedWeightGap h w)).map (frobeniusIteratePolynomial E (j + 1))) =
      (MixedCompanionMatrix (C (PadicHodge.rB p _ e₀)) (C (PadicHodge.rB p _ e₁)) (C (p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) - X)
      (fun i => C (PadicHodge.rB p _ (PadicHodge.aR p _ (a i)))) (shiftedWeightDifference h w) (shiftedWeightGap h w)).map (frobeniusIteratePolynomial E (j + 1)) := by
    intro j
    conv_rhs => rw [← hA]
    refine Matrix.ext fun i i' => ?_
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Ψ, Polynomial.coe_mapRingHom]
    exact frobeniusIteratePolynomial_map_galois g (j + 1) _
  have hG : ∀ j, (PadicHodge.mσ (PadicHodge.OE E) g).B.mapMatrix ((CompanionDiagonalPeriodMatrix E e₀ e₁ h w a).map
      (⇑(((PadicHodge.mφ p (PadicHodge.OE E)).B ^ j : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E) →+* PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E))))) =
      (CompanionDiagonalPeriodMatrix E e₀ e₁ h w a).map (⇑(((PadicHodge.mφ p (PadicHodge.OE E)).B ^ j : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E) →+* PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)))) := by
    intro j
    conv_rhs => rw [← AB_fix h w a g h0 h1]
    refine Matrix.ext fun i i' => ?_
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
    exact phi_pow_comm g j _
  rw [hΨ, XnT, map_mul, map_list_prod, List.map_map]
  congr 1
  · congr 1; apply List.map_congr_left; intro j _; exact hF j
  · have hinv : ((List.map (fun j => (CompanionDiagonalPeriodMatrix E e₀ e₁ h w a).map
          (⇑(((PadicHodge.mφ p (PadicHodge.OE E)).B ^ j : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E) →+* PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E))))) (List.range k)).prod⁻¹).map
          (PadicHodge.mσ (PadicHodge.OE E) g).B = (List.map (fun j => (CompanionDiagonalPeriodMatrix E e₀ e₁ h w a).map
          (⇑(((PadicHodge.mφ p (PadicHodge.OE E)).B ^ j : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E) →+* PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E))))) (List.range k)).prod⁻¹ := by
      rw [mat_inv_map _ (PadicHodge.mσ (PadicHodge.OE E) g⁻¹).B (σB_inv g), ← RingHom.mapMatrix_apply, map_list_prod, List.map_map]
      congr 2; exact List.map_congr_left (fun j _ => hG j)
    conv_rhs => rw [← hinv]
    refine Matrix.ext fun i i' => ?_
    simp [Ψ, Polynomial.map_C]

theorem eval_frobeniusProductMatrix_galois_fixed {n : ℕ} {E : PField p} (hE : IsTotallyRamifiedCoefficientField E) {e₀ e₁ : PadicHodge.AinfWithCoefficients p (PadicHodge.OE E)} (h : Fin (n + 1) → ℤ) (w : ℕ)
    (a : Fin (n + 1) → PadicHodge.OE E) (k : ℕ) (u' : PadicAlgCl p) (ι : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E) →+* PadicHodge.BdRPlusWithCoefficients p (PadicHodge.OE E))
    (hι : ⇑ι = PadicHodge.iota p _) (g : PadicHodge.Γ p) (h0 : (PadicHodge.mσ (PadicHodge.OE E) g).R e₀ = e₀)
    (h1 : (PadicHodge.mσ (PadicHodge.OE E) g).R e₁ = e₁) (hu : g u' = u') :
    ((XnT E e₀ e₁ h w a k).map (Polynomial.eval₂ ι (PadicHodge.jD p _ (PadicHodge.G.fD p u')))).map (PadicHodge.gD _ g) =
      (XnT E e₀ e₁ h w a k).map (Polynomial.eval₂ ι (PadicHodge.jD p _ (PadicHodge.G.fD p u'))) := by
  have := hE.1
  have hC := (PadicHodge.nat.fin E hE.1).1
  have hD := PadicHodge.drs (PadicHodge.OE E) hC
  have hx : PadicHodge.gD _ g (PadicHodge.jD p (PadicHodge.OE E) (PadicHodge.G.fD p u')) = PadicHodge.jD p (PadicHodge.OE E) (PadicHodge.G.fD p u') := by
    rw [PadicHodge.deRham_component_decomposition.jσ, PadicHodge.G.coe_algClosureToBdRPlus, (PadicHodge.bdRPlusProperties_of_max_deRham PadicHodge.max PadicHodge.drs).alg_σ, hu]
  have hισ : (PadicHodge.gD _ g).comp ι = ι.comp (PadicHodge.mσ (PadicHodge.OE E) g).B := by
    ext y; simp only [RingHom.comp_apply]; rw [hι, hD.iota_σ]
  conv_rhs => rw [← frobeniusProductMatrix_map_galois_eq h w a k g h0 h1]
  ext i j
  simp only [Matrix.map_apply]
  rw [Polynomial.hom_eval₂, hισ, hx, Polynomial.eval₂_map]

theorem Dl_eq_diagonal {T : Type} [CommRing T] {N : ℕ} (x₀ x₁ y : T) (l₀ l₁ : Fin N → ℕ) :
    IdempotentDiagonalPowerMatrix x₀ x₁ y l₀ l₁ = Matrix.diagonal (fun i => x₀ * y ^ l₀ i + x₁ * y ^ l₁ i) := by
  ext i j; by_cases e : i = j <;> simp [IdempotentDiagonalPowerMatrix, Matrix.diagonal_apply, e]

theorem Del_g {n : ℕ} {E : PField p} (hE : IsTotallyRamifiedCoefficientField E) {e₀ e₁ : PadicHodge.AinfWithCoefficients p (PadicHodge.OE E)} (he : AreEmbeddingIdempotents E e₀ e₁)
    (l₀ l₁ : Fin (n + 1) → ℕ) (g : PadicHodge.Γ p) (h0 : (PadicHodge.mσ (PadicHodge.OE E) g).R e₀ = e₀)
    (h1 : (PadicHodge.mσ (PadicHodge.OE E) g).R e₁ = e₁) :
    ∃ V : GL (Fin (n + 1)) (PadicHodge.BdRPlusWithCoefficients p (PadicHodge.OE E)),
      V.val * (IdempotentDiagonalPowerMatrix (PadicHodge.coeffAinfToBdRPlus p _ e₀) (PadicHodge.coeffAinfToBdRPlus p _ e₁) (PadicHodge.xiD p (PadicHodge.OE E)) l₀ l₁).map (PadicHodge.gD _ g) =
        IdempotentDiagonalPowerMatrix (PadicHodge.coeffAinfToBdRPlus p _ e₀) (PadicHodge.coeffAinfToBdRPlus p _ e₁) (PadicHodge.xiD p (PadicHodge.OE E)) l₀ l₁ := by
  have := hE.1
  have hC := (PadicHodge.nat.fin E hE.1).1
  obtain ⟨u, hu⟩ := PadicHodge.associated_gD_xiD (PadicHodge.coord (PadicHodge.OE E) hC) (PadicHodge.max (PadicHodge.OE E) hC) (PadicHodge.drs (PadicHodge.OE E) hC) g
  rw [idempotentDiagonalPowerMatrix_map, PadicHodge.gD_rD_eq_rD_galois, PadicHodge.gD_rD_eq_rD_galois, h0, h1, Dl_eq_diagonal, Dl_eq_diagonal]
  have e00 : PadicHodge.coeffAinfToBdRPlus p _ e₀ * PadicHodge.coeffAinfToBdRPlus p _ e₀ = PadicHodge.coeffAinfToBdRPlus p _ e₀ := by rw [← map_mul, he.1]
  have es : PadicHodge.coeffAinfToBdRPlus p _ e₀ + PadicHodge.coeffAinfToBdRPlus p _ e₁ = 1 := by rw [← map_add, he.2.1, map_one]
  have e01 : PadicHodge.coeffAinfToBdRPlus p _ e₀ * PadicHodge.coeffAinfToBdRPlus p _ e₁ = 0 := by
    have : PadicHodge.coeffAinfToBdRPlus p _ e₁ = 1 - PadicHodge.coeffAinfToBdRPlus p _ e₀ := by rw [← es]; ring
    rw [this]; linear_combination -e00
  have e11 : PadicHodge.coeffAinfToBdRPlus p _ e₁ * PadicHodge.coeffAinfToBdRPlus p _ e₁ = PadicHodge.coeffAinfToBdRPlus p _ e₁ := by
    have : PadicHodge.coeffAinfToBdRPlus p _ e₁ = 1 - PadicHodge.coeffAinfToBdRPlus p _ e₀ := by rw [← es]; ring
    rw [this]; linear_combination e00
  have key : ∀ (A B C D : PadicHodge.BdRPlusWithCoefficients p (PadicHodge.OE E)), (PadicHodge.coeffAinfToBdRPlus p _ e₀ * A + PadicHodge.coeffAinfToBdRPlus p _ e₁ * B) * (PadicHodge.coeffAinfToBdRPlus p _ e₀ * C + PadicHodge.coeffAinfToBdRPlus p _ e₁ * D) =
      PadicHodge.coeffAinfToBdRPlus p _ e₀ * (A * C) + PadicHodge.coeffAinfToBdRPlus p _ e₁ * (B * D) := fun A B C D => by
    linear_combination (A * C) * e00 + (A * D + B * C) * e01 + (B * D) * e11
  have hu1 : ∀ k : ℕ, (↑u : PadicHodge.BdRPlusWithCoefficients p (PadicHodge.OE E)) ^ k * (↑u⁻¹ : PadicHodge.BdRPlusWithCoefficients p (PadicHodge.OE E)) ^ k = 1 := fun k => by
    rw [← mul_pow, Units.mul_inv, one_pow]
  have hu2 : ∀ k : ℕ, (↑u⁻¹ : PadicHodge.BdRPlusWithCoefficients p (PadicHodge.OE E)) ^ k * (↑u : PadicHodge.BdRPlusWithCoefficients p (PadicHodge.OE E)) ^ k = 1 := fun k => by
    rw [← mul_pow, Units.inv_mul, one_pow]
  refine ⟨⟨Matrix.diagonal fun i => PadicHodge.coeffAinfToBdRPlus p _ e₀ * (↑u : PadicHodge.BdRPlusWithCoefficients p (PadicHodge.OE E)) ^ l₀ i + PadicHodge.coeffAinfToBdRPlus p _ e₁ * (↑u : PadicHodge.BdRPlusWithCoefficients p (PadicHodge.OE E)) ^ l₁ i,
      Matrix.diagonal fun i => PadicHodge.coeffAinfToBdRPlus p _ e₀ * (↑u⁻¹ : PadicHodge.BdRPlusWithCoefficients p (PadicHodge.OE E)) ^ l₀ i + PadicHodge.coeffAinfToBdRPlus p _ e₁ * (↑u⁻¹ : PadicHodge.BdRPlusWithCoefficients p (PadicHodge.OE E)) ^ l₁ i,
      ?_, ?_⟩, ?_⟩
  · rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i
    rw [key, hu1, hu1, mul_one, mul_one, es]
  · rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i
    rw [key, hu2, hu2, mul_one, mul_one, es]
  · show Matrix.diagonal _ * Matrix.diagonal _ = _
    rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i
    rw [key, ← mul_pow, ← mul_pow, mul_comm (↑u : PadicHodge.BdRPlusWithCoefficients p (PadicHodge.OE E)), hu]

end ArtinAllFieldsProofs.PeriodGaloisAction
