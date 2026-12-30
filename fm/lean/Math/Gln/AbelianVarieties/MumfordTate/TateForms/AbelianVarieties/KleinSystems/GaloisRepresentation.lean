import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.SmallAlgebraicIntegers.FiniteFamilies

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {n g : ℕ} {K : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] {X : GalRep K n}
  {Rel : (ℂ ≃+* ℂ) → ℕ → Matrix (Fin n) (Fin n) ℤ → Prop}

def movesTorsionValuesAs (Θ : Klein K n g ι Rel) (γ : ℂ ≃ₐ[K] ℂ) (N : ℕ) (U : Matrix (Fin n) (Fin n) ℤ) :
    Prop :=
  ∀ m, ∃ c : ℂ, ∀ i, γ (Θ.θ i (Θ.P *ᵥ rq N m)) = c * Θ.θ i (Θ.P *ᵥ rq N (U *ᵥ m))

lemma algEquiv_fixes_base_field (γ : ℂ ≃ₐ[K] ℂ) : ∀ z ∈ K, γ.toRingEquiv z = z := by
  intro z hz
  have h := γ.commutes (⟨z, hz⟩ : K)
  exact h

lemma rationalVector_eq_ofReal_div (N : ℕ) (m : Fin n → ℤ) : rq N m = rc (fun a => (m a : ℝ) / N) := by
  ext a
  simp [rq, rc]

lemma expTwoPiI_one_div (N : ℕ) : ee (1 / N) = exp (2 * Real.pi * I / N) := by
  rw [ee]
  congr 1
  push_cast
  ring

lemma isPrimitiveRoot_exp_one_div_level {N : ℕ} (hN : N ≠ 0) : IsPrimitiveRoot (ee (1 / N)) N := by
  rw [expTwoPiI_one_div]
  exact Complex.isPrimitiveRoot_exp N hN

lemma two_pi_I_mul_bilinearForm_rationalVector (E : Matrix (Fin n) (Fin n) ℤ) (N : ℕ) (m m' : Fin n → ℤ) :
    2 * Real.pi * I * IntMatrixBilinearForm E (rq N m) (zc m')
      = ((m ⬝ᵥ (E *ᵥ m') : ℤ) : ℂ) * (2 * Real.pi * I / N) := by
  simp only [IntMatrixBilinearForm, rq, zc, dotProduct, mulVec]
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma exists_galois_matrix_weil_pairing₂ (Θ : Klein K n g ι Rel) (γ : ℂ ≃ₐ[K] ℂ) {N : ℕ} (hN : N ≠ 0) :
    ∃ U, movesTorsionValuesAs Θ γ N U ∧ ∀ m m', γ (exp (2 * Real.pi * I * IntMatrixBilinearForm Θ.E (rq N m) (zc m')))
      = exp (2 * Real.pi * I * IntMatrixBilinearForm Θ.E (rq N (U *ᵥ m)) (zc (U *ᵥ m'))) := by
  obtain ⟨U, -, h1, h2⟩ := Θ.law γ.toRingEquiv (algEquiv_fixes_base_field γ) N hN
  refine ⟨U, fun m => ?_, fun m m' => h2 m m'⟩
  have ha : γ (exp (-(1 / 2) * ((Θ.η *ᵥ rq N m) ⬝ᵥ (Θ.P *ᵥ rq N m)))) ≠ 0 :=
    (map_ne_zero γ).mpr (exp_ne_zero _)
  refine ⟨(γ (exp (-(1 / 2) * ((Θ.η *ᵥ rq N m) ⬝ᵥ (Θ.P *ᵥ rq N m)))))⁻¹ *
      exp (-(1 / 2) * ((Θ.η *ᵥ rq N (U *ᵥ m)) ⬝ᵥ (Θ.P *ᵥ rq N (U *ᵥ m)))), fun i => ?_⟩
  have h := h1 m i
  rw [map_mul] at h
  change γ _ * γ _ = _ at h
  rw [mul_assoc, ← h, inv_mul_cancel_left₀ ha]

lemma movesTorsionValuesAs_unique_mod (Θ : Klein K n g ι Rel) (γ : ℂ ≃ₐ[K] ℂ) {N : ℕ} (hN : N ≠ 0)
    {U V : Matrix (Fin n) (Fin n) ℤ} (hU : movesTorsionValuesAs Θ γ N U) (hV : movesTorsionValuesAs Θ γ N V) :
    U.map (Int.cast : ℤ → ZMod N) = V.map (Int.cast : ℤ → ZMod N) := by
  ext a j
  obtain ⟨c, hc⟩ := hU (Pi.single j 1)
  obtain ⟨d, hd⟩ := hV (Pi.single j 1)
  obtain ⟨i, hi⟩ := Θ.nz (Θ.P *ᵥ rq N (Pi.single j 1))
  have hγ : γ (Θ.θ i (Θ.P *ᵥ rq N (Pi.single j 1))) ≠ 0 := (map_ne_zero γ).mpr hi
  have hc0 : c ≠ 0 := by
    intro h0
    apply hγ
    rw [hc i, h0, zero_mul]
  have key : ∀ k, Θ.θ k (Θ.P *ᵥ rq N (U *ᵥ Pi.single j 1))
      = (c⁻¹ * d) * Θ.θ k (Θ.P *ᵥ rq N (V *ᵥ Pi.single j 1)) := by
    intro k
    rw [mul_assoc, ← hd k, hc k, inv_mul_cancel_left₀ hc0]
  rw [rationalVector_eq_ofReal_div, rationalVector_eq_ofReal_div] at key
  obtain ⟨z, hz⟩ := Θ.inj _ _ _ key a
  have hUa : (U *ᵥ Pi.single j 1) a = U a j := by simp [Matrix.mulVec_single_one]
  have hVa : (V *ᵥ Pi.single j 1) a = V a j := by simp [Matrix.mulVec_single_one]
  simp only [hUa, hVa] at hz
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [div_sub_div_same, div_eq_iff hN'] at hz
  have hz' : V a j - U a j = (N : ℤ) * (-z) := by
    have : ((V a j - U a j : ℤ) : ℝ) = (((N : ℤ) * (-z) : ℤ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast this
  simp only [Matrix.map_apply]
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr ⟨-z, hz'⟩

noncomputable def galoisMatrixAtLevel (Θ : Klein K n g ι Rel) (N : ℕ) (γ : ℂ ≃ₐ[K] ℂ) :
    Matrix (Fin n) (Fin n) (ZMod N) :=
  if h : N = 0 then 1 else (Classical.choose (exists_galois_matrix_weil_pairing₂ Θ γ h)).map (Int.cast : ℤ → ZMod N)

lemma galoisMatrixAtLevel_eq_map (Θ : Klein K n g ι Rel) {N : ℕ} (hN : N ≠ 0) (γ : ℂ ≃ₐ[K] ℂ)
    {U : Matrix (Fin n) (Fin n) ℤ} (hU : movesTorsionValuesAs Θ γ N U) :
    galoisMatrixAtLevel Θ N γ = U.map (Int.cast : ℤ → ZMod N) := by
  rw [galoisMatrixAtLevel, dif_neg hN]
  exact movesTorsionValuesAs_unique_mod Θ γ hN (Classical.choose_spec (exists_galois_matrix_weil_pairing₂ Θ γ hN)).1 hU

lemma movesTorsionValuesAs_one (Θ : Klein K n g ι Rel) (N : ℕ) : movesTorsionValuesAs Θ 1 N 1 :=
  fun m => ⟨1, fun i => by simp⟩

lemma movesTorsionValuesAs_mul {Θ : Klein K n g ι Rel} {γ δ : ℂ ≃ₐ[K] ℂ} {N : ℕ}
    {U V : Matrix (Fin n) (Fin n) ℤ} (hU : movesTorsionValuesAs Θ γ N U) (hV : movesTorsionValuesAs Θ δ N V) :
    movesTorsionValuesAs Θ (γ * δ) N (U * V) := by
  intro m
  obtain ⟨c, hc⟩ := hV m
  obtain ⟨d, hd⟩ := hU (V *ᵥ m)
  refine ⟨γ c * d, fun i => ?_⟩
  rw [AlgEquiv.mul_apply, hc i, map_mul, hd i, ← Matrix.mulVec_mulVec, mul_assoc]

lemma rationalVector_div_smul_of_dvd {M N : ℕ} (h : M ∣ N) (hN : N ≠ 0) (m : Fin n → ℤ) :
    rq N (((N / M : ℕ) : ℤ) • m) = rq M m := by
  obtain ⟨k, rfl⟩ := h
  have hM : M ≠ 0 := by
    rintro rfl
    simp at hN
  have hk : k ≠ 0 := by
    rintro rfl
    simp at hN
  rw [Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hM)]
  ext a
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  simp only [rq, Pi.smul_apply, smul_eq_mul]
  push_cast
  field_simp

lemma movesTorsionValuesAs_of_dvd {Θ : Klein K n g ι Rel} {γ : ℂ ≃ₐ[K] ℂ} {M N : ℕ} (h : M ∣ N) (hN : N ≠ 0)
    {U : Matrix (Fin n) (Fin n) ℤ} (hU : movesTorsionValuesAs Θ γ N U) : movesTorsionValuesAs Θ γ M U := by
  intro m
  obtain ⟨c, hc⟩ := hU (((N / M : ℕ) : ℤ) • m)
  refine ⟨c, fun i => ?_⟩
  have h' := hc i
  rwa [Matrix.mulVec_smul, rationalVector_div_smul_of_dvd h hN, rationalVector_div_smul_of_dvd h hN] at h'

lemma matrix_map_intCast_zmod_mul {N : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) :
    (A * B).map (Int.cast : ℤ → ZMod N) = A.map Int.cast * B.map Int.cast :=
  Matrix.map_mul (f := Int.castRingHom (ZMod N))

noncomputable def galoisMatrixHomAtLevel (Θ : Klein K n g ι Rel) (N : ℕ) :
    (ℂ ≃ₐ[K] ℂ) →* Matrix (Fin n) (Fin n) (ZMod N) where
  toFun := galoisMatrixAtLevel Θ N
  map_one' := by
    by_cases hN : N = 0
    · subst hN
      simp [galoisMatrixAtLevel]
    · rw [galoisMatrixAtLevel_eq_map Θ hN 1 (movesTorsionValuesAs_one Θ N)]
      exact Matrix.map_one _ Int.cast_zero Int.cast_one
  map_mul' γ δ := by
    by_cases hN : N = 0
    · subst hN
      simp [galoisMatrixAtLevel]
    · have hU := (Classical.choose_spec (exists_galois_matrix_weil_pairing₂ Θ γ hN)).1
      have hV := (Classical.choose_spec (exists_galois_matrix_weil_pairing₂ Θ δ hN)).1
      rw [galoisMatrixAtLevel_eq_map Θ hN _ (movesTorsionValuesAs_mul hU hV), galoisMatrixAtLevel_eq_map Θ hN _ hU, galoisMatrixAtLevel_eq_map Θ hN _ hV]
      exact matrix_map_intCast_zmod_mul _ _

noncomputable def cyclotomicCharacterAtLevel (N : ℕ) : (ℂ ≃ₐ[K] ℂ) →* ZMod N :=
  if h : N = 0 then 1 else
    haveI : NeZero N := ⟨h⟩
    (Units.coeHom (ZMod N)).comp ((isPrimitiveRoot_exp_one_div_level h).autToPow K)

lemma cyclotomicCharacterAtLevel_spec {N : ℕ} (hN : N ≠ 0) (γ : ℂ ≃ₐ[K] ℂ) :
    γ (ee (1 / N)) = ee (1 / N) ^ (cyclotomicCharacterAtLevel (K := K) N γ).val := by
  haveI : NeZero N := ⟨hN⟩
  rw [cyclotomicCharacterAtLevel, dif_neg hN]
  simp only [MonoidHom.coe_comp, Function.comp_apply, Units.coeHom_apply]
  rw [IsPrimitiveRoot.autToPow_spec]

lemma isUnit_cyclotomicCharacterAtLevel {N : ℕ} (hN : N ≠ 0) (γ : ℂ ≃ₐ[K] ℂ) : IsUnit (cyclotomicCharacterAtLevel (K := K) N γ) := by
  haveI : NeZero N := ⟨hN⟩
  rw [cyclotomicCharacterAtLevel, dif_neg hN]
  simp only [MonoidHom.coe_comp, Function.comp_apply, Units.coeHom_apply]
  exact Units.isUnit _

lemma similitude_transpose_of_inverse_form {R : Type} [CommRing R] {U E F : Matrix (Fin n) (Fin n) R} {c : R}
    (hc : IsUnit c) (hEF : E * F = 1) (hFE : F * E = 1) (h : Uᵀ * E * U = c • E) :
    U * F * Uᵀ = c • F := by
  obtain ⟨u, rfl⟩ := hc
  have h0 : F * Uᵀ * E * U = (u : R) • 1 := by
    rw [Matrix.mul_assoc (F * Uᵀ), Matrix.mul_assoc F, ← Matrix.mul_assoc Uᵀ, h,
      Matrix.mul_smul, hFE]
  have h1 : ((↑u⁻¹ : R) • (F * Uᵀ * E)) * U = 1 := by
    rw [Matrix.smul_mul, h0, smul_smul, Units.inv_mul, one_smul]
  have h2 : U * ((↑u⁻¹ : R) • (F * Uᵀ * E)) = 1 := mul_eq_one_comm.mp h1
  calc U * F * Uᵀ = (U * (F * Uᵀ * E)) * F := by
        simp only [Matrix.mul_assoc, hEF, Matrix.mul_one]
    _ = (u : R) • ((U * ((↑u⁻¹ : R) • (F * Uᵀ * E))) * F) := by
        rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Units.mul_inv, one_smul]
    _ = (u : R) • F := by rw [h2, Matrix.one_mul]

lemma galoisMatrixAtLevel_cyclotomic_similitude (Θ : Klein K n g ι Rel) {N : ℕ} (hN : N ≠ 0) (γ : ℂ ≃ₐ[K] ℂ) :
    (galoisMatrixAtLevel Θ N γ)ᵀ * Θ.E.map (Int.cast : ℤ → ZMod N) * galoisMatrixAtLevel Θ N γ
      = cyclotomicCharacterAtLevel N γ • Θ.E.map (Int.cast : ℤ → ZMod N) := by
  haveI : NeZero N := ⟨hN⟩
  obtain ⟨hU, hpair⟩ := Classical.choose_spec (exists_galois_matrix_weil_pairing₂ Θ γ hN)
  set U := Classical.choose (exists_galois_matrix_weil_pairing₂ Θ γ hN)
  rw [galoisMatrixAtLevel_eq_map Θ hN γ hU]
  have hζ := isPrimitiveRoot_exp_one_div_level hN
  have hζ0 : ee (1 / N) ≠ 0 := hζ.ne_zero hN
  have hmap : (U.map (Int.cast : ℤ → ZMod N))ᵀ * Θ.E.map Int.cast * U.map Int.cast
      = (Uᵀ * Θ.E * U).map Int.cast := by
    rw [matrix_map_intCast_zmod_mul, matrix_map_intCast_zmod_mul, Matrix.transpose_map]
  rw [hmap]
  ext i j
  have ha : (Pi.single i 1 : Fin n → ℤ) ⬝ᵥ (Θ.E *ᵥ Pi.single j 1) = Θ.E i j := by
    simp [Matrix.mulVec_single_one]
  have hb : (U *ᵥ Pi.single i 1) ⬝ᵥ (Θ.E *ᵥ (U *ᵥ Pi.single j 1)) = (Uᵀ * Θ.E * U) i j := by
    rw [Matrix.mulVec_mulVec, ← Matrix.vecMul_transpose U, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
    simp [Matrix.mulVec_single_one]
  have h := hpair (Pi.single i 1) (Pi.single j 1)
  rw [two_pi_I_mul_bilinearForm_rationalVector, two_pi_I_mul_bilinearForm_rationalVector, ha, hb, Complex.exp_int_mul, Complex.exp_int_mul, ← expTwoPiI_one_div,
    map_zpow₀, cyclotomicCharacterAtLevel_spec hN, ← zpow_natCast, ← _root_.zpow_mul] at h
  have h' : ee (1 / N) ^ (((cyclotomicCharacterAtLevel (K := K) N γ).val : ℤ) * Θ.E i j - (Uᵀ * Θ.E * U) i j) = 1 := by
    rw [zpow_sub₀ hζ0, h, div_self (zpow_ne_zero _ hζ0)]
  have hd := (hζ.zpow_eq_one_iff_dvd _).mp h'
  have hmod := (ZMod.intCast_eq_intCast_iff_dvd_sub ((Uᵀ * Θ.E * U) i j)
    (((cyclotomicCharacterAtLevel (K := K) N γ).val : ℤ) * Θ.E i j) N).mpr hd
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hmod]
  push_cast
  rw [ZMod.natCast_zmod_val]

theorem Klein.exists_rep (Θ : Klein K n g ι Rel) (hn : n ≠ 0) : ∃ X : GalRep K n,
    (∀ N : ℕ, N ≠ 0 → ∀ γ, X.r N γ = 1 → X.χ N γ = 1) ∧
    ∀ (γ : ℂ ≃ₐ[K] ℂ) (N : ℕ), N ≠ 0 → ∀ U : Matrix (Fin n) (Fin n) ℤ,
      (∀ m, ∃ c : ℂ, ∀ i, γ (Θ.θ i (Θ.P *ᵥ rq N m)) = c * Θ.θ i (Θ.P *ᵥ rq N (U *ᵥ m))) →
        U.map (Int.cast : ℤ → ZMod N) = X.r N γ := by
  obtain ⟨F, hEF, hFE⟩ : ∃ F : Matrix (Fin n) (Fin n) ℤ, Θ.E * F = 1 ∧ F * Θ.E = 1 :=
    ⟨_, Θ.unit.mul_val_inv, Θ.unit.val_inv_mul⟩
  have i0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  have hmap1 : ∀ {N : ℕ} {A B : Matrix (Fin n) (Fin n) ℤ}, A * B = 1 →
      A.map (Int.cast : ℤ → ZMod N) * B.map Int.cast = 1 := by
    intro N A B hAB
    rw [← matrix_map_intCast_zmod_mul, hAB]
    exact Matrix.map_one _ Int.cast_zero Int.cast_one
  refine ⟨{ r := galoisMatrixHomAtLevel Θ
            rep_castHom_compatible := ?_
            χ := cyclotomicCharacterAtLevel
            χ_spec := fun N hN γ => cyclotomicCharacterAtLevel_spec hN γ
            ψ := F
            ψ_ne := ?_
            ψ_eq := ?_ }, ?_, ?_⟩
  · intro M N h hN γ
    have hM : M ≠ 0 := by
      rintro rfl
      exact hN (Nat.eq_zero_of_zero_dvd h)
    have hU := (Classical.choose_spec (exists_galois_matrix_weil_pairing₂ Θ γ hN)).1
    change (galoisMatrixAtLevel Θ N γ).map _ = galoisMatrixAtLevel Θ M γ
    rw [galoisMatrixAtLevel_eq_map Θ hN γ hU, galoisMatrixAtLevel_eq_map Θ hM γ (movesTorsionValuesAs_of_dvd h hN hU)]
    ext a b
    simp only [Matrix.map_apply, ZMod.castHom_apply]
    exact ZMod.cast_intCast h _
  · intro hF
    rw [hF, Matrix.zero_mul] at hFE
    have h := congrFun (congrFun hFE i0) i0
    simp at h
  · intro N hN γ
    exact similitude_transpose_of_inverse_form (isUnit_cyclotomicCharacterAtLevel hN γ) (hmap1 hEF) (hmap1 hFE) (galoisMatrixAtLevel_cyclotomic_similitude Θ hN γ)
  · intro N hN γ h1
    change galoisMatrixAtLevel Θ N γ = 1 at h1
    change cyclotomicCharacterAtLevel N γ = 1
    have hr := galoisMatrixAtLevel_cyclotomic_similitude Θ hN γ
    rw [h1, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] at hr
    have h2 := congrArg (· * F.map (Int.cast : ℤ → ZMod N)) hr
    rw [Matrix.smul_mul, hmap1 hEF] at h2
    have h3 := congrFun (congrFun h2 i0) i0
    simp at h3
    exact h3.symm
  · intro γ N hN U hU
    exact (galoisMatrixAtLevel_eq_map Θ hN γ hU).symm

end MumfordTateTateForms
