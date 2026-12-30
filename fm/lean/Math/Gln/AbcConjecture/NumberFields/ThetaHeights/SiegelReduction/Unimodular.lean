module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaForms.Defs
public import Gln.AbcConjecture.NumberFields.ThetaHeights.SiegelReduction.UnimodularSeries
public import Gln.AbcConjecture.NumberFields.ThetaHeights.SiegelReduction.UnimodularMap
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaSeries.Shift

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

private theorem map_intCast_mul_eq_one {R : Type*} [Ring R] {U V : Matrix (Fin g) (Fin g) ℤ} (h : U * V = 1) :
    U.map ((↑) : ℤ → R) * V.map ((↑) : ℤ → R) = 1 := by
  have := congrArg (Int.castRingHom R).mapMatrix h
  rwa [map_mul, map_one] at this

private theorem map_im_transpose_mul_mul (U : Matrix (Fin g) (Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)).map Complex.im =
      (U.map ((↑) : ℤ → ℝ))ᵀ * τ.map Complex.im * U.map ((↑) : ℤ → ℝ) := by
  ext i j
  simp [Matrix.mul_apply, Complex.im_sum, Finset.sum_mul]

private theorem siegel_unimodular {U V : Matrix (Fin g) (Fin g) ℤ} (hVU : V * U = 1)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) :
    Siegel ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)) := by
  refine ⟨?_, ?_⟩
  · have h := hτ.1
    unfold Matrix.IsSymm at h ⊢
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, h, Matrix.mul_assoc]
  · rw [map_im_transpose_mul_mul]
    have hinj : Function.Injective (U.map ((↑) : ℤ → ℝ)).mulVec := by
      intro x y hxy
      have h1 := congrArg (V.map ((↑) : ℤ → ℝ)).mulVec hxy
      simp only [Matrix.mulVec_mulVec, map_intCast_mul_eq_one hVU, Matrix.one_mulVec] at h1
      exact h1
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hτ.2.conjTranspose_mul_mul_same hinj

private def unimodularConeLinear (U : Matrix (Fin g) (Fin g) ℤ) :
    (BaseIndex g → ℂ) →ₗ[ℂ] BaseIndex g → ℂ where
  toFun := coneMap (fun τ => (U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)) fun _ => 1
  map_add' x y := by
    funext o
    cases o with
    | none => simp [coneMap]
    | some p =>
      simp only [coneMap, Option.elim_some, Pi.add_apply, baseMatrix, siegelMatrix, siegelCoords, add_smul,
        Finset.sum_add_distrib, Matrix.mul_add, Matrix.add_mul]
      split_ifs <;> simp [add_div]
  map_smul' c x := by
    funext o
    cases o with
    | none => simp [coneMap]
    | some p =>
      simp only [coneMap, Option.elim_some, Pi.smul_apply, baseMatrix, siegelMatrix, siegelCoords,
        RingHom.id_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.smul_apply]
      split_ifs <;> ring

private theorem fderiv_coneMap_unimodular (U : Matrix (Fin g) (Fin g) ℤ) (x : BaseIndex g → ℂ) :
    fderiv ℂ (coneMap (fun τ => (U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)) fun _ => 1) x =
      LinearMap.toContinuousLinearMap (unimodularConeLinear U) :=
  (LinearMap.toContinuousLinearMap (unimodularConeLinear U)).fderiv

private def modRes (M : ℕ) [NeZero M] (x : ℤ) : Fin M := ⟨(x : ZMod M).val, ZMod.val_lt _⟩

private theorem modRes_modEq (M : ℕ) [NeZero M] (x : ℤ) : ((modRes M x : ℕ) : ℤ) ≡ x [ZMOD M] := by
  rw [← ZMod.intCast_eq_intCast_iff]
  simp [modRes]

private theorem eq_modRes_of_modEq {M : ℕ} [NeZero M] {x : Fin M} {y : ℤ} (h : ((x : ℕ) : ℤ) ≡ y [ZMOD M]) :
    x = modRes M y := by
  rw [← ZMod.intCast_eq_intCast_iff] at h
  refine Fin.ext ?_
  simp only [modRes, ← h]
  simp [ZMod.val_natCast, Nat.mod_eq_of_lt x.2]

private def modMulVec (M : ℕ) [NeZero M] (A : Matrix (Fin g) (Fin g) ℤ) (a : Fin g → Fin M) : Fin g → Fin M :=
  fun i => modRes M ((A *ᵥ fun k => ((a k : ℕ) : ℤ)) i)

private theorem modMulVec_modEq (M : ℕ) [NeZero M] (A : Matrix (Fin g) (Fin g) ℤ) (a : Fin g → Fin M)
    (i : Fin g) : ((modMulVec M A a i : ℕ) : ℤ) ≡ (A *ᵥ fun k => ((a k : ℕ) : ℤ)) i [ZMOD M] :=
  modRes_modEq M _

private theorem modMulVec_modMulVec (M : ℕ) [NeZero M] {A B : Matrix (Fin g) (Fin g) ℤ} (h : A * B = 1)
    (a : Fin g → Fin M) : modMulVec M A (modMulVec M B a) = a := by
  funext i
  symm
  refine eq_modRes_of_modEq ?_
  have hs : (A *ᵥ fun k => ((modMulVec M B a k : ℕ) : ℤ)) i ≡ (A *ᵥ B *ᵥ fun k => ((a k : ℕ) : ℤ)) i [ZMOD M] :=
    Int.ModEq.sum (s := Finset.univ) (f := fun k => A i k * ((modMulVec M B a k : ℕ) : ℤ))
      (g := fun k => A i k * (B *ᵥ fun k => ((a k : ℕ) : ℤ)) k) fun k _ => (modMulVec_modEq M B a k).mul_left _
  rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec] at hs
  exact hs.symm

private def modMulVecEquiv (M : ℕ) [NeZero M] {A B : Matrix (Fin g) (Fin g) ℤ} (hAB : A * B = 1)
    (hBA : B * A = 1) : Equiv.Perm (Fin g → Fin M) where
  toFun := modMulVec M A
  invFun := modMulVec M B
  left_inv a := modMulVec_modMulVec M hBA a
  right_inv a := modMulVec_modMulVec M hAB a

private theorem modMulVec_quarter {M : ℕ} [NeZero M] (h4 : 4 ∣ M) (A : Matrix (Fin g) (Fin g) ℤ)
    (a : Fin g → Fin M) (s : Fin g → Fin 2) (h : ∀ k, (a k : ℕ) % (M / 2) = (s k : ℕ) * (M / 4)) (j : Fin g) :
    (modMulVec M A a j : ℕ) % (M / 2) = (modMulVec 2 A s j : ℕ) * (M / 4) := by
  obtain ⟨m, rfl⟩ := h4
  have hm : 0 < m := by
    have := NeZero.ne (4 * m)
    omega
  have e2 : 4 * m / 2 = 2 * m := by omega
  have e4 : 4 * m / 4 = m := by omega
  rw [e2, e4] at h ⊢
  have hsm : ∀ k, (s k : ℕ) * m < 2 * m := fun k => by
    have := (s k).2
    nlinarith
  have ha : ∀ k, ((a k : ℕ) : ℤ) ≡ (((s k : ℕ) * m : ℕ) : ℤ) [ZMOD ((2 * m : ℕ) : ℤ)] := fun k =>
    Int.natCast_modEq_iff.2 (by
      unfold Nat.ModEq
      rw [h k, Nat.mod_eq_of_lt (hsm k)])
  have hx : ((modMulVec (4 * m) A a j : ℕ) : ℤ) ≡ (A *ᵥ fun k => ((a k : ℕ) : ℤ)) j [ZMOD ((2 * m : ℕ) : ℤ)] :=
    (modMulVec_modEq (4 * m) A a j).of_dvd (Int.natCast_dvd_natCast.2 ⟨2, by ring⟩)
  have hsum : (A *ᵥ fun k => ((a k : ℕ) : ℤ)) j ≡ (m : ℤ) * (A *ᵥ fun k => ((s k : ℕ) : ℤ)) j
      [ZMOD ((2 * m : ℕ) : ℤ)] := by
    have h1 := Int.ModEq.sum (s := Finset.univ) (f := fun k => A j k * ((a k : ℕ) : ℤ))
      (g := fun k => A j k * (((s k : ℕ) * m : ℕ) : ℤ)) fun k _ => (ha k).mul_left _
    have h2 : ∑ k, A j k * (((s k : ℕ) * m : ℕ) : ℤ) = (m : ℤ) * (A *ᵥ fun k => ((s k : ℕ) : ℤ)) j := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast
      ring
    rw [← h2]
    exact h1
  have hy : (m : ℤ) * ((modMulVec 2 A s j : ℕ) : ℤ) ≡ (m : ℤ) * (A *ᵥ fun k => ((s k : ℕ) : ℤ)) j
      [ZMOD ((2 * m : ℕ) : ℤ)] := by
    have := (modMulVec_modEq 2 A s j).mul_left' (c := (m : ℤ))
    have e : ((2 * m : ℕ) : ℤ) = (m : ℤ) * ((2 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [e]
    exact this
  have hfin : ((modMulVec (4 * m) A a j : ℕ) : ℤ) ≡ (((modMulVec 2 A s j : ℕ) * m : ℕ) : ℤ)
      [ZMOD ((2 * m : ℕ) : ℤ)] := by
    have := (hx.trans hsum).trans hy.symm
    push_cast at this ⊢
    rw [mul_comm ((modMulVec 2 A s j : ℕ) : ℤ) (m : ℤ)]
    exact this
  have hlt : (modMulVec 2 A s j : ℕ) * m < 2 * m := by
    have := (modMulVec 2 A s j).2
    nlinarith
  have := Int.natCast_modEq_iff.1 hfin
  unfold Nat.ModEq at this
  rw [this, Nat.mod_eq_of_lt hlt]

private theorem modMulVec_parity {M : ℕ} [NeZero M] (h2 : 2 ∣ M) (A : Matrix (Fin g) (Fin g) ℤ)
    (a b : Fin g → Fin M) (h : ∀ k, (a k : ℕ) % 2 = (b k : ℕ) % 2) (j : Fin g) :
    (modMulVec M A a j : ℕ) % 2 = (modMulVec M A b j : ℕ) % 2 := by
  have key : ∀ c : Fin g → Fin M,
      ((modMulVec M A c j : ℕ) : ℤ) ≡ (A *ᵥ fun k => ((c k : ℕ) : ℤ)) j [ZMOD ((2 : ℕ) : ℤ)] := fun c =>
    (modMulVec_modEq M A c j).of_dvd (Int.natCast_dvd_natCast.2 h2)
  have hab : (A *ᵥ fun k => ((a k : ℕ) : ℤ)) j ≡ (A *ᵥ fun k => ((b k : ℕ) : ℤ)) j [ZMOD ((2 : ℕ) : ℤ)] :=
    Int.ModEq.sum (s := Finset.univ) (f := fun k => A j k * ((a k : ℕ) : ℤ))
      (g := fun k => A j k * ((b k : ℕ) : ℤ)) fun k _ => (Int.natCast_modEq_iff.2 (h k)).mul_left _
  exact Int.natCast_modEq_iff.1 (((key a).trans hab).trans (key b).symm)

private theorem levelRoot_pow_four_mul_sq {M : ℕ} (hM : 0 < M) : levelRoot M ^ (4 * M ^ 2) = -1 := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [levelRoot, ← Complex.exp_nat_mul]
  have e : ((4 * M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) = Real.pi * I := by
    push_cast
    field_simp
    ring
  rw [e, Complex.exp_pi_mul_I]

private theorem levelRoot_pow_eight_mul {M : ℕ} (hM : 0 < M) (k : ℕ) :
    levelRoot M ^ (8 * M * k) = exp (2 * Real.pi * I / M) ^ k := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [pow_mul, levelRoot, ← Complex.exp_nat_mul]
  congr 2
  push_cast
  field_simp

private theorem intMatrix_mulVec_natCast_div (A : Matrix (Fin g) (Fin g) ℤ) (M : ℕ) (a : Fin g → Fin M) :
    A.map ((↑) : ℤ → ℝ) *ᵥ (fun j => ((a j : ℕ) : ℝ) / M) =
      fun j => ((A *ᵥ fun k => ((a k : ℕ) : ℤ)) j : ℝ) / M := by
  funext i
  simp [Matrix.mulVec, dotProduct, Finset.sum_div, mul_div_assoc]

private theorem intMatrix_transpose_mulVec_natCast_div (U : Matrix (Fin g) (Fin g) ℤ) (M : ℕ)
    (b : Fin g → Fin M) :
    (U.map ((↑) : ℤ → ℂ))ᵀ *ᵥ (fun j => (0 : Fin g → ℂ) j + ((b j : ℕ) : ℂ) / M) =
      fun j => (0 : Fin g → ℂ) j + ((Uᵀ *ᵥ fun k => ((b k : ℕ) : ℤ)) j : ℂ) / M := by
  funext i
  simp [Matrix.mulVec, dotProduct, Finset.sum_div, mul_div_assoc]

theorem exists_thetaSymmetry_unimodular {M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) {U : Matrix (Fin g) (Fin g) ℤ}
    (hU : IsUnit U.det) : ∃ Γ : ThetaSymmetry g M, ∀ τ, Γ.act τ = (U.map ((↑) : ℤ → ℂ))ᵀ * τ * (U.map ((↑) : ℤ → ℂ)) := by
  classical
  have : NeZero M := ⟨hM.ne'⟩
  have hUV : U * U⁻¹ = 1 := Matrix.mul_nonsing_inv U hU
  have hVU : U⁻¹ * U = 1 := Matrix.nonsing_inv_mul U hU
  have hUVt : Uᵀ * (U⁻¹)ᵀ = 1 := by rw [← Matrix.transpose_mul, hVU, Matrix.transpose_one]
  have hVUt : (U⁻¹)ᵀ * Uᵀ = 1 := by rw [← Matrix.transpose_mul, hUV, Matrix.transpose_one]
  have hsym : ∀ τ : Matrix (Fin g) (Fin g) ℂ, τ.IsSymm →
      ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)).IsSymm := fun τ hτ => by
    unfold Matrix.IsSymm at hτ ⊢
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hτ, Matrix.mul_assoc]
  have hback : ∀ τ : Matrix (Fin g) (Fin g) ℂ,
      ((U⁻¹).map ((↑) : ℤ → ℂ))ᵀ * ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)) *
        (U⁻¹).map ((↑) : ℤ → ℂ) = τ := fun τ => by
    have h1 := map_intCast_mul_eq_one (R := ℂ) hUV
    simp only [← Matrix.mul_assoc]
    rw [← Matrix.transpose_mul, h1, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_assoc, h1,
      Matrix.mul_one]
  have hsymV : ∀ τ : Matrix (Fin g) (Fin g) ℂ, τ.IsSymm →
      (((U⁻¹).map ((↑) : ℤ → ℂ))ᵀ * τ * (U⁻¹).map ((↑) : ℤ → ℂ)).IsSymm := fun τ hτ => by
    unfold Matrix.IsSymm at hτ ⊢
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hτ, Matrix.mul_assoc]
  have hforth : ∀ τ : Matrix (Fin g) (Fin g) ℂ,
      (U.map ((↑) : ℤ → ℂ))ᵀ * (((U⁻¹).map ((↑) : ℤ → ℂ))ᵀ * τ * (U⁻¹).map ((↑) : ℤ → ℂ)) *
        U.map ((↑) : ℤ → ℂ) = τ := fun τ => by
    have h1 := map_intCast_mul_eq_one (R := ℂ) hVU
    simp only [← Matrix.mul_assoc]
    rw [← Matrix.transpose_mul, h1, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_assoc, h1,
      Matrix.mul_one]
  have hser : ∀ c : Characteristic g M, ∃ k : ℕ, ∀ (s : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ)
      (z : Fin g → ℂ),
      thetaMoment s τ (fun j => ((U⁻¹ *ᵥ fun k => ((c.1 k : ℕ) : ℤ)) j : ℝ) / M)
          (fun j => z j + ((Uᵀ *ᵥ fun k => ((c.2 k : ℕ) : ℤ)) j : ℂ) / M) =
        exp (2 * Real.pi * I / M) ^ k * levelMoment s M τ z (modMulVec M U⁻¹ c.1, modMulVec M Uᵀ c.2) := by
    intro c
    obtain ⟨d, k, hd, h⟩ := exists_thetaMoment_eq_levelMoment hM (U⁻¹ *ᵥ fun k => ((c.1 k : ℕ) : ℤ))
      (Uᵀ *ᵥ fun k => ((c.2 k : ℕ) : ℤ))
    have hdc : d = (modMulVec M U⁻¹ c.1, modMulVec M Uᵀ c.2) :=
      Prod.ext (funext fun j => eq_modRes_of_modEq (hd j).1) (funext fun j => eq_modRes_of_modEq (hd j).2)
    subst hdc
    exact ⟨k, h⟩
  choose kf hkf using hser
  have hdetU : (U.map ((↑) : ℤ → ℂ)).det = levelRoot M ^ (if U.det = 1 then 0 else 4 * M ^ 2) := by
    have e : (U.map ((↑) : ℤ → ℂ)).det = (U.det : ℂ) := (RingHom.map_det (Int.castRingHom ℂ) U).symm
    rw [e]
    rcases Int.isUnit_iff.1 hU with h | h
    · simp [h]
    · simp [h, levelRoot_pow_four_mul_sq hM]
  have hvol : ∀ d : ℂ, d = 1 ∨ d = -1 → d = levelRoot M ^ (if d = 1 then 0 else 4 * M ^ 2) := by
    intro d hd
    rcases hd with h | h
    · simp [h]
    · have hne : (-1 : ℂ) ≠ 1 := by norm_num
      simp [h, hne, levelRoot_pow_four_mul_sq hM]
  have hdet0 := det_fderiv_coneMap_unimodular hU 0
  rw [fderiv_coneMap_unimodular] at hdet0
  refine ⟨{
    map := coneMap (fun τ => (U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)) fun _ => 1
    contDiffOn := (contDiff_coneMap_unimodular U).contDiffOn
    mapsTo := fun x hx => by
      change Siegel (baseMatrix _)
      rw [baseMatrix_coneMap hsym]
      exact siegel_unimodular hVU hx
    surjOn := fun y hy => by
      change Siegel (baseMatrix y) at hy
      refine ⟨coneMap (fun τ => ((U⁻¹).map ((↑) : ℤ → ℂ))ᵀ * τ * (U⁻¹).map ((↑) : ℤ → ℂ)) (fun _ => 1) y, ?_, ?_⟩
      · change Siegel (baseMatrix _)
        rw [baseMatrix_coneMap hsymV]
        exact siegel_unimodular hUV hy
      · have hy' : siegelCoords (baseMatrix y) = fun p => y (some p) :=
          siegelMatrix_injective (siegelMatrix_siegelCoords (isSymm_siegelMatrix _))
        funext o
        cases o with
        | none => simp [coneMap]
        | some p =>
          change siegelCoords ((U.map ((↑) : ℤ → ℂ))ᵀ * baseMatrix (coneMap _ _ y) * U.map ((↑) : ℤ → ℂ)) p =
            y (some p)
          rw [baseMatrix_coneMap hsymV, hforth, hy']
    act := fun τ => (U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)
    factor := fun _ => 1
    baseMatrix_map := fun x => baseMatrix_coneMap hsym _ x.1
    map_none := fun x => coneMap_none _ _ x.1
    factor_ne_zero := fun _ _ => one_ne_zero
    perm := Equiv.prodCongr (modMulVecEquiv M hVU hUV) (modMulVecEquiv M hUVt hVUt)
    classPerm := Equiv.prodCongr (modMulVecEquiv 2 hVU hUV) (modMulVecEquiv 2 hUVt hVUt)
    exponent := fun c => 8 * M * kf c
    volumeExponent := if LinearMap.det ((LinearMap.toContinuousLinearMap (unimodularConeLinear U) :
        (BaseIndex g → ℂ) →L[ℂ] BaseIndex g → ℂ) : (BaseIndex g → ℂ) →ₗ[ℂ] BaseIndex g → ℂ) = 1 then 0
      else 4 * M ^ 2
    gradientExponent := if U.det = 1 then 0 else 4 * M ^ 2
    inQuarterClass := fun a s h j =>
      ⟨modMulVec_quarter h4 U⁻¹ a.1 s.1 (fun k => (h k).1) j, modMulVec_quarter h4 Uᵀ a.2 s.2 (fun k => (h k).2) j⟩
    sameParity := fun a b h j =>
      ⟨modMulVec_parity (dvd_trans ⟨2, rfl⟩ h4) U⁻¹ a.1 b.1 (fun k => (h k).1) j,
        modMulVec_parity (dvd_trans ⟨2, rfl⟩ h4) Uᵀ a.2 b.2 (fun k => (h k).2) j⟩
    thetaConstant_eq := fun τ hτ c => by
      have hτ' := siegel_unimodular hVU hτ
      have h0 := thetaMoment_zero_unimodular hVU hUV hτ' (fun j => ((c.1 j : ℕ) : ℝ) / M)
        (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)
      rw [hback] at h0
      rw [thetaConstant, thetaConstant, thetaFunction_eq_levelMoment, thetaFunction_eq_levelMoment, levelMoment, h0,
        intMatrix_mulVec_natCast_div, intMatrix_transpose_mulVec_natCast_div, hkf, levelRoot_pow_eight_mul hM,
        mul_one]
      rfl
    gradientDeterminant_eq := fun τ hτ E => by
      have hτ' := siegel_unimodular hVU hτ
      have hrow : ∀ i j, levelMoment {j} M τ 0 (E i) = levelRoot M ^ (8 * M * kf (E i)) *
          ∑ k, levelMoment {k} M ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)) 0
            (modMulVec M U⁻¹ (E i).1, modMulVec M Uᵀ (E i).2) * (U.map ((↑) : ℤ → ℂ))ᵀ k j := by
        intro i j
        have h1 := thetaMoment_single_unimodular hVU hUV hτ' (fun j => (((E i).1 j : ℕ) : ℝ) / M)
          (fun j => (0 : Fin g → ℂ) j + (((E i).2 j : ℕ) : ℂ) / M) j
        rw [hback] at h1
        rw [levelMoment, h1, intMatrix_mulVec_natCast_div, intMatrix_transpose_mulVec_natCast_div,
          levelRoot_pow_eight_mul hM, Finset.mul_sum]
        simp only [hkf]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Matrix.transpose_apply, Matrix.map_apply]
        ring
      have hmat : (Matrix.of fun i j => levelMoment {j} M τ 0 (E i)) = Matrix.of fun i j =>
          levelRoot M ^ (8 * M * kf (E i)) *
            ((Matrix.of fun i k => levelMoment {k} M ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)) 0
              (modMulVec M U⁻¹ (E i).1, modMulVec M Uᵀ (E i).2)) * (U.map ((↑) : ℤ → ℂ))ᵀ) i j := by
        ext i j
        rw [Matrix.of_apply, Matrix.of_apply, hrow, Matrix.mul_apply]
        rfl
      rw [gradientDeterminant, gradientDeterminant, hmat, Matrix.det_mul_column, Matrix.det_mul,
        Matrix.det_transpose, hdetU, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, one_pow, mul_one, pow_add]
      ring_nf
      rfl
    det_fderiv := fun x => by
      rw [fderiv_coneMap_unimodular, one_pow, mul_one]
      exact hvol _ hdet0 }, fun τ => rfl⟩

end AbcNumberFields.ThetaHeights
