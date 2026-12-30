import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.CrystallinityFromPeriods.PeriodRingMap
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.CrystallinityFromPeriods.Idempotents
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.Statement
set_option autoImplicit false
open PadicHodge PadicHodge.W PadicHodge.G
open scoped TensorProduct
noncomputable section
namespace ArtinAllFieldsProofs.CrystallineAdmissibility
variable {p : ℕ} [Fact p.Prime]

section frob

theorem map_mul_alg {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (Φ : A →ₐ[R] A) {N : ℕ}
    (M M' : Matrix (Fin N) (Fin N) A) : (M * M').map Φ = M.map Φ * M'.map Φ :=
  Matrix.map_mul (f := Φ.toRingHom)
variable (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E]

theorem φ_a (a : OE E) : (mφ p (OE E)).B (rB p _ (aR p _ a)) = rB p _ (aR p _ a) := by
  rw [Mor.morphism_map_toBmax, Mor.morphism_map_coeff]; rfl

theorem cancel_right {T : Type} [CommRing T] {N : ℕ} (A B X Q : Matrix (Fin N) (Fin N) T) (s : T) (hs : IsUnit s)
    (hQ : Q * X = s • (1 : Matrix (Fin N) (Fin N) T)) (h : A * X = B * X) : A = B := by
  obtain ⟨v, rfl⟩ := hs
  have h1 : ((v⁻¹ : Tˣ) : T) • Q * X = 1 := by
    rw [Matrix.smul_mul, hQ, smul_smul, Units.inv_mul, one_smul]
  have h2 : X * (((v⁻¹ : Tˣ) : T) • Q) = 1 := mul_eq_one_comm.1 h1
  calc A = A * X * (((v⁻¹ : Tˣ) : T) • Q) := by rw [Matrix.mul_assoc, h2, Matrix.mul_one]
    _ = B * X * (((v⁻¹ : Tˣ) : T) • Q) := by rw [h]
    _ = B := by rw [Matrix.mul_assoc, h2, Matrix.mul_one]

theorem pow_mul_left {T : Type} [Monoid T] (a b : T) (k : ℕ) : (a * b) ^ k * a = a * (b * a) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, ih, ← mul_assoc, mul_assoc a b a, mul_assoc, ← pow_succ']

theorem phi_swap {N : ℕ} (φ : BmaxPlusWithCoefficients p (OE E) →+* BmaxPlusWithCoefficients p (OE E)) (x₀ x₁ : BmaxPlusWithCoefficients p (OE E)) (h0 : φ x₀ = x₁) (h1 : φ x₁ = x₀)
    (A B : Matrix (Fin N) (Fin N) (BmaxPlusWithCoefficients p (OE E))) (hA : A.map φ = A) (hB : B.map φ = B) :
    (x₀ • A + x₁ • B).map φ = x₁ • A + x₀ • B := by
  rw [Matrix.map_add _ (map_add φ), Matrix.map_smul' _ _ _ (map_mul φ), Matrix.map_smul' _ _ _ (map_mul φ), hA, hB, h0, h1]

theorem r_inv {N : ℕ} (H : Subgroup (Γ p)) (m : ℕ) (ρ : Γ p → GL (Fin N) (Qp p)) (hρ : IsRepL H ρ)
    (Y : Matrix (Fin N) (Fin N) (BmaxPlusWithCoefficients p (OE E))) (hA : ActOnU E H m ρ Y) (g : Γ p) (hg : g ∈ H)
    (r : Matrix (Fin N) (Fin N) (OE E)) (k : ℕ) (hr : (ρ g).val = ((p : Qp p) ^ k)⁻¹ • r.map (fun x => (x : Qp p))) :
    ∃ (r₂ : Matrix (Fin N) (Fin N) (OE E)) (k₂ : ℕ),
      r.map ((rB p _).comp (aR p _)) * r₂.map ((rB p _).comp (aR p _)) =
        (p : BmaxPlusWithCoefficients p (OE E)) ^ (k + k₂) • (1 : Matrix (Fin N) (Fin N) _) := by
  obtain ⟨r₂, k₂, hr₂, -⟩ := hA g⁻¹ (inv_mem hg)
  refine ⟨r₂, k₂, ?_⟩
  have h1 : ρ 1 = 1 := by
    have := hρ.2.1 1 H.one_mem 1 H.one_mem
    rw [one_mul] at this
    exact (mul_eq_left.1 this.symm)
  have h2 : (ρ g).val * (ρ g⁻¹).val = 1 := by
    rw [← Units.val_mul, ← hρ.2.1 g hg g⁻¹ (inv_mem hg), mul_inv_cancel, h1, Units.val_one]
  have hp : ((p : Qp p) ^ k)⁻¹ * ((p : Qp p) ^ k₂)⁻¹ ≠ 0 := mul_ne_zero (inv_ne_zero (pow_ne_zero _
    (by exact_mod_cast (Fact.out : p.Prime).ne_zero))) (inv_ne_zero (pow_ne_zero _
    (by exact_mod_cast (Fact.out : p.Prime).ne_zero)))
  have h3 : (r * r₂).map (fun x => (x : Qp p)) = ((p : Qp p) ^ (k + k₂)) • (1 : Matrix (Fin N) (Fin N) (Qp p)) := by
    rw [hr, hr₂, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at h2
    have e : (r * r₂).map (fun x => (x : Qp p)) = r.map (fun x => (x : Qp p)) * r₂.map (fun x => (x : Qp p)) :=
      Matrix.map_mul (f := (OE E).val.toRingHom)
    rw [e]
    have := congrArg (((p : Qp p) ^ (k + k₂)) • ·) h2
    simp only [smul_smul] at this
    rw [← this, pow_add, mul_mul_mul_comm, mul_inv_cancel₀ (pow_ne_zero _
      (by exact_mod_cast (Fact.out : p.Prime).ne_zero)), mul_inv_cancel₀ (pow_ne_zero _
      (by exact_mod_cast (Fact.out : p.Prime).ne_zero)), one_mul, one_smul]
  have h4 : r * r₂ = ((p : OE E) ^ (k + k₂)) • (1 : Matrix (Fin N) (Fin N) (OE E)) := by
    ext i j
    have := congrFun (congrFun h3 i) j
    rw [Matrix.map_apply] at this
    rw [this]
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  have := congrArg (·.map ((rB p (OE E)).comp (aR p (OE E)))) h4
  simp only [Matrix.map_mul, Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_one _ (map_zero _) (map_one _),
    map_pow, map_natCast] at this
  exact this

theorem sig_fix {N : ℕ} (H : Subgroup (Γ p)) (mA : ℕ) (ρ : Γ p → GL (Fin N) (Qp p)) (hρ : IsRepL H ρ)
    (Y Y' : Matrix (Fin N) (Fin N) (BmaxPlusWithCoefficients p (OE E))) (c : ℕ) (hA : ActOnU E H mA ρ Y)
    (hY : Y * Y' = tB p (OE E) ^ c • (1 : Matrix (Fin N) (Fin N) _))
    (Ab : Matrix (Fin N) (Fin N) (BmaxPlusWithCoefficients p (OE E))) (hYφ : Ab * Y.map (mφ p (OE E)).B = (p : BmaxPlusWithCoefficients p (OE E)) ^ mA • Y)
    (g : Γ p) (hg : g ∈ H) : Ab.map (mσ (OE E) g).B = Ab := by
  obtain ⟨r, k, hr, e⟩ := hA g hg
  obtain ⟨r₂, k₂, hrr⟩ := r_inv E H mA ρ hρ Y hA g hg r k hr
  set σ := (mσ (OE E) g).B with hσ
  set Φ := (mφ p (OE E)).B with hΦ
  set ch := rB p (OE E) (iR p (OE E) (algebraMap ℤ_[p] (Ainf p) (cyclotomicCharacter (Qp p) p g.toRingEquiv : ℤ_[p])))
    with hch
  set R := r.map ((rB p _).comp (aR p _)) with hR
  have hΦch : Φ ch = ch := by
    rw [hch, hΦ, Mor.morphism_map_toBmax, Mor.morphism_map_ainf]
    congr 2
    exact AlgHom.commutes _ _
  have hchu : IsUnit ch := ((Units.isUnit _).map (algebraMap ℤ_[p] (Ainf p))).map _ |>.map _
  have hΦR : R.map Φ = R := by
    ext i j; simp [hR, hΦ, φ_a]
  have hΦp : ∀ j : ℕ, Φ ((p : BmaxPlusWithCoefficients p (OE E)) ^ j) = (p : BmaxPlusWithCoefficients p (OE E)) ^ j := fun j => by simp
  have hσp : ∀ j : ℕ, σ ((p : BmaxPlusWithCoefficients p (OE E)) ^ j) = (p : BmaxPlusWithCoefficients p (OE E)) ^ j := fun j => by simp
  have e1 : ch ^ mA • (Y.map Φ * R) = (p : BmaxPlusWithCoefficients p (OE E)) ^ k • (Y.map Φ).map σ := by
    have := congrArg (·.map Φ) e
    simp only [Matrix.map_smul' _ _ _ (map_mul Φ), Matrix.map_mul, map_pow, hΦch, hΦR, hΦp] at this
    rw [this, Matrix.map_map, Matrix.map_map]
    congr 1; congr 1; funext z; exact (σB_φB g z).symm
  have e2 : Ab.map σ * (Y.map Φ).map σ = (p : BmaxPlusWithCoefficients p (OE E)) ^ mA • Y.map σ := by
    have := congrArg (·.map σ) hYφ
    simp only [Matrix.map_smul' _ _ _ (map_mul σ), Matrix.map_mul, hσp] at this
    exact this
  have e3 : ch ^ mA • ((Ab.map σ - Ab) * Y.map Φ * R) = 0 := by
    have a1 : (p : BmaxPlusWithCoefficients p (OE E)) ^ k • (Ab.map σ * (Y.map Φ).map σ) = ch ^ mA • (Ab.map σ * Y.map Φ * R) := by
      rw [← Matrix.mul_smul, ← e1, Matrix.mul_smul, Matrix.mul_assoc]
    have a2 : (p : BmaxPlusWithCoefficients p (OE E)) ^ k • ((p : BmaxPlusWithCoefficients p (OE E)) ^ mA • Y.map σ) = ch ^ mA • (Ab * Y.map Φ * R) := by
      rw [smul_comm, ← e, hYφ, Matrix.smul_mul, smul_comm]
    rw [e2] at a1
    rw [Matrix.sub_mul, Matrix.sub_mul, smul_sub, ← a1, a2, sub_self]
  have e4 : (Ab.map σ - Ab) * Y.map Φ * R = 0 := by
    obtain ⟨v, hv⟩ := hchu.pow mA
    have := congrArg (((v⁻¹ : (BmaxPlusWithCoefficients p (OE E))ˣ) : BmaxPlusWithCoefficients p (OE E)) • ·) e3
    simp only [smul_zero, smul_smul, ← hv, Units.inv_mul, one_smul] at this
    exact this
  have e5 : (p : BmaxPlusWithCoefficients p (OE E)) ^ (k + k₂) • ((Ab.map σ - Ab) * Y.map Φ) = 0 := by
    have := congrArg (· * r₂.map ((rB p _).comp (aR p _))) e4
    simp only [Matrix.zero_mul, Matrix.mul_assoc, hrr] at this
    simp only [Matrix.mul_smul, Matrix.mul_one] at this
    exact this
  have e6 : (Ab.map σ - Ab) * Y.map Φ = 0 := by
    have hu := (isUnit_p_bmaxPlusWithCoefficients (p := p) (A := OE E)).pow (k + k₂)
    obtain ⟨v, hv⟩ := hu
    have := congrArg (((v⁻¹ : (BmaxPlusWithCoefficients p (OE E))ˣ) : BmaxPlusWithCoefficients p (OE E)) • ·) e5
    simp only [smul_zero, smul_smul, ← hv, Units.inv_mul, one_smul] at this
    exact this
  have e7 : ((p : BmaxPlusWithCoefficients p (OE E)) * tB p (OE E)) ^ c • (Ab.map σ - Ab) = 0 := by
    have h1 : Y.map Φ * Y'.map Φ = ((p : BmaxPlusWithCoefficients p (OE E)) * tB p (OE E)) ^ c • (1 : Matrix (Fin N) (Fin N) _) := by
      rw [← Matrix.map_mul, hY, Matrix.map_smul' _ _ _ (map_mul Φ), Matrix.map_one _ (map_zero _) (map_one _),
        map_pow, hΦ, t_phi]
    have := congrArg (· * Y'.map Φ) e6
    simp only [Matrix.zero_mul, Matrix.mul_assoc, h1, Matrix.mul_smul, Matrix.mul_one] at this
    exact this
  have e8 : Ab.map σ - Ab = 0 := by
    have := smul_cancel _ (prime_mul_tB_pow_mem_nonZeroDivisors E c) _ _ (e7.trans (smul_zero _).symm)
    exact this
  exact sub_eq_zero.1 e8
end frob

theorem frobeniusMatrix_of_period_relation (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] {n : ℕ} (H : Subgroup (Γ p)) (mA : ℕ)
    (ρ : Γ p → GL (Fin (n + 1)) (Qp p)) (hρ : IsRepL H ρ)
    (Y Y' : Matrix (Fin (n + 1)) (Fin (n + 1)) (BmaxPlusWithCoefficients p (OE E))) (c : ℕ) (hA : ActOnU E H mA ρ Y)
    (hY : Y * Y' = tB p (OE E) ^ c • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) _))
    (e₀ e₁ : AinfWithCoefficients p (OE E)) (idem : e₀ * e₀ = e₀) (sum : e₀ + e₁ = 1) (phi : (mφ p (OE E)).R e₀ = e₁)
    (a : Fin (n + 1) → OE E) (l₀ l₁ : Fin (n + 1) → ℕ) (hl0 : l₀ 0 = 0) (hn : 1 ≤ n)
    (hYφ : CompanionDiagonalMatrix (rB p (OE E) e₁) (rB p (OE E) e₀) (p : BmaxPlusWithCoefficients p (OE E)) (fun i => rB p (OE E) (aR p (OE E) (a i))) l₀ l₁ *
      Y.map (mφ p (OE E)).B = (p : BmaxPlusWithCoefficients p (OE E)) ^ mA • Y)
    (f : ℕ) (hf : Even f) :
    EichlerShimuraIwahori.HasFrobeniusMatrix H ρ f ((CompanionMatrixOfRow (fun i => (a i : Qp p)) * Matrix.diagonal (fun i => (p : Qp p) ^ (l₀ i + l₁ i))) ^ (f / 2)) := by
  classical
  obtain ⟨k, rfl⟩ := hf
  have hk2 : (k + k) / 2 = k := by omega
  rw [hk2]
  obtain ⟨G, a1, hu, a3, a4⟩ := exists_equivariant_map_bmax_bcris E
  obtain ⟨W, hWX, hWi⟩ := inv_basis E H mA ρ Y Y' c hA hY G a1 hu a3
  set x₀ : BmaxPlusWithCoefficients p (OE E) := rB p (OE E) e₁ with hx0
  set x₁ : BmaxPlusWithCoefficients p (OE E) := rB p (OE E) e₀ with hx1
  have he1 : e₁ = 1 - e₀ := eq_sub_of_add_eq' sum
  have hC : AreComplementaryIdempotents x₀ x₁ := ⟨by rw [hx0, ← map_mul, he1, sub_mul, one_mul, mul_sub, mul_one, idem, sub_self, sub_zero],
    by rw [hx0, hx1, ← map_add, add_comm, sum, map_one]⟩
  set Φb := (mφ p (OE E)).B with hΦb
  have hφe1 : (mφ p (OE E)).R e₁ = e₀ := by
    have := congrArg (mφ p (OE E)).R sum
    rw [map_add, map_one, phi] at this
    linear_combination this - sum
  have φx0 : Φb x₀ = x₁ := by rw [hx0, hx1, hΦb, Mor.morphism_map_toBmax, hφe1]
  have φx1 : Φb x₁ = x₀ := by rw [hx0, hx1, hΦb, Mor.morphism_map_toBmax, phi]
  set a' : Fin (n + 1) → BmaxPlusWithCoefficients p (OE E) := fun i => rB p (OE E) (aR p (OE E) (a i)) with ha'
  set Cb := CompanionMatrixOfRow a' with hCb
  set D0 : Matrix (Fin (n + 1)) (Fin (n + 1)) (BmaxPlusWithCoefficients p (OE E)) := Matrix.diagonal fun i => (p : BmaxPlusWithCoefficients p (OE E)) ^ l₀ i
    with hD0
  set D1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (BmaxPlusWithCoefficients p (OE E)) := Matrix.diagonal fun i => (p : BmaxPlusWithCoefficients p (OE E)) ^ l₁ i
    with hD1
  set Ab := CompanionDiagonalMatrix x₀ x₁ (p : BmaxPlusWithCoefficients p (OE E)) a' l₀ l₁ with hAbd
  have hAb : Ab = x₀ • (Cb * D0) + x₁ • D1 := hC.companionDiagonalMatrix_eq_add_smul _ _ _ _
  have fCb : Cb.map Φb = Cb := by
    ext i j; simp only [hCb, CompanionMatrixOfRow, Matrix.map_apply, Matrix.of_apply]; split_ifs <;> simp [ha', hΦb, φ_a]
  have fD0 : D0.map Φb = D0 := by rw [hD0, Matrix.diagonal_map (map_zero _)]; simp
  have fD1 : D1.map Φb = D1 := by rw [hD1, Matrix.diagonal_map (map_zero _)]; simp
  have fCD : (Cb * D0).map Φb = Cb * D0 := by rw [Matrix.map_mul, fCb, fD0]
  have φAb : Ab.map Φb = x₀ • D1 + x₁ • (Cb * D0) := by
    rw [hAb, phi_swap E Φb x₀ x₁ φx0 φx1 _ _ fCD fD1]; exact add_comm _ _
  set Φ := coeffTensorMap (Qp p) (φB (p := p)) with hΦ
  set X := Y.map G with hXd
  set u := G (tB p (OE E)) with hud
  have hΦu : Φ u = (p : BcrisWithClosureCoefficients p) * u := by
    have ht := t_phi (p := p) (A := OE E)
    rw [← hΦb] at ht
    rw [hud, ← a4, ht, map_mul, map_natCast]
  have e1 : W.val.map Φ * X.map Φ = ((p : BcrisWithClosureCoefficients p) * u) ^ mA • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) _) := by
    have := congrArg (·.map Φ) hWX
    simp only [map_mul_alg, Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_one _ (map_zero _) (map_one _),
      map_pow] at this
    rw [← hΦu]; exact this
  have e2 : X.map Φ = (Y.map Φb).map G := by
    rw [hXd, Matrix.map_map, Matrix.map_map]; congr 1; funext z; exact (a4 z).symm
  have e3 : Ab.map G * (Y.map Φb).map G = (p : BcrisWithClosureCoefficients p) ^ mA • X := by
    have := congrArg (·.map G) hYφ
    simp only [Matrix.map_mul, Matrix.map_smul' _ _ _ (map_mul _), map_pow, map_natCast] at this
    exact this
  have hpu : IsUnit (((p : BcrisWithClosureCoefficients p) * u) ^ mA) := ((p_unit_T).mul hu).pow _
  have φW : W.val.map Φ = W.val * Ab.map G := by
    refine cancel_right _ _ (X.map Φ) (W.val.map Φ) _ hpu e1 ?_
    rw [e1, Matrix.mul_assoc, e2, e3, Matrix.mul_smul, hWX, smul_smul, mul_pow]
  let Pj : ℕ → Matrix (Fin (n + 1)) (Fin (n + 1)) (BmaxPlusWithCoefficients p (OE E)) := fun j => Nat.rec 1 (fun _ M => Ab * M.map Φb) j
  have hPj0 : Pj 0 = 1 := rfl
  have hPjs : ∀ j, Pj (j + 1) = Ab * (Pj j).map Φb := fun j => rfl
  have hiter : ∀ j : ℕ, W.val.map (⇑Φ)^[j] = W.val * (Pj j).map G := by
    intro j
    induction j with
    | zero => simp [hPj0, Matrix.map_one _ (map_zero G) (map_one G)]
    | succ j ih =>
      have h1 : W.val.map (⇑Φ)^[j + 1] = (W.val.map (⇑Φ)^[j]).map Φ := by
        rw [Matrix.map_map]; congr 1; funext z; exact Function.iterate_succ_apply' _ _ _
      rw [h1, ih, hPjs, map_mul_alg Φ, φW, Matrix.map_mul, Matrix.mul_assoc]
      congr 2
      rw [Matrix.map_map, Matrix.map_map]; congr 1; funext z; exact (a4 z).symm
  set U := Cb * D0 * D1 with hU
  set V := D1 * (Cb * D0) with hV
  have fU : U.map Φb = U := by rw [hU, Matrix.map_mul, fCD, fD1]
  have fV : V.map Φb = V := by rw [hV, Matrix.map_mul, fCD, fD1]
  have fpow : ∀ (M : Matrix (Fin (n + 1)) (Fin (n + 1)) (BmaxPlusWithCoefficients p (OE E))) (j : ℕ), M.map Φb = M → (M ^ j).map Φb = M ^ j :=
    fun M j hM => by rw [← RingHom.mapMatrix_apply, map_pow, RingHom.mapMatrix_apply, hM]
  have hAA : Ab * Ab.map Φb = x₀ • U + x₁ • V := by
    rw [φAb, hAb, hC.mul, hU, hV]
  have hP2 : ∀ j, Pj (2 * j) = x₀ • U ^ j + x₁ • V ^ j := by
    intro j
    induction j with
    | zero => simp only [Nat.mul_zero, hPj0, pow_zero]; exact hC.one.symm
    | succ j ih =>
      have hP2s : Pj (2 * j + 2) = Ab * (Ab * (Pj (2 * j)).map Φb).map Φb := rfl
      rw [show 2 * (j + 1) = 2 * j + 2 by ring, hP2s, ih]
      rw [phi_swap E Φb x₀ x₁ φx0 φx1 _ _ (fpow U j fU) (fpow V j fV)]
      rw [Matrix.map_mul, phi_swap E Φb x₁ x₀ φx1 φx0 _ _ (fpow U j fU) (fpow V j fV), ← Matrix.mul_assoc, hAA,
        hC.mul, ← pow_succ', ← pow_succ']
  obtain ⟨q, hq⟩ : ∃ q : BmaxPlusWithCoefficients p (OE E), (p : BmaxPlusWithCoefficients p (OE E)) * q = 1 := by
    obtain ⟨v, hv⟩ := isUnit_p_bmaxPlusWithCoefficients (p := p) (A := OE E); exact ⟨((v⁻¹ : (BmaxPlusWithCoefficients p (OE E))ˣ) : BmaxPlusWithCoefficients p (OE E)), by rw [← hv]; simp⟩
  set S := x₀ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (BmaxPlusWithCoefficients p (OE E))) + x₁ • D1 with hS
  set S' := x₀ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (BmaxPlusWithCoefficients p (OE E))) + x₁ • Matrix.diagonal fun i => q ^ l₁ i with hS'
  have hSS : S * S' = 1 := by
    rw [hS, hS', hC.mul, Matrix.one_mul, hD1, Matrix.diagonal_mul_diagonal]
    simp only [← mul_pow, hq, one_pow]
    rw [Matrix.diagonal_one]; exact hC.one
  have hPS : Pj (2 * k) * S = S * U ^ k := by
    rw [hP2, hS, hC.mul, Matrix.mul_one]
    conv_rhs => rw [← hC.eq (U ^ k), hC.mul, Matrix.one_mul]
    congr 2
    rw [hV, hU, Matrix.mul_assoc Cb D0 D1, ← Matrix.mul_assoc Cb D0 D1]
    exact pow_mul_left D1 (Cb * D0) k
  have fS2 : ∀ j, S.map (⇑Φb)^[2 * j] = S := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 : S.map (⇑Φb)^[2 * (j + 1)] = ((S.map (⇑Φb)^[2 * j]).map Φb).map Φb := by
        rw [Matrix.map_map, Matrix.map_map]; congr 1; funext z
        rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, Function.iterate_succ_apply', Function.iterate_succ_apply']; rfl
      rw [h1, ih, hS, phi_swap E Φb x₀ x₁ φx0 φx1 _ _ (Matrix.map_one _ (map_zero _) (map_one _)) fD1,
        phi_swap E Φb x₁ x₀ φx1 φx0 _ _ (Matrix.map_one _ (map_zero _) (map_one _)) fD1]
  have hσS : ∀ g ∈ H, S.map (mσ (OE E) g).B = S := by
    intro g hg
    have hfix := sig_fix E H mA ρ hρ Y Y' c hA hY Ab hYφ g hg
    have i1 : (1 : ℕ) < n + 1 := by omega
    have h10 := congrFun (congrFun hfix ⟨1, i1⟩) 0
    have hentryOneZero : Ab ⟨1, i1⟩ 0 = x₀ := by
      rw [hAb]
      simp [hCb, CompanionMatrixOfRow, hD0, hD1, Matrix.mul_diagonal, hl0, Matrix.diagonal_apply_ne, hC.idem]
    rw [Matrix.map_apply, hentryOneZero] at h10
    have h11 : (mσ (OE E) g).B x₁ = x₁ := by
      have : x₁ = 1 - x₀ := eq_sub_of_add_eq' hC.sum
      rw [this, map_sub, map_one, h10]
    have fD1' : D1.map (mσ (OE E) g).B = D1 := by rw [hD1, Matrix.diagonal_map (map_zero _)]; simp
    rw [hS, Matrix.map_add _ (map_add _), Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_smul' _ _ _ (map_mul _), h10,
      h11, Matrix.map_one _ (map_zero _) (map_one _), fD1']
  have hSG : S.map G * S'.map G = 1 := by
    rw [← Matrix.map_mul, hSS, Matrix.map_one _ (map_zero _) (map_one _)]
  let W' : GL (Fin (n + 1)) (BcrisWithClosureCoefficients p) := W * ⟨S.map G, S'.map G, hSG, mul_eq_one_comm.1 hSG⟩
  refine ⟨W', fun g hg => ?_, ?_⟩
  · show (ρ g).val.map (algebraMap _ _) * (W.val * S.map G).map (algClosureTensorMap (σB g)) = W.val * S.map G
    have hSτ : (S.map G).map (algClosureTensorMap (σB g)) = S.map G := by
      have : (S.map G).map (algClosureTensorMap (σB g)) = (S.map (mσ (OE E) g).B).map G := by
        rw [Matrix.map_map, Matrix.map_map]; congr 1; funext z; exact (a3 g z).symm
      rw [this, hσS g hg]
    rw [map_mul_alg (algClosureTensorMap (σB g)), ← Matrix.mul_assoc, hSτ]
    have := hWi g hg
    rw [act] at this
    rw [this]
  · show (W.val * S.map G).map (⇑Φ)^[k + k] = (W.val * S.map G) * _
    have hΨ : (⇑Φ)^[k + k] = ⇑((Φ : BcrisWithClosureCoefficients p →+* BcrisWithClosureCoefficients p) ^ (k + k)) := (RingHom.coe_pow _ _).symm
    have hsemi : Function.Semiconj G Φb Φ := fun z => a4 z
    have hit : ∀ z, (⇑Φ)^[k + k] (G z) = G ((⇑Φb)^[k + k] z) := fun z => ((hsemi.iterate_right (k + k)) z).symm
    have fS2' : S.map (⇑Φb)^[k + k] = S := by rw [← two_mul]; exact fS2 k
    have hS2 : (S.map G).map (⇑Φ)^[k + k] = S.map G := by
      have : (S.map G).map (⇑Φ)^[k + k] = (S.map (⇑Φb)^[k + k]).map G := by
        rw [Matrix.map_map, Matrix.map_map]; congr 1; funext z; exact hit z
      rw [this, fS2']
    have hUG : U.map G = (CompanionMatrixOfRow (fun i => (a i : Qp p)) *
        Matrix.diagonal (fun i => (p : Qp p) ^ (l₀ i + l₁ i))).map (algebraMap (Qp p) (BcrisWithClosureCoefficients p)) := by
      ext i j
      simp only [Matrix.map_apply, hU, hCb, hD0, hD1, Matrix.mul_diagonal, CompanionMatrixOfRow, Matrix.of_apply, pow_add]
      split_ifs <;> simp only [ha', a1, map_mul, map_pow, map_natCast, map_one, map_zero, mul_assoc, one_mul, zero_mul]
    have hT : (U ^ k).map G = ((CompanionMatrixOfRow (fun i => (a i : Qp p)) *
        Matrix.diagonal (fun i => (p : Qp p) ^ (l₀ i + l₁ i))) ^ k).map (algebraMap (Qp p) (BcrisWithClosureCoefficients p)) := by
      rw [← RingHom.mapMatrix_apply, map_pow, RingHom.mapMatrix_apply, hUG,
        ← RingHom.mapMatrix_apply (algebraMap (Qp p) (BcrisWithClosureCoefficients p)), ← map_pow]
      rfl
    rw [hΨ, Matrix.map_mul, ← hΨ, hiter, hS2, ← two_mul, Matrix.mul_assoc, ← Matrix.map_mul, hPS, Matrix.map_mul,
      ← Matrix.mul_assoc, hT]


theorem even_of_residueDegreeDvd_of_roots_of_unity_mem (K : PadicCoeffField p) (hK : ∀ z : Qp p, z ^ (p ^ 2 - 1) = 1 → z ∈ K) (f : ℕ)
    (hf : EichlerShimuraIwahori.ResidueFieldDegreeDivides K.fixingSubgroup f) : Even f := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hP2 : 2 * p ≤ p ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right p hp2
  set q := p ^ 2 - 1 with hqd
  have hq1 : 1 < q := by omega
  haveI : NeZero (q : Qp p) := ⟨by exact_mod_cast (show q ≠ 0 by omega)⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic q (Qp p)) (by
    rw [Polynomial.degree_cyclotomic]
    exact_mod_cast (Nat.totient_pos.2 (by omega)).ne')
  have hzp : IsPrimitiveRoot z q := Polynomial.isRoot_cyclotomic_iff.1 hz
  have hzq : z ^ q = 1 := hzp.pow_eq_one
  have hz0 : z ≠ 0 := hzp.ne_zero (by omega)
  have hfix : ∀ g ∈ K.fixingSubgroup, g z = z := fun g hg =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg z (hK z hzq)
  have hn1 : ‖z‖ = 1 := by
    have := congrArg norm hzq
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 this
  have h := hf.2 z hfix (le_of_eq hn1)
  have hzf : z ^ p ^ f = z := by
    by_contra hne
    set ω := z ^ p ^ f * z⁻¹ with hω
    have hω1 : ω ≠ 1 := fun h1 => hne (by
      have := congrArg (· * z) h1
      simpa [hω, mul_assoc, inv_mul_cancel₀ hz0] using this)
    have hωq : ω ^ q = 1 := by
      rw [hω, mul_pow, inv_pow, ← pow_mul, mul_comm (p ^ f), pow_mul, hzq, one_pow, one_mul, inv_one]
    have hωn : ‖ω - 1‖ < 1 := by
      have : ω - 1 = (z ^ p ^ f - z) * z⁻¹ := by rw [hω, sub_mul, mul_inv_cancel₀ hz0]
      rw [this, norm_mul, norm_inv, hn1, inv_one, mul_one]; exact h
    have hnω : ∀ j : ℕ, ‖ω ^ j‖ = 1 := fun j => by
      rw [norm_pow, hω, norm_mul, norm_pow, hn1, norm_inv, hn1]; simp
    have hsum : ∑ i ∈ Finset.range q, ω ^ i = 0 := by
      have := geom_sum_mul ω q
      rw [hωq, sub_self] at this
      exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hω1)
    have hj : ∀ j : ℕ, ‖1 - ω ^ j‖ ≤ ‖ω - 1‖ := by
      intro j
      have e : 1 - ω ^ j = -((ω - 1) * ∑ i ∈ Finset.range j, ω ^ i) := by rw [mul_geom_sum]; ring
      rw [e, norm_neg, norm_mul]
      refine mul_le_of_le_one_right (norm_nonneg _) ?_
      exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => (hnω i).le
    have hqn : ‖(q : Qp p)‖ < 1 := by
      have e : (q : Qp p) = ∑ i ∈ Finset.range q, (1 - ω ^ i) := by
        rw [Finset.sum_sub_distrib, hsum, sub_zero]; simp
      rw [e]
      exact lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
        fun i _ => hj i) hωn
    have e2 : (q : Qp p) = algebraMap ℚ_[p] (Qp p) (((q : ℤ) : ℤ_[p]) : ℚ_[p]) := by simp
    rw [e2, PadicAlgCl.norm_extends, PadicInt.padic_norm_e_of_padicInt, PadicInt.norm_int_lt_one_iff_dvd] at hqn
    have h1 : (p : ℤ) ∣ (p : ℤ) ^ 2 := dvd_pow_self _ two_ne_zero
    have h2 : (p : ℤ) ∣ 1 := by
      have : ((p ^ 2 : ℕ) : ℤ) = (q : ℤ) + 1 := by rw [hqd, Nat.cast_sub (by omega), Nat.cast_one]; ring
      have h3 := (Int.dvd_add_right hqn).1 (by rw [← this]; push_cast; exact h1)
      exact h3
    have := Int.eq_one_of_dvd_one (by positivity) h2
    omega
  have hdv : q ∣ p ^ f - 1 := by
    refine (hzp.pow_eq_one_iff_dvd _).1 ?_
    have : z ^ (p ^ f - 1) * z = z := by rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega)), hzf]
    exact mul_right_cancel₀ hz0 (this.trans (one_mul z).symm)
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  obtain ⟨j, rfl⟩ := hodd
  have hmod : p ^ (2 * j + 1) ≡ p [MOD q] := by
    have h1 : p ^ 2 ≡ 1 [MOD q] := ((Nat.modEq_iff_dvd' (by omega)).2 dvd_rfl).symm
    have := (h1.pow j).mul_right p
    rw [one_pow, one_mul, ← pow_mul, ← pow_succ] at this
    exact this
  have h2 : p ^ (2 * j + 1) ≡ 1 [MOD q] := ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))).2 hdv).symm
  have h3 : q ∣ p - 1 := (Nat.modEq_iff_dvd' (by omega)).1 (h2.symm.trans hmod)
  have := Nat.le_of_dvd (by omega) h3
  omega


end ArtinAllFieldsProofs.CrystallineAdmissibility
