import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main02
set_option autoImplicit false
open PadicHodge PadicHodge.W PadicHodge.G
open scoped TensorProduct
noncomputable section
namespace ArtinAllFieldsProofs.CrystallineAdmissibility
variable {p : ℕ} [Fact p.Prime]

def ActOnU (E : PadicCoeffField p) {N : ℕ} (H : Subgroup (Γ p)) (m : ℕ) (ρ : Γ p → GL (Fin N) (Qp p))
    (M : Matrix (Fin N) (Fin N) (BmaxPlusWithCoefficients p (OE E))) : Prop :=
  ∀ g ∈ H, ∃ (r : Matrix (Fin N) (Fin N) (OE E)) (k : ℕ),
    (ρ g).val = ((p : Qp p) ^ k)⁻¹ • r.map (fun x => (x : Qp p)) ∧
    (rB p (OE E) (iR p (OE E) (algebraMap ℤ_[p] (Ainf p) (cyclotomicCharacter (Qp p) p g.toRingEquiv : ℤ_[p])))) ^ m •
        (M * r.map ((rB p _).comp (aR p _))) =
      (p : BmaxPlusWithCoefficients p (OE E)) ^ k • M.map (mσ (OE E) g).B

abbrev BcrisWithClosureCoefficients (p : ℕ) [Fact p.Prime] : Type := Qp p ⊗[ℤ_[p]] Bcris p

theorem act_img (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] {N : ℕ} (H : Subgroup (Γ p)) (m : ℕ)
    (ρ : Γ p → GL (Fin N) (Qp p)) (Y : Matrix (Fin N) (Fin N) (BmaxPlusWithCoefficients p (OE E))) (hA : ActOnU E H m ρ Y)
    (G : BmaxPlusWithCoefficients p (OE E) →+* BcrisWithClosureCoefficients p)
    (a1 : ∀ a, G (rB p _ (aR p _ a)) = algebraMap (Qp p) _ a)
    (a3 : ∀ g z, G ((mσ _ g).B z) = algClosureTensorMap (σB g) (G z)) (g : Γ p) (hg : g ∈ H) :
    (algebraMap (Qp p) (BcrisWithClosureCoefficients p) (algebraMap ℤ_[p] (Qp p) (chi g))) ^ m •
        (Y.map G * (ρ g).val.map (algebraMap (Qp p) (BcrisWithClosureCoefficients p))) = (Y.map G).map (algClosureTensorMap (σB g)) := by
  obtain ⟨r, k, hr, e⟩ := hA g hg
  have az : ∀ z : ℤ_[p], G (rB p _ (iR p _ (algebraMap _ _ z))) = algebraMap (Qp p) _ (algebraMap _ _ z) :=
    fun z => by rw [← aR_alg, a1]; rfl
  have e1 := congrArg (·.map G) e
  simp only [Matrix.map_smul' _ _ _ (map_mul G), Matrix.map_mul, Matrix.map_map] at e1
  have hq : algebraMap (Qp p) (BcrisWithClosureCoefficients p) (((p : Qp p) ^ k)⁻¹) * algebraMap (Qp p) (BcrisWithClosureCoefficients p) ((p : Qp p) ^ k) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)), map_one]
  have eρ : (ρ g).val.map (algebraMap (Qp p) (BcrisWithClosureCoefficients p)) =
      algebraMap (Qp p) (BcrisWithClosureCoefficients p) (((p : Qp p) ^ k)⁻¹) • r.map (fun x => G (rB p _ (aR p _ x))) := by
    rw [hr]; ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, a1]
  have e2 : r.map (⇑G ∘ ⇑((rB p (OE E)).comp (aR p (OE E)))) = r.map (fun x => G (rB p _ (aR p _ x))) := rfl
  have e3 : Y.map (⇑G ∘ ⇑(mσ (OE E) g).B) = (Y.map G).map (algClosureTensorMap (σB g)) := by
    ext i j; simp [a3]
  have e4 : G ((rB p (OE E)) ((iR p (OE E)) ((algebraMap ℤ_[p] (Ainf p))
      ↑((cyclotomicCharacter (Qp p) p) g.toRingEquiv))) ^ m) =
      (algebraMap (Qp p) (BcrisWithClosureCoefficients p) (algebraMap ℤ_[p] (Qp p) (chi g))) ^ m := by
    rw [map_pow, az]; rfl
  have e5 : G ((p : BmaxPlusWithCoefficients p (OE E)) ^ k) = algebraMap (Qp p) (BcrisWithClosureCoefficients p) ((p : Qp p) ^ k) := by
    rw [map_pow, map_natCast, map_pow, map_natCast]
  rw [e2, e3, e4, e5] at e1
  rw [eρ, Matrix.mul_smul, smul_comm, e1, smul_smul, hq, one_smul]

theorem inv_basis (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] {N : ℕ} (H : Subgroup (Γ p)) (m : ℕ)
    (ρ : Γ p → GL (Fin N) (Qp p)) (Y Y' : Matrix (Fin N) (Fin N) (BmaxPlusWithCoefficients p (OE E))) (c : ℕ) (hA : ActOnU E H m ρ Y)
    (hY : Y * Y' = tB p (OE E) ^ c • (1 : Matrix (Fin N) (Fin N) _))
    (G : BmaxPlusWithCoefficients p (OE E) →+* BcrisWithClosureCoefficients p)
    (a1 : ∀ a, G (rB p _ (aR p _ a)) = algebraMap (Qp p) _ a) (hu : IsUnit (G (tB p _)))
    (a3 : ∀ g z, G ((mσ _ g).B z) = algClosureTensorMap (σB g) (G z)) :
    ∃ W : GL (Fin N) (BcrisWithClosureCoefficients p), W.val * Y.map G = G (tB p _) ^ m • (1 : Matrix (Fin N) (Fin N) _) ∧
      ∀ g ∈ H, act σB ρ g W.val = W.val := by
  set X := Y.map G with hXd
  set u := G (tB p (OE E)) with hud
  have hX : X * Y'.map G = u ^ c • (1 : Matrix (Fin N) (Fin N) _) := by
    rw [hXd, ← Matrix.map_mul, hY]; ext a b; simp [Matrix.one_apply, apply_ite G, hud]
  let v := hu.unit
  have hv : (v : BcrisWithClosureCoefficients p) = u := IsUnit.unit_spec hu
  let Z0 : Matrix (Fin N) (Fin N) (BcrisWithClosureCoefficients p) := ((v⁻¹ ^ c : (BcrisWithClosureCoefficients p)ˣ) : BcrisWithClosureCoefficients p) • Y'.map G
  have XZ : X * Z0 = 1 := by
    rw [Matrix.mul_smul, hX, smul_smul, ← hv, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← mul_pow,
      inv_mul_cancel, one_pow, Units.val_one, one_smul]
  have ZX : Z0 * X = 1 := mul_eq_one_comm.1 XZ
  refine ⟨⟨((v ^ m : (BcrisWithClosureCoefficients p)ˣ) : BcrisWithClosureCoefficients p) • Z0, ((v⁻¹ ^ m : (BcrisWithClosureCoefficients p)ˣ) : BcrisWithClosureCoefficients p) • X, ?_, ?_⟩, ?_, fun g hg => ?_⟩
  · rw [Matrix.smul_mul, Matrix.mul_smul, ZX, smul_smul, ← Units.val_mul, ← mul_pow, mul_inv_cancel, one_pow,
      Units.val_one, one_smul]
  · rw [Matrix.smul_mul, Matrix.mul_smul, XZ, smul_smul, ← Units.val_mul, ← mul_pow, inv_mul_cancel, one_pow,
      Units.val_one, one_smul]
  · show (((v ^ m : (BcrisWithClosureCoefficients p)ˣ) : BcrisWithClosureCoefficients p) • Z0) * X = _
    rw [Matrix.smul_mul, ZX, Units.val_pow_eq_pow_val, hv]
  · have az : ∀ z : ℤ_[p], G (rB p _ (iR p _ (algebraMap _ _ z))) = algebraMap (Qp p) _ (algebraMap _ _ z) :=
      fun z => by rw [← aR_alg, a1]; rfl
    set ch := algebraMap (Qp p) (BcrisWithClosureCoefficients p) (algebraMap ℤ_[p] (Qp p) (chi g)) with hch
    have tu : algClosureTensorMap (σB g) u = ch * u := by
      rw [hud, ← a3, t_σ, map_mul, az]; rfl
    have e1 := act_img E H m ρ Y hA G a1 a3 g hg
    rw [← hXd] at e1
    have e2 : X.map (algClosureTensorMap (σB g)) * Z0.map (algClosureTensorMap (σB g)) = 1 := by
      rw [← Matrix.map_mul, XZ, Matrix.map_one _ (map_zero _) (map_one _)]
    rw [← e1, Matrix.smul_mul, Matrix.mul_assoc] at e2
    have e3 : ch ^ m • ((ρ g).val.map (algebraMap (Qp p) (BcrisWithClosureCoefficients p)) * Z0.map (algClosureTensorMap (σB g))) = Z0 := by
      have := congrArg (Z0 * ·) e2
      simp only [Matrix.mul_smul, ← Matrix.mul_assoc, ZX, Matrix.one_mul, Matrix.mul_one] at this
      exact this
    show (ρ g).val.map (algebraMap _ _) * ((((v ^ m : (BcrisWithClosureCoefficients p)ˣ) : BcrisWithClosureCoefficients p) • Z0).map (algClosureTensorMap (σB g))) =
      ((v ^ m : (BcrisWithClosureCoefficients p)ˣ) : BcrisWithClosureCoefficients p) • Z0
    rw [Matrix.map_smul' _ _ _ (map_mul _), Units.val_pow_eq_pow_val, hv, map_pow, tu, Matrix.mul_smul]
    conv_rhs => rw [← e3]
    rw [smul_smul, mul_pow, mul_comm]

theorem adm_of_inv (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] {N : ℕ} (H : Subgroup (Γ p)) (m : ℕ)
    (ρ : Γ p → GL (Fin N) (Qp p)) (Y Y' : Matrix (Fin N) (Fin N) (BmaxPlusWithCoefficients p (OE E))) (c : ℕ) (hA : ActOnU E H m ρ Y)
    (hY : Y * Y' = tB p (OE E) ^ c • (1 : Matrix (Fin N) (Fin N) _)) : Adm σB H ρ := by
  obtain ⟨G, a1, hu, a3⟩ := ex_Psi E
  obtain ⟨W, -, hW⟩ := inv_basis E H m ρ Y Y' c hA hY G a1 hu a3
  exact ⟨W, hW⟩

end ArtinAllFieldsProofs.CrystallineAdmissibility
