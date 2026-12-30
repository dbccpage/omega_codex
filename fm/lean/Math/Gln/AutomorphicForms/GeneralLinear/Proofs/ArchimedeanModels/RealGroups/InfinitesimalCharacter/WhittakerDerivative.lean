import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.InfinitesimalCharacter.RootSplitting

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.InfinitesimalCharacterLowerRank
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

variable {𝕜 : Type} [RCLike 𝕜] {l n : ℕ}
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]

theorem md_pos {x : 𝕜} (hx : x ≠ 0) : 0 < md x := by unfold md; exact pow_pos (norm_pos_iff.2 hx) _

theorem mp_mul {x y : 𝕜} (hx : x ≠ 0) (hy : y ≠ 0) (s : ℂ) : mp (x * y) s = mp x s * mp y s := by
  unfold mp
  have : md (x * y) = md x * md y := by unfold md; rw [norm_mul, mul_pow]
  rw [this, Real.log_mul (md_pos hx).ne' (md_pos hy).ne', ← Complex.exp_add]
  congr 1; push_cast; ring

theorem mp_add (x : 𝕜) (s s' : ℂ) : mp x (s + s') = mp x s * mp x s' := by
  unfold mp; rw [← Complex.exp_add]; congr 1; ring

theorem mp_real (x : 𝕜) (r : ℝ) : mp x (r : ℂ) = ((Real.exp (r * Real.log (md x)) : ℝ) : ℂ) := by
  unfold mp; push_cast; rfl

theorem mp_one (s : ℂ) : mp (1 : 𝕜) s = 1 := by simp [mp, md]

theorem det_ne (g : GL (Fin n) 𝕜) : g.val.det ≠ 0 := (Matrix.isUnits_det_units g).ne_zero

theorem whittakerFunction_smul_add (R : GL (Fin n) 𝕜 →* (X →L[ℂ] X)) (ℓ : X →ₗ[ℂ] ℂ) (z a : ℂ) (v v' : X) (g : GL (Fin n) 𝕜) :
    TwistedWhittakerCoefficient R ℓ z (a • v + v') g = a * TwistedWhittakerCoefficient R ℓ z v g + TwistedWhittakerCoefficient R ℓ z v' g := by
  simp only [TwistedWhittakerCoefficient, map_add, map_smul, smul_eq_mul]; ring

theorem whittakerFunction_apply_mul (R : GL (Fin n) 𝕜 →* (X →L[ℂ] X)) (ℓ : X →ₗ[ℂ] ℂ) (z : ℂ) (v : X) (a g : GL (Fin n) 𝕜) :
    TwistedWhittakerCoefficient R ℓ z v (a * g) = TwistedWhittakerCoefficient R ℓ z (R g v) a * mp g.val.det z := by
  simp only [TwistedWhittakerCoefficient, map_mul, ContinuousLinearMap.mul_apply, Units.val_mul, Matrix.det_mul, mp_mul (det_ne a) (det_ne g)]; ring

theorem det_hi (u : Fin 1 → Fin l → 𝕜) : (hi u).val.det = 1 := by simp [hi, Matrix.det_fromBlocks_zero₂₁]

theorem det_block₃ (τ : GL (Fin 1) 𝕜) (d : GL (Fin l) 𝕜) : (bl τ d).val.det = τ.val.det * d.val.det := by
  simp [bl, Matrix.det_fromBlocks_zero₂₁]

variable (𝕜) in
structure IsSmoothInvolution (ε : ℂ →+* ℂ) : Prop where
  inv : ∀ c, ε (ε c) = c
  re : ∀ r : ℝ, ε r = r
  lie : ∀ (n : ℕ) (Y : Matrix (Fin n) (Fin n) 𝕜) (φ : GL (Fin n) 𝕜 → ℂ) g, lie (MonoidHom.id _) Y (fun x => ε (φ x)) g = ε (lie (MonoidHom.id _) Y φ g)
  sm : ∀ (n : ℕ) (φ : GL (Fin n) 𝕜 → ℂ), SmoothAt (MonoidHom.id _) φ → SmoothAt (MonoidHom.id _) fun x => ε (φ x)

theorem Ep_ringHom_id : IsSmoothInvolution 𝕜 (RingHom.id ℂ) := ⟨fun _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ h => h⟩

theorem isSmoothInvolution_conj : IsSmoothInvolution 𝕜 (starRingEnd ℂ) := by
  refine ⟨fun c => Complex.conj_conj c, fun r => Complex.conj_ofReal r, fun n Y φ g => ?_, fun n φ h g => ?_⟩
  · unfold RamanujanSelberg.lie
    exact deriv.star
  · obtain ⟨Φ, h1, h2⟩ := h g
    exact ⟨fun x => conj (Φ x), Complex.conjCLE.contDiff.comp_contDiffOn h1, fun y => congrArg conj (h2 y)⟩

def DD (ε : ℂ →+* ℂ) (R : GL (Fin n) 𝕜 →* (X →L[ℂ] X)) (a b : Fin n) (v : X) : X :=
  ((dd 𝕜 : ℂ)⁻¹) • (vectorDerivative R (a, b, false) v) + (-((dd 𝕜 : ℂ)⁻¹ * ε I)) • vectorDerivative R (a, b, true) v

theorem realDegree_cast_ne_zero : (dd 𝕜 : ℂ) ≠ 0 := by
  unfold dd
  exact Nat.cast_ne_zero.2 (Module.finrank_pos (R := ℝ) (M := 𝕜)).ne'

theorem dE_Wv_eq_add_ite {ε : ℂ →+* ℂ} (hε : IsSmoothInvolution 𝕜 ε) (R : GL (Fin n) 𝕜 →* (X →L[ℂ] X)) (ℓ : X →ₗ[ℂ] ℂ) (z : ℂ) (v : X)
    (A : ∀ p g, fld p (TwistedWhittakerCoefficient R ℓ z v) g = TwistedWhittakerCoefficient R ℓ z (vectorDerivative R p v) g + (if p.1 = p.2.1 ∧ p.2.2 = false then z * dd 𝕜 else 0) * TwistedWhittakerCoefficient R ℓ z v g) (a b : Fin n) (g : GL (Fin n) 𝕜) :
    elementaryLieDerivative (MonoidHom.id _) a b (fun x => ε (TwistedWhittakerCoefficient R ℓ z v x)) g = ε (TwistedWhittakerCoefficient R ℓ z (DD ε R a b v) g) + if b = a then ε z * ε (TwistedWhittakerCoefficient R ℓ z v g) else 0 := by
  have a1 := A (a, b, false) g
  have a2 := A (a, b, true) g
  have f1 : fld (a, b, false) (TwistedWhittakerCoefficient R ℓ z v) g = RamanujanSelberg.lie (MonoidHom.id _) (single a b 1) (TwistedWhittakerCoefficient R ℓ z v) g := by simp [fld]
  have f2 : fld (a, b, true) (TwistedWhittakerCoefficient R ℓ z v) g = RamanujanSelberg.lie (MonoidHom.id _) (single a b RCLike.I) (TwistedWhittakerCoefficient R ℓ z v) g := by simp [fld]
  rw [f1] at a1
  rw [f2] at a2
  have hd : ε (dd 𝕜 : ℂ) = dd 𝕜 := map_natCast ε _
  have hdn := realDegree_cast_ne_zero (𝕜 := 𝕜)
  unfold elementaryLieDerivative
  rw [hε.lie, hε.lie, a1, a2]
  have e0 : TwistedWhittakerCoefficient R ℓ z (DD ε R a b v) g = (dd 𝕜 : ℂ)⁻¹ * TwistedWhittakerCoefficient R ℓ z (vectorDerivative R (a, b, false) v) g + (-((dd 𝕜 : ℂ)⁻¹ * ε I)) * TwistedWhittakerCoefficient R ℓ z (vectorDerivative R (a, b, true) v) g := by
    unfold DD
    rw [whittakerFunction_smul_add]
    have := whittakerFunction_smul_add R ℓ z (-((dd 𝕜 : ℂ)⁻¹ * ε I)) (vectorDerivative R (a, b, true) v) 0 g
    rw [add_zero] at this
    rw [this]
    simp [TwistedWhittakerCoefficient]
  rw [e0]
  show _ / (dd 𝕜 : ℂ) = _
  simp only [map_add, map_mul, map_neg, map_inv₀, hd, hε.inv]
  by_cases h : b = a
  · subst h
    simp
    field_simp
    ring
  · have h' : ¬ a = b := fun e => h e.symm
    simp [h, h']
    field_simp
    ring

end GeneralLinearForms.Proofs₂.InfinitesimalCharacterLowerRank
