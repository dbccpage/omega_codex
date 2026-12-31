import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonTransport.Measures
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalEquationTransport

section gen
variable {x y : LocalCorrespondence.LF} {e : y.K ≃+* x.K}

theorem zetaIntegral_pullback_apply (h : Good e) (D : LocalCorrespondence.Ms x) {n m : ℕ} (j : ℕ) (W : x.G n → ℂ) (W' : x.G m → ℂ) (s : ℂ) :
    LocalCorrespondence.RankinSelbergIntegralLowerRank (pD h D) j (fun g => W (mG e n g)) (fun g => W' (mG e m g)) s = LocalCorrespondence.RankinSelbergIntegralLowerRank D j W W' s := by
  unfold LocalCorrespondence.RankinSelbergIntegralLowerRank
  refine unipotentQuotientIntegral_pullback h D _ _ fun g => ?_
  beta_reduce
  rw [int_pi h D, norm_det h]
  congr 3
  funext v
  rw [ev_comp, blk_map]
  congr 2
  funext p
  exact e.apply_symm_apply _

theorem equalRankZetaIntegral_pullback_apply (h : Good e) (D : LocalCorrespondence.Ms x) {n : ℕ} (W W' : x.G (n + 1) → ℂ) (φ : (Fin (n + 1) → x.K) → ℂ)
    (s : ℂ) : LocalCorrespondence.RankinSelbergIntegralEqualRank (pD h D) (fun g => W (mG e _ g)) (fun g => W' (mG e _ g)) (fun v => φ (fun i => e (v i))) s =
      LocalCorrespondence.RankinSelbergIntegralEqualRank D W W' φ s := by
  unfold LocalCorrespondence.RankinSelbergIntegralEqualRank
  refine unipotentQuotientIntegral_pullback h D _ _ fun g => ?_
  beta_reduce
  rw [norm_det h]
  rfl

theorem hat_comp (h : Good e) (D : LocalCorrespondence.Ms x) {n : ℕ} (φ : (Fin n → x.K) → ℂ) :
    LocalCorrespondence.hat (pD h D) (fun v => φ (fun i => e (v i))) = fun b => LocalCorrespondence.hat D φ (fun i => e (b i)) := by
  funext b
  unfold LocalCorrespondence.hat
  rw [int_pi h D]
  congr 1
  funext v
  have h1 : (fun i => e ((fun i => e.symm (v i)) i)) = v := funext fun i => e.apply_symm_apply _
  have h2 : e ((fun i => e.symm (v i)) ⬝ᵥ b) = v ⬝ᵥ (fun i => e (b i)) := by
    simp [dotProduct, map_sum, map_mul]
  beta_reduce
  rw [pD_psi_apply, h2]
  simp only [e.apply_symm_apply]

theorem mapGL_diagonal {A B : Type} [CommRing A] [CommRing B] (f : A ≃+* B) {n : ℕ} (z : Aˣ) :
    mG f n (RamanujanSelberg.blockScalarDiagonal n z) = RamanujanSelberg.blockScalarDiagonal n (Units.map f.toRingHom.toMonoidHom z) := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  rw [mG_val_eq_map]
  simp only [RamanujanSelberg.blockScalarDiagonal, Matrix.map_apply, Matrix.diagonal_apply]
  split_ifs <;> simp

theorem cc_iff (h : Good e) {m : ℕ} (ρ : LocalCorrespondence.Irr y m) (ωx : x.Kˣ →* ℂˣ) (ωy : y.Kˣ →* ℂˣ)
    (hω : ∀ z, ωx (Units.map e.toRingHom.toMonoidHom z) = ωy z) :
    (pI e.symm h.cs ρ).IsCentralCharacter ωx ↔ ρ.IsCentralCharacter ωy := by
  constructor
  · intro H z a
    have := H (Units.map e.toRingHom.toMonoidHom z) a
    rw [pullbackIrr_action, mapGL_diagonal, hω] at this
    have hz : Units.map e.symm.toRingHom.toMonoidHom (Units.map e.toRingHom.toMonoidHom z) = z :=
      Units.ext (e.symm_apply_apply _)
    rwa [hz] at this
  · intro H z (a : ρ.V)
    show ρ.π (mG e.symm m (RamanujanSelberg.blockScalarDiagonal m z)) a = _
    rw [mapGL_diagonal, H, ← hω]
    congr 3
    exact Units.ext (e.apply_symm_apply _)
end gen
end ArtinGaloisProofs.LocalEquationTransport
