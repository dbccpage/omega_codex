import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.UnramifiedSelfTwist.UnramifiedExtension
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.UnramifiedSelfTwist.CliffordArgument
import Gln.ArtinConjecture.GaloisFields.LFunctions.Doubling.UnramifiedZeta
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsExistence.Uniqueness
import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentations.ConductorSteps
set_option autoImplicit false
open scoped Classical
open Matrix Module
noncomputable section
namespace ArtinGaloisProofs.a5_e2d

theorem chi_val {x : LocalCorrespondence.LF} {χ : x.Kˣ →* ℂˣ} (hu : ArtinGalois.EllipticWhittakerLocal.IsUnramifiedLocalCharacter χ) {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) (t : x.Kˣ)
    (k : ℤ) (ht : ‖(t : x.K)‖ = (x.q : ℝ) ^ k) : χ t = (χ ϖ) ^ (-k) := by
  have hn : ‖(ϖ : x.K)‖ = (x.q : ℝ) ^ (-1 : ℤ) := (unif_iff x.v (ϖ : x.K)).1 hϖ
  have q0 : (x.q : ℝ) ≠ 0 := by
    have : 1 < x.q := NumberField.HeightOneSpectrum.one_lt_absNorm x.v
    exact_mod_cast (by omega : x.q ≠ 0)
  have h1 : ‖((t * ϖ ^ k : x.Kˣ) : x.K)‖ = 1 := by
    rw [Units.val_mul, Units.val_zpow_eq_zpow_val, norm_mul, norm_zpow, ht, hn, ← _root_.zpow_mul, ← zpow_add₀ q0]
    simp
  have h2 := hu _ h1
  rw [map_mul, map_zpow] at h2
  rw [_root_.zpow_neg]; exact eq_inv_of_mul_eq_one_left h2

theorem char_of_eig {H : Type} [Group H] {n : ℕ} (ρ : H →* Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) (hv : v ≠ 0)
    (h : ∀ g, ∃ μ : ℂ, ρ g *ᵥ v = μ • v) :
    ∃ ψ : H →* Matrix (Fin 1) (Fin 1) ℂ, (∀ g, ρ g *ᵥ v = ψ g 0 0 • v) ∧ ∀ g, ρ g = 1 → ψ g = 1 := by
  obtain ⟨i, hi0⟩ := Function.ne_iff.1 hv
  have hi : v i ≠ 0 := hi0
  let m : H → ℂ := fun g => (ρ g *ᵥ v) i / v i
  have hm : ∀ g, ρ g *ᵥ v = m g • v := fun g => by
    obtain ⟨μ, hμ⟩ := h g
    have : m g = μ := by
      simp only [m, hμ, Pi.smul_apply, smul_eq_mul]; exact mul_div_cancel_right₀ μ hi
    rw [this, hμ]
  have hm1 : ∀ g, ρ g = 1 → m g = 1 := fun g hg => by
    simp only [m, hg, Matrix.one_mulVec]; exact div_self hi
  have mul : ∀ g g', m (g * g') = m g * m g' := fun g g' => by
    have e : ρ (g * g') *ᵥ v = (m g * m g') • v := by
      rw [map_mul, ← Matrix.mulVec_mulVec, hm g', Matrix.mulVec_smul, hm g, smul_smul, mul_comm]
    have e2 := congrFun ((hm (g * g')).symm.trans e) i
    simp only [Pi.smul_apply, smul_eq_mul] at e2
    exact mul_right_cancel₀ hi e2
  let ψ : H →* Matrix (Fin 1) (Fin 1) ℂ :=
    { toFun := fun g => Matrix.of fun _ _ => m g
      map_one' := by
        ext a b; have := Subsingleton.elim a b; subst this; simp [hm1 1 (map_one ρ)]
      map_mul' := fun g g' => by
        ext a b
        simp [Matrix.mul_apply, mul] }
  exact ⟨ψ, fun g => hm g, fun g hg => by
    ext a b; have := Subsingleton.elim a b; subst this; simp [ψ, hm1 g hg]⟩

theorem N_zero {x : LocalCorrespondence.LF} {n : ℕ} (V : LocalCorrespondence.WD x n) (hirr : V.Irr) : V.N = 0 := by
  have q0 : (x.q : ℂ) ≠ 0 := by
    have : 1 < x.q := NumberField.HeightOneSpectrum.one_lt_absNorm x.v
    exact_mod_cast (by omega : x.q ≠ 0)
  have st : ∀ w, ∀ a ∈ LinearMap.ker V.N.mulVecLin, V.ρ w *ᵥ a ∈ LinearMap.ker V.N.mulVecLin := by
    intro w a ha
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at ha ⊢
    have r := V.rel w
    have c0 : LocalCorrespondence.LF.nrm 1 w ≠ 0 := by
      unfold LocalCorrespondence.LF.nrm; rw [Ne, Complex.cpow_eq_zero_iff]; tauto
    have e : V.ρ w *ᵥ (V.N *ᵥ a) = LocalCorrespondence.LF.nrm 1 w • (V.N *ᵥ (V.ρ w *ᵥ a)) := by
      rw [Matrix.mulVec_mulVec, r, Matrix.smul_mulVec, Matrix.mulVec_mulVec]
    rw [ha, Matrix.mulVec_zero] at e
    exact ((smul_eq_zero.1 e.symm).resolve_left c0)
  rcases hirr.2 _ st with h | h
  · exfalso
    have inj : Function.Injective V.N.mulVecLin := LinearMap.ker_eq_bot.1 h
    obtain ⟨k, hk⟩ := V.nil
    have key : ∀ k : ℕ, ∀ a : Fin n → ℂ, (V.N ^ k) *ᵥ a = 0 → a = 0 := by
      intro k
      induction k with
      | zero => intro a h; simpa using h
      | succ k ih =>
        intro a h
        rw [pow_succ, ← Matrix.mulVec_mulVec] at h
        have h2 := ih _ h
        exact inj (by rw [Matrix.mulVecLin_apply, h2, map_zero])
    have hs := key k (Pi.single ⟨0, hirr.1⟩ 1) (by rw [hk, Matrix.zero_mulVec])
    exact one_ne_zero (congrFun hs ⟨0, hirr.1⟩ |>.symm.trans (by simp) |>.symm)
  · refine Matrix.ext fun i j => ?_
    have hmem : (Pi.single j 1 : Fin n → ℂ) ∈ LinearMap.ker V.N.mulVecLin := by rw [h]; exact Submodule.mem_top
    have := congrFun (LinearMap.mem_ker.1 hmem) i
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using this

end ArtinGaloisProofs.a5_e2d
