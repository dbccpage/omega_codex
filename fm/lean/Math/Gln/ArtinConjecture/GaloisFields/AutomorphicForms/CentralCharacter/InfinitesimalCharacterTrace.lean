import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanExtensions.CentralCharacter
import Gln.Functoriality.SmallRank.RealGroups.Capelli.DifferentialOperators
import Gln.Functoriality.SmallRank.RealGroups.Capelli.Transport
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CentralCharacter.CapelliDeterminantTrace
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.CentralCharacterComplexPlace
variable {n : ℕ}

theorem trace_dE_eq_sum_mul_of_capelli {H : Type} [Group H] (hn : 0 < n) (j : GL (Fin n) ℂ →* H) {ψ : H → ℂ} {l : Multiset ℂ}
    (hI : RamanujanSelberg.InfAt j ψ l) (g : H) :
    ∑ b, RamanujanSelberg.elementaryLieDerivative (MonoidHom.id (GL (Fin n) ℂ)) b b (fun h => ψ (g * j h)) 1 = l.sum * ψ g := by
  obtain ⟨W, E, θ, hW, hE, -, hcap, -, -⟩ := RamanujanSelberg.capCalc ℂ n
  have hs : AutomorphicRepresentationsGL.SmoothG fun h => ψ (g * j h) := RamanujanSelberg.CapelliAlongHomomorphism.smooth_translate_of_smoothAt hI.2.1 g
  let fW : W := ⟨fun h => ψ (g * j h), (hW _).2 hs⟩
  let T : Module.End ℂ W →ₗ[ℂ] ℂ :=
    { toFun := fun a => (a fW).1 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hT1 : T 1 = ψ g := by
    show ψ (g * j 1) = ψ g
    rw [map_one, mul_one]
  have key := trace_eq_sum_of_capelliDet E hn T l hI.1 (fun u => by
    rw [hT1]
    show (RamanujanSelberg.capelliColumnDet E u fW).1 1 = _
    rw [hcap u fW]
    show RamanujanSelberg.capelli (MonoidHom.id _) u (fun h => ψ (g * j h)) 1 = _
    rw [RamanujanSelberg.CapelliAlongHomomorphism.cap_R, map_one, mul_one, hI.2.2 u g])
  rw [map_sum, hT1] at key
  rw [← key]
  refine Finset.sum_congr rfl fun b _ => ?_
  show _ = (E b b fW).1 1
  rw [hE]

theorem sum_dE_diagonal_eq_scalar_derivs {f : GL (Fin n) ℂ → ℂ} (hf : AutomorphicRepresentationsGL.SmoothG f) :
    ∑ b, RamanujanSelberg.elementaryLieDerivative (MonoidHom.id (GL (Fin n) ℂ)) b b f 1 =
      (AutomorphicRepresentationsGL.Loc.lD (1 : Matrix (Fin n) (Fin n) ℂ) f 1 - Complex.I * AutomorphicRepresentationsGL.Loc.lD (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) f 1) / 2 := by
  have e1 : ∀ X, RamanujanSelberg.lie (MonoidHom.id (GL (Fin n) ℂ)) X f 1 = AutomorphicRepresentationsGL.Loc.lX hf X 1 := fun X => rfl
  have s1 : ∑ b, AutomorphicRepresentationsGL.Loc.lX hf (single b b (1 : ℂ)) 1 = AutomorphicRepresentationsGL.Loc.lD (1 : Matrix (Fin n) (Fin n) ℂ) f 1 := by
    rw [← Finset.sum_apply, ← map_sum, Matrix.sum_single_one]; rfl
  have s2 : ∑ b, AutomorphicRepresentationsGL.Loc.lX hf (single b b (RCLike.I : ℂ)) 1 = AutomorphicRepresentationsGL.Loc.lD (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) f 1 := by
    rw [← Finset.sum_apply, ← map_sum]
    have : ∑ b, single b b (RCLike.I : ℂ) = Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      rw [← Matrix.sum_single_one, Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Matrix.smul_single, smul_eq_mul, mul_one]; rfl
    rw [this]; rfl
  simp only [RamanujanSelberg.elementaryLieDerivative, Complex.finrank_real_complex]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [e1]
  rw [s1, s2]
  push_cast
  ring

theorem expG_smul_one (c : ℂ) (t : ℝ) :
    AutomorphicRepresentationsGL.matrixExpGL (c • (1 : Matrix (Fin n) (Fin n) ℂ)) t = RamanujanSelberg.blockScalarDiagonal n (CyclicBaseChange.CentralCharacterForm.eu ((t : ℂ) * c)) := by
  refine Units.ext ?_
  rw [AutomorphicRepresentationsGL.Loc.expG_val, CyclicBaseChange.CentralCharacterForm.scalarGL_val₂]
  have : ∀ s : ℂ, (s • (c • (1 : Matrix (Fin n) (Fin n) ℂ))) = diagonal (fun _ => s * c) := by
    intro s
    ext a b
    by_cases h : a = b <;> simp [h]
  rw [this, Matrix.exp_diagonal]
  ext a b
  by_cases h : a = b
  · subst h
    simp [Pi.exp_def, CyclicBaseChange.CentralCharacterForm.val_expUnit]
  · simp [h]

theorem inf_der {F : Type} [Field F] [NumberField F] (hn : 0 < n) {w : NumberField.InfinitePlace F}
    (e : w.Completion ≃+* ℂ) {ψ : RamanujanSelberg.G F n → ℂ} {l : Multiset ℂ} (hI : RamanujanSelberg.InfAt (RamanujanSelberg.infinitePlaceEmbedding w e) ψ l) (hne : ψ ≠ 0)
    (χ : ℂ → ℂ) (hχ : ∀ x g, ψ (g * RamanujanSelberg.infinitePlaceEmbedding w e (RamanujanSelberg.blockScalarDiagonal n (CyclicBaseChange.CentralCharacterForm.eu x))) = χ x * ψ g) :
    ∃ a b : ℂ, HasDerivAt (fun t : ℝ => χ ((t : ℂ) * 1)) a 0 ∧ HasDerivAt (fun t : ℝ => χ ((t : ℂ) * Complex.I)) b 0 ∧
      l.sum = (a - Complex.I * b) / 2 := by
  obtain ⟨g, hg⟩ := Function.ne_iff.1 hne
  have hs : AutomorphicRepresentationsGL.SmoothG fun h => ψ (g * RamanujanSelberg.infinitePlaceEmbedding w e h) := RamanujanSelberg.CapelliAlongHomomorphism.smooth_translate_of_smoothAt hI.2.1 g
  have hd : ∀ c : ℂ, HasDerivAt (fun t : ℝ => χ ((t : ℂ) * c))
      (AutomorphicRepresentationsGL.Loc.lD (c • (1 : Matrix (Fin n) (Fin n) ℂ)) (fun h => ψ (g * RamanujanSelberg.infinitePlaceEmbedding w e h)) 1 / ψ g) 0 := by
    intro c
    have h1 := AutomorphicRepresentationsGL.Loc.hasDerivAt_lD_of_smoothG hs (c • (1 : Matrix (Fin n) (Fin n) ℂ)) 1
    have e1 : (fun t : ℝ => ψ (g * RamanujanSelberg.infinitePlaceEmbedding w e (1 * AutomorphicRepresentationsGL.matrixExpGL (c • (1 : Matrix (Fin n) (Fin n) ℂ)) t))) =
        fun t : ℝ => χ ((t : ℂ) * c) * ψ g := funext fun t => by
      rw [one_mul, expG_smul_one, hχ]
    rw [e1] at h1
    have h2 := h1.div_const (ψ g)
    simp only [mul_div_cancel_right₀ _ hg] at h2
    exact h2
  refine ⟨_, _, hd 1, hd Complex.I, ?_⟩
  have ht := trace_dE_eq_sum_mul_of_capelli hn (RamanujanSelberg.infinitePlaceEmbedding w e) hI g
  rw [sum_dE_diagonal_eq_scalar_derivs hs] at ht
  have : l.sum = ((AutomorphicRepresentationsGL.Loc.lD (1 : Matrix (Fin n) (Fin n) ℂ) (fun h => ψ (g * RamanujanSelberg.infinitePlaceEmbedding w e h)) 1 -
      Complex.I * AutomorphicRepresentationsGL.Loc.lD (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) (fun h => ψ (g * RamanujanSelberg.infinitePlaceEmbedding w e h)) 1) / 2) / ψ g := by
    rw [ht, mul_div_cancel_right₀ _ hg]
  rw [this, one_smul]
  field_simp

end ArtinGaloisProofs.CentralCharacterComplexPlace
