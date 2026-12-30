import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CentralCharacter.InfinitesimalCharacterTrace
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspFormSpan.SphericalCuspidal
set_option autoImplicit false
noncomputable section
open NumberField Matrix
namespace ArtinGaloisProofs.twNorm

variable {n : ℕ}

theorem trace_dE' {𝕜 : Type} [RCLike 𝕜] {H : Type} [Group H] (hn : 0 < n) (j : GL (Fin n) 𝕜 →* H)
    {ψ : H → ℂ} {l : Multiset ℂ} (hI : RamanujanSelberg.InfAt j ψ l) (g : H) :
    ∑ b, RamanujanSelberg.elementaryLieDerivative (MonoidHom.id (GL (Fin n) 𝕜)) b b (fun h => ψ (g * j h)) 1 = l.sum * ψ g := by
  obtain ⟨W, E, θ, hW, hE, -, hcap, -, -⟩ := RamanujanSelberg.capCalc 𝕜 n
  have hs : AutomorphicRepresentationsGL.SmoothG fun h => ψ (g * j h) := RamanujanSelberg.CapelliAlongHomomorphism.smooth_translate_of_smoothAt hI.2.1 g
  let fW : W := ⟨fun h => ψ (g * j h), (hW _).2 hs⟩
  let T : Module.End ℂ W →ₗ[ℂ] ℂ :=
    { toFun := fun a => (a fW).1 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hT1 : T 1 = ψ g := by
    show ψ (g * j 1) = ψ g
    rw [map_one, mul_one]
  have key := ArtinGaloisProofs.CentralCharacterComplexPlace.trace_eq_sum_of_capelliDet E hn T l hI.1 (fun u => by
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

theorem exp_smul_one_eq_scalar {𝕜 : Type} [RCLike 𝕜] (c : 𝕜) (t : ℝ) :
    AutomorphicRepresentationsGL.matrixExpGL (c • (1 : Matrix (Fin n) (Fin n) 𝕜)) t = RamanujanSelberg.blockScalarDiagonal n (CyclicBaseChange.CentralCharacterForm.eu ((t : 𝕜) * c)) := by
  refine Units.ext ?_
  rw [AutomorphicRepresentationsGL.Loc.expG_val, CyclicBaseChange.CentralCharacterForm.scalarGL_val₂]
  have : ∀ s : 𝕜, (s • (c • (1 : Matrix (Fin n) (Fin n) 𝕜))) = diagonal (fun _ => s * c) := by
    intro s
    ext a b
    by_cases h : a = b <;> simp [h]
  rw [this, Matrix.exp_diagonal]
  ext a b
  by_cases h : a = b
  · subst h
    simp [Pi.exp_def, CyclicBaseChange.CentralCharacterForm.val_expUnit]
  · simp [h]

theorem sum_single' {𝕜 : Type} [RCLike 𝕜] {f : GL (Fin n) 𝕜 → ℂ} (hf : AutomorphicRepresentationsGL.SmoothG f) (x : 𝕜) :
    ∑ b, RamanujanSelberg.lie (MonoidHom.id (GL (Fin n) 𝕜)) (single b b x) f 1 =
      RamanujanSelberg.lie (MonoidHom.id (GL (Fin n) 𝕜)) (x • (1 : Matrix (Fin n) (Fin n) 𝕜)) f 1 := by
  have e1 : ∀ X, RamanujanSelberg.lie (MonoidHom.id (GL (Fin n) 𝕜)) X f 1 = AutomorphicRepresentationsGL.Loc.lX hf X 1 := fun X => rfl
  simp only [e1]
  rw [← Finset.sum_apply, ← map_sum]
  have : ∑ b, single b b x = x • (1 : Matrix (Fin n) (Fin n) 𝕜) := by
    rw [← Matrix.sum_single_one, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [this]

end ArtinGaloisProofs.twNorm
