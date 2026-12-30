import Gln.ArtinConjecture.GaloisFields.TraceFormula.KernelUnfolding.Hilbert90
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate Pointwise
noncomputable section
namespace ArtinGaloisProofs.MeanTestUnfolding
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter DworkFamily.St ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding Matrix

section orbk
variable {k : Fld} [NumberField k] [IsCMField k] {N : ℕ}

theorem conjGL_conjGL₂ (γ : GL (Fin N) k) : sgG k N (sgG k N γ) = γ := by
  ext i j; simp [val_conjGL, complexConjHom_involutive_apply]

def dk (k : Fld) [NumberField k] [IsCMField k] (N : ℕ) : kˣ →* GL (Fin N) k where
  toFun w := RamanujanSelberg.blockScalarDiagonal N w
  map_one' := by ext i j; simp [RamanujanSelberg.blockScalarDiagonal, Matrix.one_apply]
  map_mul' a b := by
    ext i j
    simp only [RamanujanSelberg.blockScalarDiagonal, Units.val_mul, Matrix.diagonal_mul_diagonal, Units.val_mk]
    simp [Fin.is_lt]

theorem val_scalarGL_apply (w : kˣ) (i j : Fin N) : (dk k N w).val i j = if i = j then (w : k) else 0 := by
  simp [dk, RamanujanSelberg.blockScalarDiagonal, Matrix.diagonal_apply, Fin.is_lt]

theorem dk_val_eq_scalar (w : kˣ) : (dk k N w).val = scalar (Fin N) (w : k) := by
  ext i j; simp [val_scalarGL_apply, scalar_apply, diagonal_apply]

theorem scalarGL_mul_comm₃ (w : kˣ) (γ : GL (Fin N) k) : dk k N w * γ = γ * dk k N w := by
  ext1
  rw [Units.val_mul, Units.val_mul, dk_val_eq_scalar]
  exact (scalar_commute _ (fun r => Commute.all _ _) _).eq

theorem conjGL_scalarGL (w : kˣ) : sgG k N (dk k N w) = dk k N (Units.map (sg k).toMonoidHom w) := by
  ext i j
  simp only [val_conjGL, Matrix.map_apply, val_scalarGL_apply, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
  split_ifs <;> simp

def InvMulTwistCocycle (γ : GL (Fin N) k) : GL (Fin N) k := γ⁻¹ * sgG k N γ

theorem Ak_mul_sgG_eq_one (γ : GL (Fin N) k) : InvMulTwistCocycle γ * sgG k N (InvMulTwistCocycle γ) = 1 := by
  simp only [InvMulTwistCocycle, map_mul, map_inv, conjGL_conjGL₂]; group

theorem sub0 (hN : N = 0) : Subsingleton (GL (Fin N) k) := by
  subst hN; exact ⟨fun a b => Units.ext (Subsingleton.elim _ _)⟩

theorem norm_one_of (t u : GL (Fin N) k) (z : kˣ) (ht : t = dk k N z * u) (htt : t * sgG k N t = 1)
    (huu : u * sgG k N u = 1) (hN : 0 < N) : (z : k) * sg k z = 1 := by
  have h1 : dk k N z * dk k N (Units.map (sg k).toMonoidHom z) = 1 := by
    have e : t * sgG k N t = dk k N z * dk k N (Units.map (sg k).toMonoidHom z) * (u * sgG k N u) := by
      rw [ht, map_mul, conjGL_scalarGL, mul_assoc, mul_assoc, ← mul_assoc u, ← scalarGL_mul_comm₃ _ u]
      group
    rw [e, huu, mul_one] at htt; exact htt
  have h2 := congrArg (fun x : GL (Fin N) k => x.val ⟨0, hN⟩ ⟨0, hN⟩) h1
  simpa [Units.val_mul, Matrix.mul_apply, val_scalarGL_apply, Finset.sum_ite_eq] using h2

theorem Ak_fixed_mul_dk_mul (a γ : GL (Fin N) k) (w : kˣ) (ha : sgG k N a = a) :
    InvMulTwistCocycle (a * dk k N w * γ) = dk k N (w⁻¹ * Units.map (sg k).toMonoidHom w) * InvMulTwistCocycle γ := by
  have e1 : InvMulTwistCocycle (a * dk k N w * γ) = γ⁻¹ * (dk k N (w⁻¹ * Units.map (sg k).toMonoidHom w) * sgG k N γ) := by
    simp only [InvMulTwistCocycle, map_mul, ha, conjGL_scalarGL, map_inv]; group
  rw [e1, InvMulTwistCocycle, ← mul_assoc, ← scalarGL_mul_comm₃, mul_assoc]

theorem inj_core (γ γ' : GL (Fin N) k) (z : kˣ) (hA : InvMulTwistCocycle γ' = dk k N z * InvMulTwistCocycle γ) :
    ∃ (a : GL (Fin N) k) (w : kˣ), sgG k N a = a ∧ γ' = a * dk k N w * γ := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · have := sub0 (k := k) hN
    exact ⟨1, 1, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have hz : (z : k) * sg k z = 1 := norm_one_of _ _ z hA (Ak_mul_sgG_eq_one γ') (Ak_mul_sgG_eq_one γ) hN
  obtain ⟨w, hw⟩ := hilbert90_units z hz
  have hzw : z = w⁻¹ * Units.map (sg k).toMonoidHom w := Units.ext (by simpa using hw)
  have hA' : InvMulTwistCocycle γ' = InvMulTwistCocycle (dk k N w * γ) := by
    have := Ak_fixed_mul_dk_mul 1 γ w (by simp)
    rw [one_mul] at this
    rw [this, hA, hzw]
  refine ⟨γ' * (dk k N w * γ)⁻¹, w, ?_, by group⟩
  simp only [InvMulTwistCocycle] at hA'
  have e : sgG k N γ' = γ' * (dk k N w * γ)⁻¹ * sgG k N (dk k N w * γ) := by
    calc sgG k N γ' = γ' * (γ'⁻¹ * sgG k N γ') := by group
      _ = _ := by rw [hA']; group
  rw [map_mul, map_inv, e]; group
end orbk
end ArtinGaloisProofs.MeanTestUnfolding
