import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroupCount.HeckeOperator
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange
open DefiniteUnitaryGroup (FiniteAdelicUnitaryGroup₄ LocalUnitarySubgroup₂ prG Datum Frame Hyp Comp HasNonzeroFixedVector act IsUnramifiedTwist splitPlaceProjection)
open UnitaryTraceFormula (PrincipalCongruenceSubgroup₆)
open AutomorphyLiftingStatement (Ql conjPlace)
open ArtinGalois.UnitaryFormCount ArtinGalois.DC
noncomputable section
namespace ArtinGaloisProofs.UnitaryCountDimensionReduction

section eig
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AutomorphyLiftingStatement.AdConj k} {S : Finset (Pl k)}

theorem isReps_rp (w : Pl k) (g : GLv (Fin N) w) : DefiniteUnitaryGroup.IsReps (SymplecticTransfer.IntegralGLSubgroup w (Fin N)) g (rp w g) := by
  have h : ∃ J, DefiniteUnitaryGroup.IsReps (SymplecticTransfer.IntegralGLSubgroup w (Fin N)) g J := reps_ex (isCompact_integralSubgroup w N) (isOpen_integralSubgroup w N) g
  unfold rp; rw [dif_pos h]; exact h.choose_spec

theorem localProjection_eq_one_of_ne {w w₁ : Pl k} (ψ : DefiniteUnitaryGroup.Spl B N w₁) {u : FiniteAdelicUnitaryGroup₄ B C} (hu : u ∈ LocalUnitarySubgroup₂ B C w) (h1 : w₁ ≠ w)
    (h2 : w₁ ≠ conjPlace k w) : splitPlaceProjection C ψ u = 1 := by
  have : prG C w₁ u = 1 := DefiniteUnitaryGroup.mem_Gv'.1 hu w₁ h1 h2
  simp [DefiniteUnitaryGroup.splitPlaceProjection, this]

variable {A : UnitaryTraceComparison.Arch N (E := k) B} (F : Frame N B C S) (l : HighestWeightDatum A)

theorem hom_fixed (hDat : Datum B N C S) {w₁ : Pl k} (h₁ : w₁ ∉ S) {d : ℕ} (Λ : FiniteAdelicUnitaryGroup₄ B C →* WeilDeligneTheory.Mat d ℂ)
    (hΛ1 : ∀ g, (∀ w ∈ S, prG C w g = 1) → Λ g = 1) (n : ℕ) (θ' : GLv (Fin N) w₁ → ℂ) (hθ1 : θ' 1 = 1)
    (π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)) (ψ : (Fin d → ℂ) →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ))
    (hψ : ψ ∈ LevelEquivariantHom F l Λ h₁ n θ' π) {w : Pl k} (hw : w ∉ S) (hw1 : w ≠ w₁) (hw2 : w ≠ conjPlace k w₁) (v : Fin d → ℂ) :
    ∀ u ∈ F.K ⊓ LocalUnitarySubgroup₂ B C w, act t1 u (ψ v) = ψ v := by
  intro u hu
  have hi : splitPlaceProjection C (F.ψ w₁ h₁) u = 1 := localProjection_eq_one_of_ne _ hu.2 (Ne.symm hw1) (fun e => hw2 (by rw [e, AutomorphyLiftingStatement.cPl_cPl]))
  have hΛ : Λ u = 1 := hΛ1 u fun w' hw' => DefiniteUnitaryGroup.mem_Gv'.1 hu.2 w' (fun e => hw (e ▸ hw'))
    (fun e => cS_not hDat hw (e ▸ hw'))
  have := hψ.2 u hu.1 (by rw [hi]; exact (PrincipalCongruenceSubgroup₆ w₁ N n).one_mem) v
  rw [this, hi, hθ1, one_smul, hΛ, Matrix.one_mulVec]

theorem hom_eig (hH : HeckeP) (hU : UnitaryLift.Unr k) (hO : Odd N) (h1 : 1 < N) (hDat : Datum B N C S)
    (hHyp : ∀ w, conjPlace k w = w → Hyp B N C w (F.K ⊓ LocalUnitarySubgroup₂ B C w)) {w₁ : Pl k} (h₁ : w₁ ∉ S) {d : ℕ}
    (Λ : FiniteAdelicUnitaryGroup₄ B C →* WeilDeligneTheory.Mat d ℂ) (hΛ1 : ∀ g, (∀ w ∈ S, prG C w g = 1) → Λ g = 1) (p : ℕ) (w₀ : Pl k)
    (n : ℕ) (θ' : GLv (Fin N) w₁ → ℂ) (hθ1 : θ' 1 = 1) (π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)) (hπ : ConstA l π)
    (ψ : (Fin d → ℂ) →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)) (hψ : ψ ∈ LevelEquivariantHom F l Λ h₁ n θ' π) (bb : Pl k × ℕ)
    (hb : IsAdmissibleHeckeIndex (N := N) (S := S) p w₀ w₁ bb) (σ : Rp (GLv (Fin N) bb.1)) (hσ : Comp t1 π (F.ψ bb.1 hb.1) σ) :
    Top F w₀ bb ψ = fun v => (if bb.1 = w₀ then UnitaryTraceFormula.ev bb.1 N bb.2 ((AutomorphicTensorProduct.sat σ).map (·⁻¹))
      else UnitaryTraceFormula.ev bb.1 N bb.2 (AutomorphicTensorProduct.sat σ)) • ψ v := by
  have hbS := hb.1
  have hbs := hb.2.1
  have hb1 := hb.2.2.1
  have hb2 := hb.2.2.2.1
  have hbN := hb.2.2.2.2.1
  have hfix := hom_fixed F l hDat h₁ Λ hΛ1 n θ' hθ1 π ψ hψ hbS hb1 hb2
  by_cases hψ0 : ψ = 0
  · subst hψ0; funext v; unfold ArtinGalois.DC.Top; rw [dif_pos hbS]; funext x; simp [ArtinGalois.DC.LocalHeckeSum]
  obtain ⟨v₀, hv₀⟩ : ∃ v, ψ v ≠ 0 := by
    by_contra hc; push_neg at hc; exact hψ0 (LinearMap.ext hc)
  obtain ⟨-, hall⟩ := hH k B N C S A F l hU hO h1 hDat hHyp π hπ bb.1 hbS hbs
  obtain ⟨-, -, heig⟩ := hall σ hσ ⟨ψ v₀, hψ.1 v₀, hv₀, hfix v₀⟩
  funext v
  unfold ArtinGalois.DC.Top; rw [dif_pos hbS]
  have hr := isReps_rp bb.1 (tg (N := N) w₀ bb.1 bb.2)
  by_cases h0 : bb.1 = w₀
  · rw [if_pos h0]
    have : tg (N := N) w₀ bb.1 bb.2 = (UnitaryTraceFormula.tk bb.1 N bb.2)⁻¹ := by unfold tg; rw [if_pos h0]
    rw [this] at hr
    rw [show tg (N := N) w₀ bb.1 bb.2 = (UnitaryTraceFormula.tk bb.1 N bb.2)⁻¹ from this]
    exact ((heig (ψ v) (hψ.1 v) (hfix v) bb.2 hbN _).2 hr)
  · rw [if_neg h0]
    have : tg (N := N) w₀ bb.1 bb.2 = UnitaryTraceFormula.tk bb.1 N bb.2 := by unfold tg; rw [if_neg h0]
    rw [this] at hr
    rw [show tg (N := N) w₀ bb.1 bb.2 = UnitaryTraceFormula.tk bb.1 N bb.2 from this]
    exact ((heig (ψ v) (hψ.1 v) (hfix v) bb.2 hbN _).1 hr)
end eig

end ArtinGaloisProofs.UnitaryCountDimensionReduction
