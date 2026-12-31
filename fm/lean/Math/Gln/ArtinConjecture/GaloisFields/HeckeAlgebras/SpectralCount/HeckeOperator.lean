import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralCount.NormalizedEigenvalues
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange
open DefiniteUnitaryGroup (FiniteAdelicUnitaryGroup₄ LocalUnitarySubgroup₂ prG Datum Frame Hyp Comp HasNonzeroFixedVector act IsUnramifiedTwist splitPlaceProjection)
open AutomorphicRepresentationsGL (Cusp)
open UnitaryTraceFormula (PrincipalCongruenceSubgroup₆)
open AutomorphyLiftingStatement (Ql conjPlace)
open LocalLiftingRing (Cf OE)
open ArtinGalois.UnitaryFormCount ArtinGalois.DC
noncomputable section
namespace ArtinGaloisProofs.B3spec

section loc
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AutomorphyLiftingStatement.AdConj k} {S : Finset (Pl k)}
  {A : UnitaryTraceComparison.Arch N (E := k) B}

theorem prG_eq_one_of_mem_Gv {w : Pl k} {u : FiniteAdelicUnitaryGroup₄ B C} (hu : u ∈ LocalUnitarySubgroup₂ B C w) (x : Pl k) (h1 : x ≠ w) (h2 : x ≠ conjPlace k w) :
    prG C x u = 1 := by
  simp only [DefiniteUnitaryGroup.LocalUnitarySubgroup₂, Subgroup.mem_iInf, MonoidHom.mem_ker] at hu
  exact hu x ⟨h1, h2⟩

theorem act_homU_apply_eq_of_mem_inf (F : Frame N B C S) (l : HighestWeightDatum A) {d : ℕ} (Λ : FiniteAdelicUnitaryGroup₄ B C →* WeilDeligneTheory.Mat d ℂ) {w₁ : Pl k} (h₁ : w₁ ∉ S)
    (m : ℕ) (θ : GLv (Fin N) w₁ → ℂ) (π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)) (hθ1 : θ 1 = 1)
    (hΛ : ∀ g, (∀ w ∈ S, prG C w g = 1) → Λ g = 1) (hspl : ∀ w ∈ S, conjPlace k w ≠ w ∧ conjPlace k w ∈ S)
    {φ : (Fin d → ℂ) →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)} (hφ : φ ∈ LevelEquivariantHom F l Λ h₁ m θ π)
    {w : Pl k} (hw : w ∉ S) (hw1 : w₁ ≠ w) (hw2 : w₁ ≠ conjPlace k w) {u : FiniteAdelicUnitaryGroup₄ B C} (hu : u ∈ F.K ⊓ LocalUnitarySubgroup₂ B C w)
    (v : Fin d → ℂ) : act t1 u (φ v) = φ v := by
  have hp1 : prG C w₁ u = 1 := prG_eq_one_of_mem_Gv hu.2 w₁ hw1 hw2
  have hiw : splitPlaceProjection C (F.ψ w₁ h₁) u = 1 := by simp [DefiniteUnitaryGroup.splitPlaceProjection, hp1]
  have hL : Λ u = 1 := hΛ u (fun x hx => prG_eq_one_of_mem_Gv hu.2 x (fun e => hw (e ▸ hx)) (fun e => by
    have := (hspl x hx).2
    rw [e, AutomorphyLiftingStatement.cPl_cPl] at this
    exact hw this))
  have := hφ.2 u hu.1 (by rw [hiw]; exact one_mem _) v
  rw [this, hiw, hθ1, hL, Matrix.one_mulVec, one_smul]

theorem ne_zero_app {d : ℕ} {X : Type} [AddCommGroup X] [Module ℂ X] {φ : (Fin d → ℂ) →ₗ[ℂ] X} (h : φ ≠ 0) :
    ∃ v, φ v ≠ 0 := by
  by_contra hc
  apply h
  refine LinearMap.ext fun v => ?_
  by_contra hv
  exact hc ⟨v, hv⟩

def HeckeOperatorLinearMap (F : Frame N B C S) (w₀ : Pl k) (b : Pl k × ℕ) {V X : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup X] [Module ℂ X] : (V →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → X)) →ₗ[ℂ] (V → (FiniteAdelicUnitaryGroup₄ B C → X)) where
  toFun φ := ArtinGalois.DC.Top F w₀ b φ
  map_add' φ ψ := by
    funext v x
    unfold ArtinGalois.DC.Top
    split_ifs with h <;> simp [ArtinGalois.DC.LocalHeckeSum, Finset.sum_add_distrib]
  map_smul' c φ := by
    funext v x
    unfold ArtinGalois.DC.Top
    split_ifs with h <;> simp [ArtinGalois.DC.LocalHeckeSum, Finset.smul_sum]

def CoeFunLinearMap {V Y : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y] : (V →ₗ[ℂ] Y) →ₗ[ℂ] (V → Y) where
  toFun φ := ⇑φ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem EL_injective₂ {V Y : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y] :
    Function.Injective (CoeFunLinearMap (V := V) (Y := Y)) := fun _ _ h => LinearMap.ext (congrFun h)

end loc
end ArtinGaloisProofs.B3spec
