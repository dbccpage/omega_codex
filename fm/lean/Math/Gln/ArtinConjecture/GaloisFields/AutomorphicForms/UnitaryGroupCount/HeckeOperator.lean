import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroupCount.RightEquivariance
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Matrix Classical Kronecker
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange
open DefiniteUnitaryGroup (FiniteAdelicUnitaryGroup₄ LocalUnitarySubgroup₂ prG Datum Frame Hyp Comp HasNonzeroFixedVector act IsUnramifiedTwist splitPlaceProjection)
open UnitaryTraceFormula (PrincipalCongruenceSubgroup₆)
open AutomorphyLiftingStatement (Ql conjPlace)
open LocalLiftingRing (Cf OE)
open ArtinGalois.UnitaryFormCount ArtinGalois.DC
noncomputable section
namespace ArtinGaloisProofs.UnitaryCountDimensionReduction

section ops
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AutomorphyLiftingStatement.AdConj k} {S : Finset (Pl k)}
  {A : UnitaryTraceComparison.Arch N (E := k) B} (F : Frame N B C S) (l : HighestWeightDatum A)

def HeckeOperatorLinear₂ (w₀ : Pl k) (b : Pl k × ℕ) {d : ℕ} (φ : (Fin d → ℂ) →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)) :
    (Fin d → ℂ) →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ) where
  toFun := Top F w₀ b φ
  map_add' v v' := by
    unfold ArtinGalois.DC.Top; split_ifs with hw
    · simp
    · funext x; simp only [ArtinGalois.DC.LocalHeckeSum, map_add, Pi.add_apply, Finset.sum_add_distrib]
  map_smul' c v := by
    unfold ArtinGalois.DC.Top; split_ifs with hw
    · simp
    · funext x; simp only [ArtinGalois.DC.LocalHeckeSum, map_smul, Pi.smul_apply, Finset.smul_sum, RingHom.id_apply]

theorem heckeOperatorLinear_coe (w₀ : Pl k) (b : Pl k × ℕ) {d : ℕ} (φ : (Fin d → ℂ) →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)) :
    ⇑(HeckeOperatorLinear₂ F l w₀ b φ) = Top F w₀ b φ := rfl

def AdelicCosetRepresentatives (w₀ : Pl k) (b : Pl k × ℕ) : Finset (FiniteAdelicUnitaryGroup₄ B C) :=
  if hw : b.1 ∉ S then (rp b.1 (tg (N := N) w₀ b.1 b.2)).image (jw F b.1 hw) else ∅

theorem cS_not (hDat : Datum B N C S) {w : Pl k} (hw : w ∉ S) : conjPlace k w ∉ S := fun h =>
  hw (AutomorphyLiftingStatement.cPl_cPl w ▸ (hDat.spl _ h).2)

theorem type_eq_one_on_adelicCosetRepresentatives (hDat : Datum B N C S) {d : ℕ} (Λ : FiniteAdelicUnitaryGroup₄ B C →* WeilDeligneTheory.Mat d ℂ)
    (hΛ1 : ∀ g, (∀ w ∈ S, prG C w g = 1) → Λ g = 1) (w₀ : Pl k) (b : Pl k × ℕ) (hw : b.1 ∉ S)
    (hd2 : ∀ x, jw F b.1 hw x ∈ LocalUnitarySubgroup₂ B C b.1) : ∀ g ∈ AdelicCosetRepresentatives F w₀ b, Λ g = 1 := by
  intro g hg
  unfold AdelicCosetRepresentatives at hg; rw [dif_pos hw] at hg
  obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hg
  refine hΛ1 _ fun w' hw' => DefiniteUnitaryGroup.mem_Gv'.1 (hd2 c) w' (fun e => hw (e ▸ hw')) (fun e => cS_not hDat hw (e ▸ hw'))

theorem top_sum (w₀ : Pl k) (b : Pl k × ℕ) (hw : b.1 ∉ S)
    (hd1 : ∀ x, splitPlaceProjection C (F.ψ b.1 hw) (jw F b.1 hw x) = x) {d : ℕ} (φ : (Fin d → ℂ) →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)) :
    Top F w₀ b φ = fun v x => ∑ g ∈ AdelicCosetRepresentatives F w₀ b, φ v (x * g) := by
  funext v x
  unfold ArtinGalois.DC.Top AdelicCosetRepresentatives ArtinGalois.DC.LocalHeckeSum; rw [dif_pos hw, dif_pos hw]
  rw [Finset.sum_image]
  intro a _ a' _ h
  rw [← hd1 a, ← hd1 a', h]
end ops

end ArtinGaloisProofs.UnitaryCountDimensionReduction
