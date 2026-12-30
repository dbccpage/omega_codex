import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalTypes.CommutingActions
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.SystemOfLevels
set_option autoImplicit false
open scoped Matrix Classical DefiniteUnitaryGroup UnitaryBaseChange
open NumberField

noncomputable section
namespace ArtinGaloisProofs.TypeAtPrimesAbove
section
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {B : Type} [DivisionRing B] [Algebra E B] [StarRing B]
  [StarModule E B] [FiniteDimensional E B] {N : ℕ} {C : AutomorphyLiftingStatement.AdConj E} {S : Finset (AutomorphyLiftingStatement.Pl E)}
  {A : UnitaryTraceComparison.Arch N (E := E) B} {F : DefiniteUnitaryGroup.Frame N B C S}

theorem conj_case (hU : UnitaryLift.Unr E) (hO : Odd N) (h1 : 1 < N) (hD : DefiniteUnitaryGroup.Datum B N C S) (FF : DefiniteUnitaryGroup.FrameFacts F)
    (l : UnitaryBaseChange.HighestWeightDatum A) {π₀ π : Submodule ℂ (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)} (h0 : UnitaryBaseChange.ConstA l π₀) (hπ : UnitaryBaseChange.ConstA l π)
    {w : AutomorphyLiftingStatement.Pl E} (hw : w ∈ S) {σ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin N) w)} (hsc : AutomorphicRepresentationsGL.SC σ)
    {d : ℕ} {r : (DefiniteUnitaryGroup.LocalAlgebraAt B w)ˣ →* WeilDeligneTheory.Mat d ℂ} (hr : SimpleTraceFormula.IsIrreducibleSmoothDivisionRep r) (hJL : SimpleTraceFormula.JLs (v := w) (fun g => (r g).trace) σ)
    (j₀ : (Fin d → ℂ) →ₗ[ℂ] (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)) (h00 : j₀ ≠ 0) (h0π : ∀ y, j₀ y ∈ π₀)
    (h0e : ∀ g ∈ DefiniteUnitaryGroup.LocalUnitarySubgroup₂ B C w, ∀ y, j₀ (r (DefiniteUnitaryGroup.prG C w g) *ᵥ y) = DefiniteUnitaryGroup.act UnitaryBaseChange.t1 g (j₀ y))
    {d' : ℕ} {r' : (DefiniteUnitaryGroup.LocalAlgebraAt B (AutomorphyLiftingStatement.conjPlace E w))ˣ →* WeilDeligneTheory.Mat d' ℂ} (hr' : SimpleTraceFormula.IsIrreducibleSmoothDivisionRep r')
    (j₁ : (Fin d' → ℂ) →ₗ[ℂ] (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)) (h10 : j₁ ≠ 0) (h1π : ∀ y, j₁ y ∈ π₀)
    (h1e : ∀ g ∈ DefiniteUnitaryGroup.LocalUnitarySubgroup₂ B C (AutomorphyLiftingStatement.conjPlace E w), ∀ y,
      j₁ (r' (DefiniteUnitaryGroup.prG C (AutomorphyLiftingStatement.conjPlace E w) g) *ᵥ y) = DefiniteUnitaryGroup.act UnitaryBaseChange.t1 g (j₁ y))
    (j₂ : (Fin d' → ℂ) →ₗ[ℂ] (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)) (h20 : j₂ ≠ 0) (h2π : ∀ y, j₂ y ∈ π)
    (h2e : ∀ g ∈ (F.K ⊓ DefiniteUnitaryGroup.LocalUnitarySubgroup₂ B C w : Subgroup (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C)), ∀ y,
      j₂ (r' (DefiniteUnitaryGroup.prG C (AutomorphyLiftingStatement.conjPlace E w) g) *ᵥ y) = DefiniteUnitaryGroup.act UnitaryBaseChange.t1 g (j₂ y)) :
    ∃ σ' : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin N) w), UnitaryBaseChange.LocalJacquetLanglandsComponent π w σ' ∧ DefiniteUnitaryGroup.IsUnramifiedTwist σ' σ := by
  have nf : DefiniteUnitaryGroup.ReducedNormProperties N E B := DefiniteUnitaryGroup.reducedNormStatement_holds N E B (by omega) hD.central hD.dim
  let act1 : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ) →ₗ[ℂ] (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ) := fun g => DefiniteUnitaryGroup.act UnitaryBaseChange.t1 g
  have hsp := hD.spl w hw
  let G₀ : Subgroup (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C) := F.K ⊓ DefiniteUnitaryGroup.LocalUnitarySubgroup₂ B C w
  have hG : ∀ k : G₀, (k : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C) ∈ DefiniteUnitaryGroup.LocalUnitarySubgroup₂ B C (AutomorphyLiftingStatement.conjPlace E w) := fun k => by rw [localGroup_conjugatePlace]; exact k.2.2
  let ρ : G₀ →* Matrix (Fin d') (Fin d') ℂ := r'.comp ((DefiniteUnitaryGroup.prG C (AutomorphyLiftingStatement.conjPlace E w)).comp G₀.subtype)
  have hρ : (Set.range ρ).Finite := by
    have := AutomorphicTensorProduct.fin_image (F := F) FF hr'
    rw [localGroup_conjugatePlace] at this
    exact this
  have hc' : AutomorphyLiftingStatement.conjPlace E (AutomorphyLiftingStatement.conjPlace E w) ≠ AutomorphyLiftingStatement.conjPlace E w := by rw [AutomorphyLiftingStatement.cPl_cPl]; exact hsp.1.symm
  have hinj₁ := j_inj FF hc' hr'.2 act1 j₁ h10 h1e
  obtain ⟨d'', ρ', ιm, hd, hi1, hi2, hιe⟩ := inj_fix ρ hρ (fun k => act1 k.1) j₁ j₂
    hinj₁ h20 (fun k y => h2e k.1 k.2 y)
  obtain ⟨ι, -, hιr, hι, -⟩ := FF.iota w hsp.1
  obtain ⟨t, ht⟩ := AutomorphicTensorProduct.exists_fin FF ι hι hιr l h0 r j₀ h00 h0π h0e (j₁ ∘ₗ ιm) (fun y => h1π _)
  obtain ⟨u, hu0, hur, hue⟩ := AutomorphicTensorProduct.s4core (r.comp ((DefiniteUnitaryGroup.prG C w).comp G₀.subtype)) (AutomorphicTensorProduct.fin_image FF hr) ρ'
    (fun k : G₀ => act1 k.1) (fun i : t => act1 (TameTaylorWilesSystems.UnitaryFormsExistence.hmH FF ι hι hιr i.1))
    (fun i k x => hcomm FF ι hι hιr i.1 k.2.2 x) j₀ (fun k y => h0e _ k.2.2 y) (j₁ ∘ₗ ιm) (j₂ ∘ₗ ιm) hi1 hi2 hd
    (fun k y => by
      simp only [LinearMap.comp_apply]
      rw [hιe]; exact h1e _ (hG k) _)
    (fun k y => by
      simp only [LinearMap.comp_apply]
      rw [hιe]; exact h2e _ k.2 _) ht
  refine TameTaylorWilesSystems.soft4'' E B N C S A hU hO h1 hD l π hπ w hw σ hsc d r hr hJL u hu0 (fun y => ?_) fun g hg y => ?_
  · obtain ⟨z, hz⟩ := hur y
    rw [← hz]; exact h2π _
  · exact hue ⟨g, (AutomorphicTensorProduct.mem_KD_iff_mem_inf FF nf hw _).1 hg⟩ y

end
end ArtinGaloisProofs.TypeAtPrimesAbove
