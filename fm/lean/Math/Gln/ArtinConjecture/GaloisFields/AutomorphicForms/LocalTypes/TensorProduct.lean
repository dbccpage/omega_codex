import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalTypes.ConjugatePlace
set_option autoImplicit false
open scoped Matrix Classical DefiniteUnitaryGroup UnitaryBaseChange
open NumberField

noncomputable section
namespace ArtinGaloisProofs.TypeAtPrimesAbove
section
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {B : Type} [DivisionRing B] [Algebra E B] [StarRing B]
  [StarModule E B] [FiniteDimensional E B] {N : ℕ} {C : AutomorphyLiftingStatement.AdConj E} {S : Finset (AutomorphyLiftingStatement.Pl E)}
  {A : UnitaryTraceComparison.Arch N (E := E) B} {F : DefiniteUnitaryGroup.Frame N B C S}

theorem last (hU : UnitaryLift.Unr E) (hO : Odd N) (h1 : 1 < N) (hD : DefiniteUnitaryGroup.Datum B N C S) (FF : DefiniteUnitaryGroup.FrameFacts F)
    (l : UnitaryBaseChange.HighestWeightDatum A) {π₀ : Submodule ℂ (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)} (h0 : UnitaryBaseChange.ConstA l π₀)
    {σ₀ : ∀ w : AutomorphyLiftingStatement.Pl E, AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin N) w)} (hsc : ∀ w ∈ S, AutomorphicRepresentationsGL.SC (σ₀ w))
    {Q : Finset (AutomorphyLiftingStatement.Pl E)} (hQS : Q ⊆ S) (hQ2 : ∀ w ∈ Q, AutomorphyLiftingStatement.conjPlace E w ∉ Q)
    (hQ3 : ∀ w ∈ S, w ∉ Q → AutomorphyLiftingStatement.conjPlace E w ∈ Q)
    (dd : AutomorphyLiftingStatement.Pl E → ℕ) (rr : ∀ w, (DefiniteUnitaryGroup.LocalAlgebraAt B w)ˣ →* WeilDeligneTheory.Mat (dd w) ℂ)
    (hrr : ∀ w ∈ S, SimpleTraceFormula.IsIrreducibleSmoothDivisionRep (rr w) ∧ SimpleTraceFormula.JLs (v := w) (fun g => (rr w g).trace) (σ₀ w))
    (jj : ∀ w, (Fin (dd w) → ℂ) →ₗ[ℂ] (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ))
    (hjj : ∀ w ∈ S, jj w ≠ 0 ∧ (∀ y, jj w y ∈ π₀) ∧
      ∀ g ∈ DefiniteUnitaryGroup.LocalUnitarySubgroup₂ B C w, ∀ y, jj w (rr w (DefiniteUnitaryGroup.prG C w g) *ᵥ y) = DefiniteUnitaryGroup.act UnitaryBaseChange.t1 g (jj w y))
    {π : Submodule ℂ (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)} (hπ : UnitaryBaseChange.ConstA l π)
    (ψ : ((∀ t : Q, Fin (dd t.1)) → ℂ) →ₗ[ℂ] (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)) (hψ0 : ψ ≠ 0) (hψπ : ∀ x, ψ x ∈ π)
    (hψK : ∀ u ∈ F.K, (∀ w ∉ S, DefiniteUnitaryGroup.prG C w u = 1) → ∀ x, DefiniteUnitaryGroup.act UnitaryBaseChange.t1 u (ψ x) =
      ψ (TameTaylorWilesSystems.UnitaryDatumConstruction₂.ρ0 C (fun t : Q => t.1) (fun t => dd t.1) (fun t => rr t.1) u *ᵥ x))
    {w : AutomorphyLiftingStatement.Pl E} (hw : w ∈ S) : ∃ σ' : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin N) w), UnitaryBaseChange.LocalJacquetLanglandsComponent π w σ' ∧ DefiniteUnitaryGroup.IsUnramifiedTwist σ' (σ₀ w) := by
  have nf : DefiniteUnitaryGroup.ReducedNormProperties N E B := DefiniteUnitaryGroup.reducedNormStatement_holds N E B (by omega) hD.central hD.dim
  have hsl : ∀ t : Q, ∃ js : (Fin (dd t.1) → ℂ) →ₗ[ℂ] (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ), js ≠ 0 ∧ (∀ y, js y ∈ π) ∧
      ∀ g ∈ (F.K ⊓ DefiniteUnitaryGroup.LocalUnitarySubgroup₂ B C t.1 : Subgroup (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C)), ∀ y,
        js (rr t.1 (DefiniteUnitaryGroup.prG C t.1 g) *ᵥ y) = DefiniteUnitaryGroup.act UnitaryBaseChange.t1 g (js y) := by
    intro t
    obtain ⟨js, js0, jsr, jse⟩ := slice (dd := fun t : Q => dd t.1) ψ hψ0 t
    refine ⟨js, js0, fun y => ?_, fun g hg y => ?_⟩
    · obtain ⟨x, hx⟩ := jsr y
      rw [← hx]; exact hψπ x
    · have hS := hD.spl t.1 (hQS t.2)
      refine jse (DefiniteUnitaryGroup.act UnitaryBaseChange.t1 g) (fun s => rr s.1 (DefiniteUnitaryGroup.prG C s.1 g)) (fun s hs => ?_) (fun x => ?_) y
      · have e1 : s.1 ≠ t.1 := fun h => hs (Subtype.ext h)
        have e2 : s.1 ≠ AutomorphyLiftingStatement.conjPlace E t.1 := fun h => hQ2 t.1 t.2 (by rw [← h]; exact s.2)
        show rr s.1 (DefiniteUnitaryGroup.prG C s.1 g) = 1
        rw [DefiniteUnitaryGroup.mem_Gv'.1 hg.2 s.1 e1 e2, map_one]
      · refine hψK g hg.1 (fun w' hw' => DefiniteUnitaryGroup.mem_Gv'.1 hg.2 w' (fun h => hw' (by rw [h]; exact hQS t.2))
          (fun h => hw' (by rw [h]; exact hS.2))) x
  by_cases hwQ : w ∈ Q
  · obtain ⟨js, js0, jsπ, jse⟩ := hsl ⟨w, hwQ⟩
    exact TameTaylorWilesSystems.soft4'' E B N C S A hU hO h1 hD l π hπ w hw (σ₀ w) (hsc w hw) (dd w) (rr w) (hrr w hw).1
      (hrr w hw).2 js js0 jsπ fun g hg y => jse g ((AutomorphicTensorProduct.mem_KD_iff_mem_inf FF nf hw g).1 hg) y
  · have hc := hQ3 w hw hwQ
    have hcS := hQS hc
    obtain ⟨js, js0, jsπ, jse⟩ := hsl ⟨AutomorphyLiftingStatement.conjPlace E w, hc⟩
    exact conj_case hU hO h1 hD FF l h0 hπ hw (hsc w hw) (hrr w hw).1 (hrr w hw).2 (jj w) (hjj w hw).1
      (hjj w hw).2.1 (hjj w hw).2.2 (hrr _ hcS).1 (jj _) (hjj _ hcS).1 (hjj _ hcS).2.1 (hjj _ hcS).2.2
      js js0 jsπ (fun g hg y => jse g (by rw [localGroup_conjugatePlace]; exact hg) y)

end
end ArtinGaloisProofs.TypeAtPrimesAbove
