import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.DescentSteps

noncomputable section
namespace ProPGrothendieck.CurveTowers.A
open Filter IntermediateField Module
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime] {K κ Ω Q E : Type} [Field K] [Field κ] [Algebra K κ] [Field Ω] [Algebra (Qb p) Ω] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group E] [TopologicalSpace E] {M : IntermediateField (Qb p) Ω}
  (𝓘 : Set (Set Q)) (h : Ge M →* Q) (j : Q →* E) (π : E →* (κ ≃ₐ[K] κ))
variable (p) in
def CompletedCyclicLayersMotivic : Prop := ∀ (O : OpenSubgroup Q) (ψ : O →* ℂ_[p]) (Γ : Subgroup E) (H : Submodule ℂ_[p] (ψ.ker → ℂ_[p])) (η : Γ →* End ℂ_[p] H), IsLocallyConstant ψ → (∀ e, e ∈ Γ ↔ ∀ x : O, ∃ y : O, j y = e * j x * e⁻¹ ∧ ψ y = ψ x) →
  (∀ l, l ∈ H ↔ l ∈ AbsoluteGenusZero.PadicComplexHoms p {x : ψ.ker | x.1.1 ∈ ⋃₀ 𝓘} ∧ ∀ (d : O) x, l (MulAut.conjNormal d x) = ψ d * l x) → (∀ (e : Γ) (l : H) (x y : ψ.ker), j y.1 = e.1 * j x.1 * e.1⁻¹ → (η e l).1 y = l.1 x) → H ≠ ⊥ →
  Algebra.adjoin ℂ_[p] (Set.range η) = ⊤ → AbsoluteGenusZero.IsCutOutOfCurves (fun e : Γ => π e) η (Subfield.closure (Set.range ψ))
variable (M) in
def G1 : Prop := MaxProPUnramifiedKernel M ∅ p ≠ ⊤ ∧ commutator (Ge M) ≤ MaxProPUnramifiedKernel M ∅ p
def HasGoodOrdinaryReductionOneCusp : Prop := ∃ (v : AbsoluteValue Ω ℝ) (D : Derivation (Qb p) Ω Ω) (x : Ω), IsNonarchimedean v ∧ (∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) ∧ x ∈ M ∧ D x = 1 ∧ G.Gd v D M x ∧ G.HasNoExactRegularForm v D M ∧
  ∀ W V V', G.IsSpecialFibrePoint₂ p v W → G.PlaceLiesInResidueDisc M x W V → G.PlaceLiesInResidueDisc M x W V' → AbsoluteGenusZero.InertiaImage h V ≠ {1} → AbsoluteGenusZero.InertiaImage h V' ≠ {1} → ∀ z ∈ M, z ∈ V ↔ z ∈ V'
variable {h}
def LayerWithFilledCusps.NontrivialAtCuspsWithTails (l : LayerWithFilledCusps h) (T : Finset Ω) (O : Subgroup l.P) (ψ : O →* ℂ_[p]) : Prop := (∀ V, IsPlaceTrivialOnConstants (Qb p) V → AbsoluteGenusZero.InertiaImage l.k V = {1} ∨ ∃ y : O, y.1 ∈ AbsoluteGenusZero.InertiaImage l.k V ∧ ψ y ≠ 1) ∧
  ∃ (d : Ge l.L) (o : l.k d ∈ O) (m s : ℕ) (y : Fin (s + 2) → O) (C : IntermediateField (Qb p) Ω), IsPrimitiveRoot (ψ ⟨_, o⟩) (p ^ (m + 1)) ∧ ψ ^ p ^ (m + 1) = 1 ∧ IsFreeProPOn₂ p y ∧ (∀ z, z ∈ C ↔ ∀ u, l.k u ∈ ψ.ker.map O.subtype → u.1 z = z) ∧
    CurveTowers.M.HasConjugateTails {γ | (∀ z ∈ T, γ z = z) ∧ (∀ c : ℚ_[p], γ (algebraMap (Qb p) Ω (algebraMap _ _ c)) = algebraMap (Qb p) Ω (algebraMap _ _ c)) ∧ ActsByRelation l.k γ (· = ·)} C d.1.toRingEquiv m (s + 1)
def LayerWithFilledCusps.LevelOrbitCondition (l : LayerWithFilledCusps h) (T : Finset Ω) : Prop := ∀ S, FirstTwoGenerateQuotient l.x S → ∃ O ≤ S.toOpenSubgroup, ContainsCharacterBall p (l.NontrivialAtCuspsWithTails T O.toSubgroup)
end
def ForAllOrdinaryGenusOneCurves (R : ℕ → (_ _ _ : Prop) → Prop) : Prop := ForAllCurveExtensions fun p _ K _ _ _ _ _ _ _ _ _ _ _ _ _ _ M _ _ 𝓘 _ h j π => NumberField K → R p (G1 M ∧ HasGoodOrdinaryReductionOneCusp h) (CompletedCyclicLayersMotivic p 𝓘 j π) (SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p {p} 𝓘 j π)
def OrdinaryGenusOneTheorem : Prop := ForAllOrdinaryGenusOneCurves fun _ f m c => f → (c ↔ m)
def OrdinaryMotivicLemma : Prop := ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ ForAllOrdinaryGenusOneCurves fun p f _ c => p = q → f → ¬ c
def OrdinaryOrbitLemma : Prop := ForAllOpenCurves fun _ _ Ω _ _ _ _ _ _ M _ _ h 𝓘 => G1 M → HasGoodOrdinaryReductionOneCusp h → ∀ T : Finset Ω, (∀ z ∈ T, z ∈ M) → ∃ᶠ a in atTop, ∃ l : LayerWithFilledCusps h, l.HasMarkedFilledCusps 𝓘 a ∧ l.LevelOrbitCondition T
def OrdinaryTailsGiveRigidCharacters : Prop := ForAllCurveExtensions fun p _ _ _ Ω _ _ _ _ _ _ _ _ _ _ _ _ M _ _ 𝓘 ι h j π => CompletedCyclicLayersMotivic p 𝓘 j π → ∃ T : Finset Ω, (∀ z ∈ T, z ∈ M) ∧ ∀ l : LayerWithFilledCusps h, l.LevelOrbitCondition T → l.MarkedLevelCondition ι j π
def CharacterAuxStatement : Prop := ForAllOrdinaryGenusOneCurves fun _ _ m c => c → m
def OfM : Prop := (CurveTowers.M.LC → OrdinaryTailsGiveRigidCharacters) ∧ (E2 → OrdinaryOrbitLemma → OrdinaryTailsGiveRigidCharacters → CharacterAuxStatement → OrdinaryGenusOneTheorem)
theorem ordinaryGenusOneTheorem_of_orbitLemma (e2 : E2) (ob : OrdinaryOrbitLemma) (ci : OrdinaryTailsGiveRigidCharacters) (cn : CharacterAuxStatement) : OrdinaryGenusOneTheorem := fun p _ Ω Q _ _ _ _ _ _ _ _ M C r x h 𝓘 hp fe mc K κ E _ _ _ _ _ _ _ _ _ ι j π a b c d e f lo n g =>
  ⟨cn p Ω Q M C r x h 𝓘 hp fe mc K κ E ι j π a b c d e f lo n, fun m => (ci p Ω Q M C r x h 𝓘 hp fe mc K κ E ι j π a b c d e f lo m).elim fun T t =>
    e2 p Ω Q M C r x h 𝓘 hp fe mc K κ E ι j π a b c d e f lo ((ob p Ω Q M C r x h 𝓘 hp fe mc g.1 g.2 T t.1).mono fun _ o => o.imp fun l o => ⟨o.1, t.2 l o.2⟩)⟩
end ProPGrothendieck.CurveTowers.A
