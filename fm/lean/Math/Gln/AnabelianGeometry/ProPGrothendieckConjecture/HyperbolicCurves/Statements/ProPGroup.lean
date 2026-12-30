import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CompleteCurveProPGroup

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open ProPGrothendieck.SurfaceActionLimitTower
section
variable (p : ℕ) [Fact p.Prime] {Ω P Q : Type} [Field Ω] [Algebra (PadicAlgCl p) Ω] [Group P] [Group Q] [TopologicalSpace Q] {M : IntermediateField (PadicAlgCl p) Ω}
def IsProPCurveGroup (C : Set (ValuationSubring M)) (h : Ge M →* Q) : Prop := Cv M C ∧ Continuous h ∧ Function.Surjective h ∧ h.ker = MaxProPUnramifiedKernel M C p
def pl (φ : P →* Q) (O : Subgroup Q) (ψ : O → ℂ_[p]) : O.comap φ → ℂ_[p] := fun u => ψ ⟨φ u, u.2⟩
end
def ForAllProPGroupMaps (T : ℕ → (_ _ _ _ _ _ : Prop) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Ω P Q : Type) [Field Ω] [Algebra ℚ_[p] Ω] [Algebra (PadicAlgCl p) Ω] [IsScalarTower ℚ_[p] (PadicAlgCl p) Ω] [IsAlgClosed Ω]
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
    (M M' : IntermediateField (PadicAlgCl p) Ω) C C' (h : Ge M →* P) (h' : Ge M' →* Q) (φ : P →* Q), p ≠ 2 → IsProPCurveGroup p C h → IsProPCurveGroup p C' h' → Continuous φ →
    T p (∃ x y, φ (x * y) ≠ φ (y * x)) (∀ O : OpenSubgroup Q, ∀ ψ ∈ HodgeTateWeightZeroPart p h' O.toSubgroup, pl p φ O.toSubgroup ψ ∈ HodgeTateWeightZeroPart p h _)
      (∃ (O : OpenSubgroup Q) (ψ : O.toSubgroup → ℂ_[p]), Continuous ψ ∧ (∀ a b, ψ (a * b) = ψ a + ψ b) ∧ pl p φ O.toSubgroup ψ ∉ HodgeTateWeightZeroPart p h _)
      (∃! f : M' →ₐ[PadicAlgCl p] M, ∃ θ : Ω ≃ₐ[PadicAlgCl p] Ω, (∀ z : M', θ z = f z) ∧ ∀ (u : Ge M) (u' : Ge M'), (∀ x, u.1 (θ x) = θ (u'.1 x)) → φ (h u) = h' u')
      (h'.ker ≠ MaxProPUnramifiedKernel M' ∅ p) (Function.Surjective φ)
def NonabelianMapGeometricIff : Prop := ForAllProPGroupMaps fun _ n k z g _ _ => n → (k ∧ z ↔ g)
def ProPGroupMapExamples : Prop := ∀ q : ℕ, q.Prime → q ≠ 2 → (¬ ForAllProPGroupMaps fun p n _ _ g c o => p = q → n → g → c → o) ∧ (¬ ForAllProPGroupMaps fun p n _ _ g _ o => p = q → n → o → g) ∧ ¬ ForAllProPGroupMaps fun p _ k z g c _ => p = q → k → z → c → g
end ProPGrothendieck.HyperbolicCurves
