import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Statements.ProPGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupStatement

noncomputable section
namespace ProPGrothendieck.SurfaceGroupCocycleLayers
open ProPGrothendieck.SurfaceActionLimitTower
def IsSurfaceOrFreeGroup (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] : Prop := (∃ (g : ℕ) (a b : Fin g → Q), IsProPSurfaceGroup p a b) ∨ ∃ (r : ℕ) (a : Fin r → Q), IsFreeProPOn₃ p a
def ForAllCurveProPQuotients (T : ℕ → (_ _ _ _ _ : Prop) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Ω Q : Type) [Field Ω] [Algebra ℚ_[p] Ω] [Algebra (PadicAlgCl p) Ω] [IsScalarTower ℚ_[p] (PadicAlgCl p) Ω] [IsAlgClosed Ω]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q] (M : IntermediateField (PadicAlgCl p) Ω) C (h : Ge M →* Q),
    p ≠ 2 → Cv M C → Continuous h → Function.Surjective h → MaxProPUnramifiedKernel M C p ≤ h.ker → IsSurfaceOrFreeGroup p Q → T p (∃ (r : ℕ) (a : Fin r → Q), IsFreeProPOn₃ p a)
      (∃ S : Finset Ω, ∀ s : Ω ≃ₐ[ℚ_[p]] Ω, (∀ x ∈ S, s x = x) → ∀ u v : Ge M, (∀ x, v.1 (s x) = s (u.1 x)) → h u = 1 → h v = 1)
      (∃ (O : OpenSubgroup Q) (ψ : O.toSubgroup → ℂ_[p]), Continuous ψ ∧ (∀ a b, ψ (a * b) = ψ a + ψ b) ∧ ψ ∉ HodgeTateWeightZeroPart p h O.toSubgroup)
      (∃! M' : IntermediateField (PadicAlgCl p) Ω, M' ≤ M ∧ ∃ (D : _) (i : Ge M' →* Q), HyperbolicCurves.IsProPCurveGroup p D i ∧ ∀ (s : Ge M) (t : Ge M'), (∀ x, t.1 x = s.1 x) → i t = h s)
      (∃ D, HyperbolicCurves.IsProPCurveGroup p D h)
def CurveQuotientCriterion : Prop := ForAllCurveProPQuotients fun _ _ s w g _ => s ∧ w ↔ g
def H1 (p : ℕ) [Fact p.Prime] {Q K Ω E : Type} [Group Q] [TopologicalSpace Q] [Field K] [Field Ω] [Algebra K Ω] {L : IntermediateField K Ω} [Group E] (r : ℕ) (j : Q →* E) (φ : (Ω ≃ₐ[L] Ω) →* E)
    (I : (Ω ≃ₐ[L] Ω) → Prop) : Prop := ∃ (O : Subgroup Q) (w : ℕ) (U : OpenSubgroup (Ω ≃ₐ[L] Ω)), IsOpen (O : Set Q) ∧ w ≠ 0 ∧ ∀ s ∈ U, I s → ∀ c : Q → Q,
    (∀ x, j (c x) = φ s * j x * (φ s)⁻¹) → ActsOnExteriorPowerBy p O (O.index * (r - 1) + 1) c ((cyclotomicCharacter Ω p s.toRingEquiv : ℤ_[p]ˣ) ^ w)
def F3 : Prop := ForallFreeProPExtension fun p _ K _ _ _ _ _ _ _ _ _ _ r j φ => (∀ ι, Lc p ι → (Ce p j φ ↔ H1 p r j φ (IsInducedByPadicInertia₂ p ι))) ∧ (IsSubPadic p K → H1 p r j φ (fun _ => True) → Ce p j φ)
def CurveQuotientExamples : Prop := ∀ q : ℕ, q.Prime → q ≠ 2 → (¬ ForAllCurveProPQuotients fun p f _ _ g m => p = q → f → g → m) ∧ (¬ ForAllCurveProPQuotients fun p f _ _ g m => p = q → ¬ f → g → m) ∧ ¬ ForAllCurveProPQuotients fun p _ s w _ _ => p = q → w → s
end ProPGrothendieck.SurfaceGroupCocycleLayers
