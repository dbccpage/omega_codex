import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.Statement

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
  [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]

theorem unramified_elements_iff (S : Finset (Place (Qb p) M)) (γ : GaM M) : FixesMaxProPUnramifiedOutside p S γ ↔ CurveSurfaceGroup.FixesMaxProPUnramifiedExtension p S γ := by
  constructor
  · intro h N hN hNo hNi hV
    exact h N hN hNo hNi fun V O hVS hO δ hδ => hV V O δ hVS ⟨hO, hδ⟩
  · intro h N hN hNo hNi hV
    exact h N hN hNo hNi fun V O δ hVS hI => hV V O hVS hI.1 δ hI.2

def fieldActionProperties {E : Type} [Group E] [TopologicalSpace E] (K : IntermediateField M (AlgebraicClosure M))
    (f : GaM M → E) (A : E →* RingAut M) (Φ : E →* RingAut K) : Prop :=
  Function.Injective Φ ∧ (∀ z : K, IsOpen {e : E | Φ e z = z}) ∧
  (∀ (γ : GaM M) (z : K), ((Φ (f γ) z : K) : AlgebraicClosure M) = γ (z : AlgebraicClosure M)) ∧
  (∀ (e : E) (z : M), Φ e (algebraMap M K z) = algebraMap M K (A e z)) ∧
  ∀ T : RingAut K, (∀ z : M, (∀ e : E, A e z = z) → T (algebraMap M K z) = algebraMap M K z) →
    ∃ e : E, Φ e = T

theorem exists_fieldActionProperties_transport {E : Type} [Group E] [TopologicalSpace E] {K1 K2 : IntermediateField M (AlgebraicClosure M)}
    (h : K1 = K2) (f : GaM M → E) (A : E →* RingAut M) (Φ : E →* RingAut K1) (hP : fieldActionProperties K1 f A Φ) :
    ∃ Φ' : E →* RingAut K2, fieldActionProperties K2 f A Φ' := by
  subst h
  exact ⟨Φ, hP⟩

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
