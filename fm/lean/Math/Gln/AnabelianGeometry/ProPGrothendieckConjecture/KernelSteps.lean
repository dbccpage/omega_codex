import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Defs

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions
def ProPKernelProperty (p : ℕ) [Fact p.Prime] : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M] [Algebra (RatFunc k) M]
  [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M] (Ω : Type) [Field Ω] [Algebra M Ω] [IsAlgClosure M Ω]
  (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
  (π : (Ω ≃ₐ[M] Ω) →* F) (S : Finset (Place k M)), Nonempty (k →+* PadicAlgCl p) → CurveSurfaceGroup.Grp p S π →
  ∃ (α β : Fin (FunctionFieldAdelesRiemannRoch.gen k M) → F) (x : Fin S.card → F), CurveSurfaceGroup.Pre p α β x
end ProPGrothendieck
