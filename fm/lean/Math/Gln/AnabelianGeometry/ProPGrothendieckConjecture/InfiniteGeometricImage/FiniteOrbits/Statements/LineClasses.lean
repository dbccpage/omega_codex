import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.MarkedArithmeticStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.TreeAndCurves

namespace ProPGrothendieck.SO.N
open AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MarkedGraphOfGroups
section
variable (p : ℕ) [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] (Γ : Subgroup (MulAut Q))
def HasFiniteLineOrbit (y : Q) : Prop := ∃ T : Finset Q, ∀ k ∈ Γ, ∃ t ∈ T, ConjCyc t (k y)
def IsVirtuallyInnerOn (D : Subgroup Q) : Prop := ∃ P ≤ Γ, P.relIndex Γ ≠ 0 ∧ ∀ k ∈ P, ∃ f, ∀ d ∈ D, k d = f * d * f⁻¹
def IsNormalizerStableGraph (g : ℕ) {k : ℕ} (G : CuspidalGraphOfGroups Q k 0) : Prop := 0 < k ∧ G.Good p (AbsoluteGrothendieck.NodalSurfaceGroup.nl _) g ∧ G.Rig ∧ (∀ n ∈ Subgroup.normalizer (Γ : Set (MulAut Q)), Continuous n → ∀ e, ∃ e', ConjCyc (G.c e') (n (G.c e))) ∧
  ∀ y, MaxCyc y → (HasFiniteLineOrbit Γ y ↔ (∃ e, ConjCyc (G.c e) y) ∨ ∃ v f, IsVirtuallyInnerOn Γ (G.D v) ∧ f * y * f⁻¹ ∈ G.D v)
def Cv {K Ω E : Type} [Field K] [Field Ω] [Algebra K Ω] {F : IntermediateField K Ω} [Group E] [TopologicalSpace E] (j : Q →* E) (π : E →* (Ω ≃ₐ[F] Ω)) {k : ℕ} (c : Fin k → Q) (D : Subgroup Q) : Prop :=
  ∃ (B : Finset Ω) (L : IntermediateField K Ω) (N : Subgroup E) (g n : ℕ) (a b : Fin g → D) (x : Fin (n + 1) → D) (j' : D →* N) (π' : N →* (Ω ≃ₐ[L] Ω)), L = .adjoin K B ∧ F ≤ L ∧ IsClosed (N : Set E) ∧ (∀ d, j' d = j d) ∧ (∀ e z, π' e z = π e z) ∧
    Function.Surjective π' ∧ π'.ker = j'.range ∧ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.MarkSys p a b x ∧ (∀ y, y ∈ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.Cusp x ↔ ∃ e f, f * y.1 * f⁻¹ ∈ Cyc (c e)) ∧ SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p {p} (MarkedSurfaceGroups.In x) j' π'
def VerticesConstantOrCurve (K : Type) [Field K] (S : Prop → Prop) : Prop := MarkedSurfaceGroups.ForallProfiniteExtension K fun _ Q E _ _ F _ _ _ _ _ _ j π => ∀ g (a b : Fin g → Q) (κ : E →* MulAut Q) Γ, IsProPSurfaceGroup p a b → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) →
  (∀ e q, j (κ e q) = e * j q * e⁻¹) → Γ = ((Ge F).comap π).map κ → S (IR.SingleIrreducibleLayer.FiniteSetStabilizerKeepsAction j π) → MulAut.conj.range.relIndex Γ = 0 → (∃ y, MaxCyc y ∧ HasFiniteLineOrbit Γ y) → ∃ (k : ℕ) (G : CuspidalGraphOfGroups Q k 0), IsNormalizerStableGraph p Γ g G ∧ ∀ v, IsVirtuallyInnerOn Γ (G.D v) ∨ Cv p j π G.c (G.D v)
end
def SL : Prop := ForallSurfaceGroups fun p _ Y => ∀ (s : MulAut Y.Q) u, HasMultiplier₂ s u → ¬ IsOfFinOrder u → (∃ y, MaxCyc y ∧ HasFiniteLineOrbit (.zpowers s) y) → ∃ (k : ℕ) (G : CuspidalGraphOfGroups Y.Q k 0), G.Good p (AbsoluteGrothendieck.NodalSurfaceGroup.nl _) Y.g ∧ ∀ y, MaxCyc y → (HasFiniteLineOrbit (.zpowers s) y ↔ ∃ e, ConjCyc (G.c e) y)
def CompactGroupGraph : Prop := ForallSurfaceGroups fun p _ Y => ∀ Γ, IsCompactOverInner Γ → (In Y).relIndex Γ = 0 → (∃ y, MaxCyc y ∧ HasFiniteLineOrbit Γ y) → ∃ (k : ℕ) (G : CuspidalGraphOfGroups Y.Q k 0), IsNormalizerStableGraph p Γ Y.g G
def LineClassesComplexBase : Prop := M.ForallAlgClosedBases fun p _ k _ => VerticesConstantOrCurve p k id
def GenusZeroVerticesConstantOrCurve : Prop := M.ForallCharZeroBaseFields fun p _ K _ => VerticesConstantOrCurve p K fun _ => True
end ProPGrothendieck.SO.N
