import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.FiniteOrderCharacters
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FiniteOrbits.Statements.FiniteOrbit
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Assembly.NormalClosureDefs

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas
open Filter Topology AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions
open ProPGrothendieck.IR (ContinuousTwistedCocycles TwistedCoboundaries)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
section
variable (p : ℕ) [Fact p.Prime] {Q E : Type} [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E] (α : E →* MulAut Q)
def CoefficientGermsOfWeight (w : ℤ) : Submodule ℂ_[p] (E → ℂ_[p]) := .span _ {f | ∃ (k : ℕ) (O : Fin k → OpenSubgroup Q) (l : Fin k → Q → ℂ_[p]) (y : Fin k → Q) (s : Fin k → ℤˣ), (∀ i, IsZeroExtendedHom (O i).toSubgroup (l i)) ∧ ∑ i, (s i : ℤ) = w ∧
  f =ᶠ[𝓝 1] fun e => ∏ i, l i (α (e ^ (s i : ℤ)) (y i))}
def Kw : Prop := ∀ G : OpenSubgroup E, ∃ (d : ℕ) (t : Fin d → G) (c : ℤ_[p]ˣ), ¬ IsOfFinOrder c ∧ ∀ (w : ℤ) (θ : G →* ℂ_[p]), Continuous θ → (∃ f ∈ CoefficientGermsOfWeight p α w, ∀ e : G, θ e = f e) →
  IsOfFinOrder ((∏ i, θ (t i)) ^ 2 * zC p ((c ^ (-w) : ℤ_[p]ˣ) : ℤ_[p]))
variable {p}
def IsSimpleOnOpenSubgroups₂ (U : Subgroup Q) (ψ : U →* ℂ_[p]) : Prop := ∀ (G : OpenSubgroup E) W, TwistedCoboundaries ψ ≤ W → W ≤ ContinuousTwistedCocycles ψ → (∀ e ∈ G, ∀ k : U → U, (∀ y, (k y : Q) = α e y ∧ ψ (k y) = ψ y) → ∀ c ∈ W, c ∘ k ∈ W) → W = TwistedCoboundaries ψ ∨ W = ContinuousTwistedCocycles ψ
def OpenSubgroupCharacterStatement (R : ∀ U : Subgroup Q, (U →* ℂ_[p]) → Prop) : Prop := ∀ (O : OpenSubgroup Q) (k : ℕ), ∃ U ≤ O, ∀ y y' : U.toSubgroup, ∃ (ab : U.toSubgroup →* Multiplicative (Fin k → ℤ_[p])) (S : Finset U.toSubgroup) (c : ℕ),
  Continuous ab ∧ Function.Surjective ab ∧ ab y = 1 ∧ ab y' = 1 ∧ ∀ ψ ∈ VirtuallySolubleAction.FiniteOrderCharacters₂ p U.toSubgroup, ab.ker ≤ ψ.ker → ψ ≠ 1 → (∀ a ∈ S, ψ a ^ p ^ c = 1 → ψ a = 1) → R _ ψ
def HasWeightsZeroOneAlong₂ (r : E → padicAbsGaloisGroup p) (U : Subgroup Q) (ψ : U →* ℂ_[p]) : Prop := ∀ c ∈ ContinuousTwistedCocycles ψ, (fun u : ψ.ker => c u) ∈ Submodule.span ℂ_[p] {f : ψ.ker → ℂ_[p] | Continuous f ∧ (∀ u v, f (u * v) = f u + f v) ∧ ∃ m : ℕ, m ≤ 1 ∧
  ∀ᶠ e in 𝓝 (1 : E), ∀ u v : ψ.ker, (v : Q) = α e u → f v = zC p (padicCyclotomicChar (r e) : ℤ_[p]ˣ) ^ m * r e • f u}
end
def ForAllAutomorphismActions (T : ∀ (p : ℕ) [Fact p.Prime] (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) (E : Type) [Group E] [TopologicalSpace E], (E →* MulAut Y.Q) → Prop) : Prop := SO.ForallSurfaceGroups fun p _ Y => SO.FiniteOrbits₃.ForallProfiniteActions Y.Q fun E _ _ α => Kw p α → T p Y E α
def WeightsGiveSimpleParts : Prop := ForAllAutomorphismActions fun p _ _ _ _ _ α => OpenSubgroupCharacterStatement (IsSimpleOnOpenSubgroups₂ (p := p) α)
def E8 : Prop := SO.ForallSurfaceGroups fun p _ Y => SO.FiniteOrbits₃.ForallProfiniteActions Y.Q fun E _ _ α => ∀ r : E →* padicAbsGaloisGroup p, Continuous r → IsOpen (r.range : Set (padicAbsGaloisGroup p)) → r.ker.map α = MulAut.conj.range → OpenSubgroupCharacterStatement (HasWeightsZeroOneAlong₂ α r) → SurfaceGroupOuterActions.K.HasWeightsZeroOneAlong p (α ·) r Set.univ
end ProPGrothendieck.MonodromyTensorLemmas
