import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.WeightOneDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.CoefficientOperators

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix MvPowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped MvPowerSeries.WithPiTopology
section
variable {V R : Type} [Group V] [TopologicalSpace V] [CommRing R] [TopologicalSpace R] (ψ : V →* R)
abbrev TwistedFirstCohomology : Type := ContinuousTwistedCocycles ψ ⧸ (TwistedCoboundaries ψ).submoduleOf (ContinuousTwistedCocycles ψ)
def IsActionOnCohomology (k : V → V) (A : Module.End R (TwistedFirstCohomology ψ)) : Prop := ∀ c : ContinuousTwistedCocycles ψ, ∃ c' : ContinuousTwistedCocycles ψ, c'.1 = c.1 ∘ k ∧ A (Submodule.Quotient.mk c) = Submodule.Quotient.mk c'
end
section
variable (p : ℕ) [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] (G : Set (Q → Q)) (O : Subgroup Q)
def IsTraceRatioConstantAlong (S : (O → ℂ_[p]) → Prop) (l : Q → ℂ_[p]) : Prop := ∀ ψ : O →* DualNumber ℂ_[p], Continuous ψ → (∃ y, (ψ y).fst ≠ 1) → S (fun y => (ψ y).fst) → (∀ y, (ψ y).snd = (ψ y).fst * l y) → ∀ k ∈ HomologyTrivialStabilizer₂ p G O, ∀ A γ,
  IsActionOnCohomology ψ k A → γ * LinearMap.det A = LinearMap.trace _ _ A ^ Module.finrank (DualNumber ℂ_[p]) (TwistedFirstCohomology ψ) → γ.snd = 0
def IsFiniteOrderCharNontrivialAt {V : Type} (y : V) (ψ : V → ℂ_[p]) : Prop := ψ y ≠ 1 ∧ ∃ n : ℕ, ∀ v, ψ v ^ p ^ n = 1
abbrev SurfacePowerSeriesRing (h : ℕ) : Type := MvPowerSeries (Fin h ⊕ Fin h) ℤ_[p]
variable {p O} {h : ℕ} (x : Fin h ⊕ Fin h → O) (χ : O →* SurfacePowerSeriesRing p h)
def IsUniversalSurfaceCharacter : Prop := IsOpen (O : Set Q) ∧ IsProPSurfaceGroup p (x ∘ .inl) (x ∘ .inr) ∧ Continuous χ ∧ ∀ i, χ (x i) = 1 + X i
def IsSurfaceFoxVector (y : O) (α : Fin h ⊕ Fin h → SurfacePowerSeriesRing p h) : Prop := ∀ (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] (ev : SurfacePowerSeriesRing p h →+* R), Continuous ev →
  ∀ c ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp χ), c y = ∑ i, ev (α i) * c (x i)
def IsSurfaceCohomologyMatrix (k : O → O) (J : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) (SurfacePowerSeriesRing p h)) (t δ : SurfacePowerSeriesRing p h) : Prop := (∀ i, IsSurfaceFoxVector x χ (k (x i)) (J i)) ∧ J.map constantCoeff = 1 ∧
  ∃ m, constantCoeff m = 1 ∧ (∀ w, mu X (J *ᵥ w) = m * mu X w) ∧ t = J.trace - 1 - m ∧ m * δ = J.det
def SurfaceGramDetNeZero : Prop := ∃ (k : Fin ((2 * h - 2) ^ 2) → O → O) (t : Matrix _ _ (SurfacePowerSeriesRing p h)), (∀ i, k i ∈ HomologyTrivialStabilizer₂ p G O) ∧ (∀ i j, ∃ J δ, IsSurfaceCohomologyMatrix x χ (k i ∘ k j) J (t i j) δ) ∧ t.det ≠ 0
variable (p) in
def IsIntersectionNumberWith (y : Q) (l : Q → ℂ_[p]) : Prop := IsZeroExtendedHom O l ∧ ∀ m : Q → ℂ_[p], IsZeroExtendedHom O m → mu (fun i => l (x i)) (fun i => m (x i)) = m y
end
def ForallSurfaceGroupAutomorphisms (T : ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q], Subgroup (MulAut Q) → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] g (a b : Fin g → Q) (G : Subgroup (MulAut Q)), p ≠ 2 → ProP p Q → IsProPSurfaceGroup p a b → MulAut.conj.range ≤ G →
  (∀ k ∈ G, Continuous k ∧ ∀ l m : Q →* Multiplicative ℤ_[p], Continuous l → Continuous m → om p (k ∘ a) (k ∘ b) l m = om p a b l m) → T p Q G
def ForallSurfaceLayer (T : ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] (_ : Set (Q → Q)) (O : Subgroup Q) (h : ℕ), (Fin h ⊕ Fin h → O) → (O →* SurfacePowerSeriesRing p h) → Prop) : Prop :=
  ForallSurfaceGroupAutomorphisms fun p _ Q _ _ _ G => ∀ O h x χ, IsOpenCharacteristicSubgroup O → IsUniversalSurfaceCharacter x χ → T p Q ((↑) '' (G : Set (MulAut Q))) O h x χ
def UV : Prop := ForallSurfaceGroupAutomorphisms fun p _ Q _ _ _ _ => ∀ O : Subgroup Q, IsOpen (O : Set Q) → ∃ (h : ℕ) (x : _ → O) (χ : O →* SurfacePowerSeriesRing p h), IsUniversalSurfaceCharacter x χ
def FX : Prop := ForallSurfaceLayer fun p _ _ _ _ _ O h x χ => (∀ y, ∃ α, IsSurfaceFoxVector x χ y α ∧ ∑ i, α i * X i = χ y - 1) ∧ (∀ (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] (ev : SurfacePowerSeriesRing p h →+* R), Continuous ev →
  ∀ w, mu (ev ∘ X) w = 0 ↔ ∃ c ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp χ), c ∘ x = w) ∧ (∀ ψ : O →* DualNumber ℂ_[p], Continuous ψ → ∃ ev : SurfacePowerSeriesRing p h →+* _, Continuous ev ∧ ev.toMonoidHom.comp χ = ψ) ∧
  ∀ (I : Type) [Finite I] (ψ : O →* MvPowerSeries I ℤ_[p]), Continuous ψ → (∀ y, constantCoeff (ψ y) = 1) → ∃! ev : SurfacePowerSeriesRing p h →+* _, Continuous ev ∧ ev.toMonoidHom.comp χ = ψ
def SurfaceCohomologyMatrixStatement : Prop := ForallSurfaceLayer fun p _ _ _ _ G O h x χ => ∀ k ∈ HomologyTrivialStabilizer₂ p G O, (∃ J t δ, IsSurfaceCohomologyMatrix x χ k J t δ) ∧ ∀ J t δ, IsSurfaceCohomologyMatrix x χ k J t δ → ∀ (R : Type) [CommRing R] [Nontrivial R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
  (ev : SurfacePowerSeriesRing p h →+* R) ψ, Continuous ev → ψ = ev.toMonoidHom.comp χ → (∃ i, IsUnit (ev (X i))) → Nonempty (Module.Basis (Fin (2 * h - 2)) R (TwistedFirstCohomology ψ)) ∧ ∃ A, IsActionOnCohomology ψ k A ∧ LinearMap.trace _ _ A = ev t ∧ LinearMap.det A = ev δ
def SeriesVanishingAtTorsionPoints : Prop := ∀ (p : ℕ) [Fact p.Prime] (I J : Type) [Finite I] [Fintype J] (f : J → MvPowerSeries I ℤ_[p]) (c : J → ℂ_[p]), (∀ ev : MvPowerSeries I ℤ_[p] →+* ℂ_[p], Continuous ev →
  (∃ n : ℕ, ∀ i, (1 + ev (X i)) ^ p ^ n = 1) → ∑ j, c j * ev (f j) = 0) → ∀ d, ∑ j, c j * zC p (coeff d (f j)) = 0
def SurfaceIrreducibleIffGram : Prop := ForallSurfaceLayer fun p _ _ _ _ G O _ x χ => ActsIrreduciblyOnLayer p G O ↔ SurfaceGramDetNeZero G x χ
def IrreducibleLayersFiniteIndex : Prop := ForallSurfaceGroupAutomorphisms fun p _ Q _ _ _ G => ∀ G' ≤ G, MulAut.conj.range ≤ G' → G'.relIndex G ≠ 0 → IrreducibleOnCofinalLayers p ((↑) '' (G : Set (MulAut Q))) → IrreducibleOnCofinalLayers p ((↑) '' (G' : Set (MulAut Q)))
def SurfaceDirectionsInSeriesRing : Prop := ForallSurfaceLayer fun p _ Q _ _ G O h x χ => ∀ (y : O) (l : Q → ℂ_[p]), χ y ≠ 1 → IsZeroExtendedHom O (Set.indicator O l) → (IsTraceRatioConstantAlong p G O (IsFiniteOrderCharNontrivialAt p y) l ↔ IsTraceRatioConstantAlong p G O (fun _ => True) l) ∧ (IsTraceRatioConstantAlong p G O (fun _ => True) l ↔ ∀ k ∈ HomologyTrivialStabilizer₂ p G O, ∀ J t δ γ d,
  IsSurfaceCohomologyMatrix x χ k J t δ → γ * δ = t ^ (2 * h - 2) → ∑ i, l (x i) * zC p (d i * coeff d γ + (d i + 1) * coeff (d + .single i 1) γ) = 0) ∧
  ∀ c ∈ G, IsTraceRatioConstantAlong p G O (fun _ => True) l → IsTraceRatioConstantAlong p G O (fun _ => True) (l ∘ c)
def EqualTracesIntertwiner : Prop := ∀ (K N : Type) [Field K] [Monoid N] r (ρ ρ' : N →* Matrix (Fin r) (Fin r) K), Submodule.span K (Set.range ρ) = ⊤ → (∀ u, (ρ u).trace = (ρ' u).trace) →
  ∃ f : GL (Fin r) K, ∀ f', (∀ u, f' * ρ u = ρ' u * f') ↔ ∃ s : K, f' = s • f.1
def PowerSeriesNotNorm : Prop := ∀ (p : ℕ) [Fact p.Prime] (I : Type) [Finite I] (σ : MvPowerSeries (Option I) ℤ_[p] ≃+* MvPowerSeries (Option I) ℤ_[p]) (a b : ℕ) P Q, Continuous σ → σ (X none) = X none →
  (∀ i d, d none ≠ 0 ∨ d = 0 → coeff d (σ (X (some i))) = 0) → (∀ f, σ^[p ^ b] f = f) → a < b → Q ≠ 0 → ∏ i ∈ Finset.range (p ^ b), σ^[i] P ≠ (1 + X none) ^ p ^ a * ∏ i ∈ Finset.range (p ^ b), σ^[i] Q
def TT : Prop := ForallSurfaceGroupAutomorphisms fun p _ Q _ _ _ G => ∀ (O U : Subgroup Q) l, IsOpenCharacteristicSubgroup O → ActsIrreduciblyOnLayer p ((↑) '' (G : Set (MulAut Q))) O → O ≤ U → (∀ f : Q → ZMod p, IsZeroExtendedHom U f → ∀ y ∈ O, f y = 0) → IsZeroExtendedHom U l → IsTraceRatioConstantAlong p ((↑) '' (G : Set (MulAut Q))) O (fun _ => True) l → l = 0
def LayerProjectionFormula : Prop := ForallSurfaceGroupAutomorphisms fun p _ Q _ _ _ _ => ∀ (O U : Subgroup Q) h h' (x : _ → O) (x' : _ → U) (χ : _ →* SurfacePowerSeriesRing p h) (χ' : _ →* SurfacePowerSeriesRing p h'), IsUniversalSurfaceCharacter x χ → IsUniversalSurfaceCharacter x' χ' → O ≤ U → O.Normal → ∃ u : ℂ_[p], ‖u‖ = 1 ∧
  ∀ y ∈ O, (∃ l, IsIntersectionNumberWith p x y l ∧ ∀ v, ‖l v‖ ≤ 1) ∧ ∀ l l', IsIntersectionNumberWith p x y l → IsIntersectionNumberWith p x' y l' → ∀ v ∈ O, ∑ᶠ g : U ⧸ O.subgroupOf U, l (g.out * v * g.out⁻¹) = u * l' v
def OfA : Prop := (FX → SurfaceCohomologyMatrixStatement) ∧ (FX → SurfaceCohomologyMatrixStatement → SeriesVanishingAtTorsionPoints → SurfaceIrreducibleIffGram ∧ SurfaceDirectionsInSeriesRing) ∧ (UV → FX → SurfaceCohomologyMatrixStatement → SurfaceIrreducibleIffGram → IrreducibleLayersFiniteIndex) ∧ (UV → FX → SurfaceCohomologyMatrixStatement → SurfaceIrreducibleIffGram → SurfaceDirectionsInSeriesRing → EqualTracesIntertwiner → PowerSeriesNotNorm → TT)
end ProPGrothendieck.IR
