import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Reduction.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part03.Lemmas.Part04

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S
open Filter Topology Module ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.AbsoluteGenusZero.N ProPGrothendieck.CurvesOverTowers ProPGrothendieck.SenTheoryCharts ProPGrothendieck.CuspidalExtension AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] (N : Subgroup Q) (z : Q)
def IsNewForm (l : Q → ℚ_[p]) : Prop := ContinuousOn l N ∧ (∀ x ∉ N, l x = 0) ∧ (∀ x ∈ N, ∀ y ∈ N, l (x * y) = l x + l y) ∧ ∀ x, ∑ i ∈ Finset.range p, l (z ^ i * x * (z ^ i)⁻¹) = 0
variable (p) in
def NewForms₂ : Submodule ℚ_[p] (Q → ℚ_[p]) := .span _ {l | IsNewForm N z l}
variable {N z}
def CommutesWithMap (T : End ℚ_[p] (NewForms₂ p N z)) (k : Q → Q) : Prop := ∀ f f' : NewForms₂ p N z, f'.1 ∘ k = f → (T f').1 ∘ k = T f
end
def ForallCyclicLayers (T : ∀ (p : ℕ) [Fact p.Prime] (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) (E : Type) [Group E] [TopologicalSpace E] (k : ℕ), AbsoluteGrothendieck.MarkedGraphOfGroups.CuspidalGraphOfGroups Y.Q k 0 → (E →* MulAut Y.Q) → ∀ O : Subgroup Y.Q, (O →* Multiplicative ℤ_[p]) → ℕ → Subgroup Y.Q → Y.Q → E → Prop) : Prop :=
  SO.FiniteOrbits₃.ForallSurfaceGroupGraphs fun p _ Y k G => SO.FiniteOrbits₃.ForallProfiniteActions Y.Q fun E _ _ α => ∀ (O : Subgroup Y.Q) (l : O →* Multiplicative ℤ_[p]) m (N : Subgroup Y.Q) (d : O) s, IsOpen (O : Set Y.Q) → Continuous l → N ≤ O → (∀ y : O, y.1 ∈ N ↔ (p : ℤ_[p]) ^ (m + 1) ∣ (l y).toAdd) → (p : ℤ_[p]) ^ (m + 1) ∣ (l d).toAdd - 1 →
    (∀ i g, ∃ x ∈ N, g * (d ^ p ^ m * x) * g⁻¹ ∈ Cyc (G.c i)) → (∃ c ∈ IR.HomologyTrivialStabilizer₂ p {⇑(α s)} O, ∀ y, (c y).1 = α s y) → T p Y E k G α O l m N d s
def J0 : Prop := SO.FiniteOrbits₃.ForallSurfaceGroupGraphs fun p _ Y _ G => ∀ O : Subgroup Y.Q, IsOpen (O : Set Y.Q) → (∀ l : O →* Multiplicative ℤ_[p], Continuous l → (∀ i g (y : O), g * y.1 * g⁻¹ ∈ Cyc (G.c i) → l y = 1 → y = 1) →
  ∀ᶠ m in atTop, ∀ i g, ∃ y : O, g * y.1 * g⁻¹ ∈ Cyc (G.c i) ∧ (l y).toAdd = p ^ m) ∧ ∀ D ∈ LayerVertexGroups G O, ∃ (n : ℕ) (B : Fin (n + 1) → Subgroup Y.Q), B 0 = D ∧ (∀ a, ∀ a' ≠ a, B a' ∈ OtherVertexGroups G O (B a)) ∧
    ∀ A ∈ LayerVertexGroups G O, ∃ a, ∃ q ∈ O, A = (B a).map (MulAut.conj q).toMonoidHom
def J1 : Prop := ForallCyclicLayers fun p _ Y E _ _ _ G α O l m N d s => ∀ P S (F : ClosedCurveField p) (W : CurveWithCusps F) h, ∀ A ∈ LayerVertexGroups G O, IsProPGroupOfCurve G α P W h A → AllTailsMovedAsDeckMaps α P W h l m s S → O ≤ A ⊔ N ∧ ∃ (C : _) (δ ς : ConstantPreservingAutomorphisms (Qb p) F.Ω) (R : (Y.Q → ℚ_[p]) →ₗ[ℚ_[p]] AbsoluteGenusZero.N.PadicGermSpace p (Qb p) F.Ω) (σ : padicAbsGaloisGroup p),
  (s, σ) ∈ P ∧ ς.1.2 = σ.toRingEquiv ∧ CyclicCoveringWithTails C δ ς m {n | ∃ t ∈ S, (p : ℤ_[p]) ^ (m + 1) ∣ t - n} ∧ (∀ f ∈ NewForms₂ p N (d ^ p ^ m), R f ∈ NewPart C δ m ∧ (R f = 0 ↔ ∀ x ∈ A, f x = 0) ∧ R f = ac p δ (R (f ∘ MulAut.conj d)) ∧ R f = ac p ς (R (f ∘ α s))) ∧
    (∀ x ∈ NewPart C δ m, ∃ y ∈ A, (d ^ p ^ m)⁻¹ * y ∈ N ∧ ∃ f, IsNewForm (A ⊓ N) y f ∧ ∀ f', (∀ u ∈ A ⊓ N, f' u = f u) → R f' = x) ∧
    ∀ U ∈ 𝓝 (1 : E), ∃ J : Finset F.Ω, ∀ (τ : padicAbsGaloisGroup p) (γ : ConstantPreservingAutomorphisms (Qb p) F.Ω), γ.1.2 = τ.toRingEquiv → (∀ z ∈ J, γ.1.1 z = z) → ∃ e ∈ U, (e, τ) ∈ P ∧ ∀ f, R f = ac p γ (R (f ∘ α e))
def J2 : Prop := ForallCyclicLayers fun p _ _ _ _ _ _ G α O l m N d s => ∀ D ∈ LayerVertexGroups G O, O ≤ D ⊔ N → (∀ A ∈ OtherVertexGroups G O D, O ≤ A ⊔ N) → ∀ b (θ : ℂ_[p]) ψ (ϖ : End ℚ_[p] (NewForms₂ p N (d ^ p ^ m))), IsPrimitiveRoot θ (p ^ (m + 1)) → (∀ y, ψ y = θ ^ (l y).toAdd.appr (m + 1)) →
  (∀ f ∈ NewForms₂ p N (d ^ p ^ m), (∀ A ∈ LayerVertexGroups G O, ∀ x ∈ A, f x = 0) → f = 0) → (∀ f, (∀ x ∈ D, (ϖ f).1 x = f.1 x) ∧ ∀ A ∈ OtherVertexGroups G O D, ∀ x ∈ A, (ϖ f).1 x = 0) → (∀ᶠ e in 𝓝 1, CommutesWithMap ϖ (α e)) → CommutesWithMap ϖ (α s) →
    (∀ T, (∀ᶠ e in 𝓝 1, CommutesWithMap T (α e)) → CommutesWithMap T (MulAut.conj d) → CommutesWithMap T (α (s ^ b)) → Commute T ϖ) → ProjectorCommutes G D α ψ b
def J3 : Prop := Z.A0 fun p _ _ _ _ Ω _ E _ _ _ _ _ _ _ _ X => ∀ ι : Ω →+* Qb p, (∀ σ τ : padicAbsGaloisGroup p, (∀ y, σ (ι y) = τ (ι y)) → σ = τ) ∧ ∀ V : OpenSubgroup E, ∃ (Γ : Type) (_ : Group Γ) (_ : TopologicalSpace Γ) (_ : IsTopologicalGroup Γ) (f : Γ →* E)
  (π : Γ →* RingAut (Qb p)), Continuous f ∧ (∀ z, IsOpen {γ | π γ z = z}) ∧ (∀ e (τ : RingAut (Qb p)), (∃ γ, f γ = e ∧ π γ = τ) ↔ e ∈ V ∧ ∀ y, ι (X.π e y) = τ (ι y)) ∧
    ∀ U ∈ 𝓝 (1 : Γ), f '' U ∈ 𝓝 1 ∧ ∃ U' ∈ 𝓝 (1 : E), ∃ J : Finset (Qb p), ∀ γ, f γ ∈ U' → (∀ z ∈ J, π γ z = z) → γ ∈ U
def J4 : Prop := Z.A0 fun p _ _ n _ Ω P E _ _ _ _ _ _ _ _ X => n = 0 → LocalExtensionCondition X → ∀ (ι : Ω →+* Qb p) (α : E →* MulAut P) (N : Subgroup P) (z : P) (Γ : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] (f : Γ →* E) (π : Γ →* RingAut (Qb p))
  (g : Γ →* End ℚ_[p] (NewForms₂ p N z)) ζ, (∀ e q, X.j (α e q) = e * X.j q * e⁻¹) → IsOpen (N : Set P) → z ^ p ∈ N → Continuous f → (∀ z, IsOpen {γ | π γ z = z}) → (∀ γ y, ι (X.π (f γ) y) = π γ (ι y)) → (∀ γ, ∀ x ∈ N, α (f γ) x ∈ N) →
    (∀ γ v, (g γ v).1 ∘ α (f γ) = v) → f ζ = X.j z → π ζ = 1 → IsCutOutOfCurves₂ π g
def OfJ : Prop := (PointsToValuations → J1) ∧ (Z.MotivesForAllPartsOverLargerConstants → CutOutDescentToPadics → J4) ∧ (MR' → J0 → J1 → J2 → J3 → J4 → L7 → L8 → AllTailsAndMotivesGiveMember)
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S
