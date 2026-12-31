import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeights.Statements.ComplexBases
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.SenTheory.Lemmas.Part16

noncomputable section
namespace ProPGrothendieck.SO.S
open Filter Topology Matrix IntermediateField AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.SO.F
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
section
variable (p : ℕ) [Fact p.Prime] {K Ω E : Type} [Field K] [Field Ω] [Algebra K Ω] (A : Finset Ω) [Group E] [TopologicalSpace E] (ϖ : E →* (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω)) (D : Subgroup E)
def IsInertiaAtClosedPoint (s : Ω ≃ₐ[adjoin K (A : Set Ω)] Ω) : Prop := ∃ m : Ideal (integralClosure (Algebra.adjoin K (A : Set Ω)) Ω), m.IsMaximal ∧ ∀ y z, z.1 = s y.1 → z - y ∈ m
def HasOpenGeometricImage : Prop := Continuous ϖ ∧ IsOpen (ϖ.range : Set (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω)) ∧ IsClosed (D : Set E) ∧ D.Normal ∧ D.map ϖ ≤ Ge _ ∧ (D.map ϖ).relIndex (Ge _) ≠ 0
variable {p} in
def IsCoverHomologyQuotient {n : ℕ} (μ : E →* Matrix (Fin n) (Fin n) ℚ_[p]) : Prop := Continuous μ ∧ ∃ (P : OpenNormalSubgroup E) (f : E → Fin n → ℚ_[p]), ContinuousOn f ↑(D ⊓ P.toSubgroup) ∧ Submodule.span ℚ_[p] (f '' ↑(D ⊓ P.toSubgroup)) = ⊤ ∧
  ∀ d ∈ D ⊓ P.toSubgroup, (∀ d' ∈ D ⊓ P.toSubgroup, f (d * d') = f d + f d') ∧ (∀ e, f (e * d * e⁻¹) = μ e *ᵥ f d) ∧ (IsInertiaAtClosedPoint A (ϖ d) → f d = 0)
abbrev cy (e : E) : ℤ_[p]ˣ := cyclotomicCharacter Ω p (ϖ e).toRingEquiv
end
def ForallOpenImageExtensions (T : ∀ (p : ℕ) [Fact p.Prime] (K Ω E : Type) [Field K] [Field Ω] [Algebra K Ω] (A : Finset Ω) [Group E] [TopologicalSpace E], (E →* (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω)) → Subgroup E → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω E : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (A : Finset Ω) [Algebra.IsAlgebraic (adjoin K (A : Set Ω)) Ω] [Group E] [TopologicalSpace E] [MeasureValuedCocycles.Pf E] ϖ D,
    p ≠ 2 → IR.SingleIrreducibleLayer.IsFiniteOverPurelyTranscendental₂ K → Algebra.trdeg K Ω = 1 → HasOpenGeometricImage A ϖ D → T p K Ω E A ϖ D
def InvariantFormsVanish : Prop := ForallOpenImageExtensions fun p _ _ _ E _ _ _ A _ _ ϖ D => ∀ n (μ : E →* Matrix (Fin n) (Fin n) ℚ_[p]), IsCoverHomologyQuotient A ϖ D μ → (∀ᶠ e in 𝓝 1, μ e = 1) → n = 0
def HodgeTateWeightsZeroOne₂ : Prop := ForallOpenImageExtensions fun p _ K Ω E _ _ _ A _ _ ϖ D => ∀ n (μ : E →* Matrix (Fin n) (Fin n) ℚ_[p]) (ι : algebraicClosure K Ω →+* PadicAlgCl p), IsCoverHomologyQuotient A ϖ D μ → FiniteDimensional ℚ_[p] (adjoin ℚ_[p] (Set.range fun c : K => ι (algebraMap _ _ c))) →
  ∃ (H : Subgroup (padicInertiaSubgroup p)) (ν : H →* Matrix (Fin n) (Fin n) ℚ_[p]) (Θ : _) (U : OpenSubgroup E), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ Continuous ν ∧ SurfaceGroupOuterActions.IsSenOperator ν Θ ∧ Θ * Θ = Θ ∧
    ∀ e ∈ U, ∀ h : H, (∀ y z : algebraicClosure K Ω, z.1 = ϖ e y → ι z = h.1.1 (ι y)) → μ e = ν h
def NN : Prop := ForallOpenImageExtensions fun p _ _ _ E _ _ _ A _ _ ϖ D => ∀ n (μ : E →* Matrix (Fin n) (Fin n) ℚ_[p]), IsCoverHomologyQuotient A ϖ D μ → (∀ᶠ e in 𝓝 1, IsNilpotent (μ e - ((cy p A ϖ e : ℤ_[p]) : ℚ_[p]) • 1)) → ∀ᶠ e in 𝓝 1, μ e = ((cy p A ϖ e : ℤ_[p]) : ℚ_[p]) • 1
def RepresentationFamilyStatement : Prop := ForallOpenImageExtensions fun p _ _ _ E _ _ _ A _ _ ϖ D => ∀ (n : ℕ → ℕ) (μ : ∀ i, E →* Matrix (Fin (n i)) (Fin (n i)) ℚ_[p]) (P : OpenSubgroup E), (∀ i, IsCoverHomologyQuotient A ϖ D (μ i) ∧ (∀ e, Tendsto (fun k : ℕ => μ i e ^ p ^ k) atTop (𝓝 1)) ∧
  ∀ e ∈ ⁅P.toSubgroup, P.toSubgroup⁆, IsNilpotent (μ i e - 1)) → ∃ (s : E) (φ : ℂ_[p] →+ ℂ_[p]), φ (lm p (zC p (cy p A ϖ s))) = 1 ∧ ∀ i, ∀ z ∈ (lm p (bc (μ i s))).charpoly.roots, φ z = 0 ∨ φ z = 1
def OfG : Prop := (IR.SingleIrreducibleLayer.WeightedBaseCurveCase → InvariantFormsVanish) ∧ (IR.SingleIrreducibleLayer.FiniteOverTranscendentalClosure → IR.SingleIrreducibleLayer.RamifiedPlaceExists → HodgeTateWeightsZeroOne₂ → (G.SPf → NN) ∧ RepresentationFamilyStatement) ∧ (InvariantFormsVanish → NN → RepresentationFamilyStatement → G1)
end ProPGrothendieck.SO.S
