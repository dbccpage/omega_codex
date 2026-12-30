import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part05

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.E
open Filter ProPGrothendieck.CurveTowers ProPGrothendieck.SurfaceActionWeightCriterion Multiplicative Module Polynomial
open ProPGrothendieck.IR (ContinuousTwistedCocycles TwistedCoboundaries ActsIrreduciblyOnLayer DetectsOrderPTranslations cs)
section
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G]
def IsCommutatorLine (μ : G → ℤ_[p]) (C s : ℕ) (B : Subgroup G) (d : G → ZMod p) : Prop := B.Normal ∧ (∀ b ∈ B, ∀ b' ∈ B, d (b * b') = d b + d b') ∧ (∀ g ∉ B, ∃ b ∈ B, d (g * b * g⁻¹) ≠ d b) ∧ ∃ a : G → ℤ_[p], (∃ x ∈ commutator G, ¬ (p : ℤ_[p]) ^ C ∣ a x) ∧
  ∀ x ∈ commutator G, (x ∈ B ↔ (p : ℤ_[p]) ^ s ∣ a x) ∧ ∀ g, (p : ℤ_[p]) ^ s ∣ a (g * x * g⁻¹) - μ g * a x ∧ (g ∈ commutator G → (p : ℤ_[p]) ^ s ∣ a (g * x) - a g - a x)
def MatchesClassValues [TopologicalSpace G] (T : Set (G → G)) (s : G → G) (ψ : G →* ℂ_[p]) : Prop := ∃ R : Set (G × G), (∀ z ∈ R, ψ z.2 = 1 ∧ ψ (s z.1) = 1 ∧ ∀ c ∈ ContinuousTwistedCocycles ψ, c (s z.1) = c z.2) ∧ (∃ c ∈ ContinuousTwistedCocycles ψ, ∃ z ∈ R, c z.2 ≠ 0) ∧
  ∀ k ∈ T, ∃ u u', ∀ z ∈ R, (u * k z.1 * u⁻¹, u' * k z.2 * u'⁻¹) ∈ R
end
def IntersectingLines : Prop := ∀ (p C : ℕ) [Fact p.Prime] (G : Type) [Group G] (μ μ' : G → ℤ_[p]), (∃ᶠ s in atTop, ∃ B B' d d', IsCommutatorLine μ C s B d ∧ IsCommutatorLine μ' C s B' d' ∧ ∀ b ∈ B ⊓ B', d b = d' b) → μ = μ'
def LinesConclusion : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] (κ : D →* MulAut Y.Q) (U : OpenSubgroup D) (e m : ℕ) (τ : U.toSubgroup →* Matrix (Fin e) (Fin e) ℤ_[p])
  (s : MulAut Y.Q) (P : Subgroup U.toSubgroup), (Continuous fun z : D × Y.Q => κ z.1 z.2) → MulAut.conj.range ≤ κ.range → ActsIrreduciblyOnLayer p (cs κ.range) ⊤ → DetectsOrderPTranslations p (cs κ.range) ⊤ → Continuous τ → m ≠ 0 → Continuous s → (∀ g ∈ τ.ker, g ^ m ∈ P) →
  (∀ l : Y.Q →* Multiplicative ℤ_[p], Continuous l → ∀ y, (p : ℤ_[p]) ^ 2 ∣ (l (s y)).toAdd - (l y).toAdd) → CurveTowers.ContainsCharacterBall p (MatchesClassValues ((κ ·.1) '' (P : Set U.toSubgroup)) s) → ∀ c ∈ ContinuousTwistedCocycles (1 : Y.Q →* ℂ_[p]), ∀ y, c (s y) = c y
section
variable {l : ℕ} [Fact l.Prime] {Λ I X : Type} [AddCommGroup Λ] [Module ℤ_[l] Λ] [Fintype I] (p a : ℕ) (b : LinearMap.BilinForm ℤ_[l] Λ) (z : End ℤ_[l] Λ)
def IsLatticeIsometry (g : (End ℤ_[l] Λ)ˣ) : Prop := ∀ v w, b (g.1 v) (g.1 w) = b v w
def TwistsEndomorphism (e : End ℤ_[l] Λ) (θ : (End ℤ_[l] Λ)ˣ) : Prop := IsLatticeIsometry b θ ∧ Commute θ.1 e ∧ θ * z = z ^ a * θ
def IsOrthogonalLineBlocks (e : I → End ℤ_[l] Λ) (x : I → X) : Prop := ∑ i, e i = 1 ∧ ∀ i, Commute z (e i) ∧ finrank ℤ_[l] (e i).range = p - 1 ∧ (∃ θ, TwistsEndomorphism a b z (e i) θ) ∧ ∀ j, (i ≠ j → e i * e j = 0 ∧ ∀ v w, b (e i v) (e j w) = 0) ∧ (x i = x j → ∃ g, IsLatticeIsometry b g ∧ g * e i = e j * g)
end
def MultipliersEvenOrder : Prop := ∀ (p l a : ℕ) [Fact l.Prime] (Λ I X I' X' : Type) [AddCommGroup Λ] [Module ℤ_[l] Λ] [Module.Free ℤ_[l] Λ] [Module.Finite ℤ_[l] Λ] [Fintype I] [Fintype I'] (b : LinearMap.BilinForm ℤ_[l] Λ) z e (x : I → X) e' (x' : I' → X'),
  p.Prime → l ≠ p → orderOf (a : ZMod p) = p - 1 → b.Nondegenerate → aeval z (cyclotomic p ℤ) = 0 → (∀ v w, b (z v) (z w) = b v w) → IsOrthogonalLineBlocks p a b z e x → IsOrthogonalLineBlocks p a b z e' x' →
  (∀ (S : Set X) (S' : Set X'), (x ⁻¹' S).ncard = (x' ⁻¹' S').ncard → x ⁻¹' S = ∅ ∨ x ⁻¹' S = Set.univ) → ∀ i j θ θ' (f : End ℤ_[l] Λ), ∀ υ ≠ 0, TwistsEndomorphism a b z (e i) θ → TwistsEndomorphism a b z (e j) θ' → e j * f * e i = f → Commute f z → f * θ = θ' * f →
    (∀ v w, b (f v) (f w) = υ * b (e i v) (e i w)) → Even υ.valuation
def ThirdPartFirstStatement : Prop := ∀ (p : ℕ) [Fact p.Prime], ∀ υ > (0 : ℚ), ∀ a : ℚ_[p], a ^ 2 = υ → (∀ l, l.Prime → l ≠ p → Even (padicValRat l υ)) → ∃ r : ℚ, a = r
def OfE : Prop := IR.NormalSubgroupsSpanEqually → IR.B1 → IR.T3 → CurveTowers.CharacterBallsDense → LinesConclusion
end ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.E
