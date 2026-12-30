module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.Statements.Effective
public import Gln.AbcConjecture.NumberFields.ThetaHeights.Statements.JetSections

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial

namespace Cone

variable (𝒞 : Cone)

def SizeAtMost (s : ℕ) : Prop :=
  ∃ (gens : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) (q : 𝒞.η → Polynomial (MvPolynomial 𝒞.θ ℤ)),
    Ideal.span (gens : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) = 𝒞.I ∧ gens.card ≤ s ∧
    (∀ G ∈ gens, G.totalDegree ≤ s ∧ ∀ a, |G.coeff a| ≤ s) ∧
    (∀ y, (q y).Monic ∧ (q y).eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ 𝒞.I ∧
      (q y).natDegree ≤ s ∧
      ∀ k, ((q y).coeff k).totalDegree ≤ s ∧ ∀ a, |((q y).coeff k).coeff a| ≤ s) ∧
    Fintype.card 𝒞.θ ≤ s ∧ Fintype.card 𝒞.η ≤ s ∧ Fintype.card 𝒞.Φ ≤ s ∧ Fintype.card 𝒞.A ≤ s ∧
    (∀ y, 𝒞.wt y ≤ s) ∧ 𝒞.k₁ ≤ s ∧
    (∀ f, (𝒞.W f).totalDegree ≤ s ∧ ∀ a, |(𝒞.W f).coeff a| ≤ s) ∧
    (∀ α, (𝒞.Δ α).totalDegree ≤ s ∧ ∀ a, |(𝒞.Δ α).coeff a| ≤ s) ∧
    (∀ α i, (𝒞.eqn α i).totalDegree ≤ s ∧ ∀ a, |(𝒞.eqn α i).coeff a| ≤ s)

def SectionsWith (g e b : ℕ) (p₀ : ℕ → ℕ) : Prop :=
  ∀ d : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ d < p →
    ∀ x : Fin d → Pt p (𝒞.θ ⊕ 𝒞.η) (JetTheory.Kb p), (∀ j, 𝒞.IsPoint (x j)) →
      ∃ P : 𝒞.Φ → O (JetTheory.Kb p) 𝒞.depth,
        (∀ f, (P f).IsWeightedHomogeneous (fun v => 𝒞.weight v.1.1 * p ^ v.1.2) (p * e + b) ∧
          (P f).totalDegree ≤ p * (e + 1) ∧ weightedTotalDegree (fun v => v.1.2) (P f) ≤ g) ∧
        (∀ j, ∃ f, ev (JetTheory.Kb p) _ (x j) (P f) ≠ 0) ∧
        ∀ (S : Type) [CommRing S] [Algebra (JetTheory.Kb p) S] (y : Pt p (𝒞.θ ⊕ 𝒞.η) S),
          𝒞.IsPoint y →
          (∀ f f', (aeval y (𝒞.W f')).coeff 0 ^ (p * g) * ev (JetTheory.Kb p) _ y (P f) =
            (aeval y (𝒞.W f)).coeff 0 ^ (p * g) * ev (JetTheory.Kb p) _ y (P f')) ∧
          ∀ f (t : WittVector p S), t.coeff 0 = 1 →
            ev (JetTheory.Kb p) _ (fun l => t ^ 𝒞.weight l * y l) (P f) =
              ev (JetTheory.Kb p) _ y (P f)

theorem sections_of_sectionsWith {g e b : ℕ} {p₀ : ℕ → ℕ} (h : 𝒞.SectionsWith g e b p₀) :
    𝒞.Sections g e b := fun d => ⟨p₀ d, fun p _ hp => h d p hp⟩

end Cone

def ThetaSectionWith (M₀ : ℕ → ℕ) (s b : ℕ → ℕ → ℕ) (p₀ : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 2 ≤ g → 0 < M₀ g ∧ ∀ M : ℕ, 0 < M → M₀ g ∣ M →
    ∃ 𝒞 : Cone, 𝒞.IsTheta g M ∧ 𝒞.SizeAtMost (s g M) ∧
      𝒞.SectionsWith g (g * frameDegree g - 2) (b g M) (p₀ g M)

def ThetaSectionEff : Prop :=
  ∃ (M₀ : ℕ → ℕ) (s b : ℕ → ℕ → ℕ) (p₀ : ℕ → ℕ → ℕ → ℕ),
    Computable M₀ ∧ Computable₂ s ∧ Computable₂ b ∧
      Computable (fun x : ℕ × ℕ × ℕ => p₀ x.1 x.2.1 x.2.2) ∧ ThetaSectionWith M₀ s b p₀

theorem thetaSection_of_with {M₀ : ℕ → ℕ} {s b : ℕ → ℕ → ℕ} {p₀ : ℕ → ℕ → ℕ → ℕ}
    (h : ThetaSectionWith M₀ s b p₀) : ThetaSection := by
  intro g hg
  obtain ⟨hpos, h'⟩ := h g hg
  refine ⟨M₀ g, hpos, fun M hM hdvd => ?_⟩
  obtain ⟨𝒞, hθ, -, hS⟩ := h' M hM hdvd
  exact ⟨𝒞, b g M, hθ, 𝒞.sections_of_sectionsWith hS⟩


def FrameAlgebraicWith (M₀ : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 2 ≤ g → 0 < M₀ g ∧ ∀ M : ℕ, 0 < M → M₀ g ∣ M → FrameAlgebraic g M

theorem frameAlgebraicOut_of_with {M₀ : ℕ → ℕ} (h : FrameAlgebraicWith M₀) : FrameAlgebraicOut :=
  fun g hg => ⟨M₀ g, (h g hg).1, (h g hg).2⟩

end AbcNumberFields.ThetaHeights
