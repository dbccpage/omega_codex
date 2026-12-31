import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.ClosedFormDecomposition
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Norm.Main

noncomputable section

namespace FormsAsCovers.Infinity.Exact
open Newton Thom Filter Topology
open FormsAsCovers.Infinity.Norm (Jet Atlas Setup Line Term)
open Capelli (Mat HasCharacter)

variable {P : Type} {Y : Tests.Space P} {n m : ℕ} {F : Setup Y} {y₀ : ℝ}

def IsGreen (A : Atlas n F.toFibre) (L : Line F) (D : P → ℝ) (m : ℕ) (w : Point n → Jet n) : Prop :=
  ∃ (J : Type) (_ : Countable J) (G : J → List (Term F (m + 1))) (c : J → ℝ), A.Expands L D G c w

def GivesTest (A : Atlas n F.toFibre) (L : Line F) (D : P → ℝ) (m : ℕ) (w : Point n → Jet n) : Prop :=
  ∃ (J : Type) (_ : Countable J) (G : J → List (Term F (m + 1))) (c : J → ℝ), A.Expands L D G c w ∧ ∃ B : ℝ,
    ∀ᶠ T in F.theories, ∀ b χ, T.IsTest (T.LiesOn D) b χ → ∃ t, L.Glues D T (Atlas.degree L G T χ) t ∧ T.IsTest (T.LiesOn D) (B * b) t

section
variable {A : Atlas n F.toFibre} {L : Line F} {D : P → ℝ} {v w : Point n → Jet n}

theorem IsGreen.congr (h : IsGreen A L D m v) (e : ∀ x ∈ A.points D, v x = w x) : IsGreen A L D m w :=
  let ⟨J, i, G, c, h⟩ := h; ⟨J, i, G, c, h.1, h.2, fun x m => e x m ▸ h.3 x m⟩

theorem IsGreen.add (h : IsGreen A L D m v) (k : IsGreen A L D m w) : IsGreen A L D m (v + w) :=
  let ⟨_, _, _, _, h⟩ := h; let ⟨_, _, _, _, k⟩ := k; ⟨_, inferInstance, _, _, h.add k⟩

theorem isGreen_of_limit (h : A.Limit D (m + 1) w) (z : F.Concave D) : IsGreen A L D m w :=
  let ⟨G, c, _, e⟩ := h.exists_expands L z; ⟨_, inferInstance, G, c, e⟩

theorem IsGreen.givesTest (h : IsGreen A L D m w) (z : F.Concave D) (closed : ∀ x ∈ A.points D, (w x).2 = 0) : GivesTest A L D m w := by
  obtain ⟨J, i, G, c, e⟩ := h
  refine ⟨J, i, G, c, e, (∑' j, c j) * 4 ^ F.C, ?_⟩
  filter_upwards [e.exists_glues z.div z.nonneg closed, e.1.isTest, L.eventually_isTest z] with T glue all bound b χ t
  obtain ⟨r, g⟩ := glue b χ t
  exact ⟨r, g, (bound _ _ _ g (all b χ t).2).of_le (by linarith)⟩

end

def closedForm (V : Forms (m + 2)) (x : Point (m + 2)) : Jet (m + 2) :=
  ∑' j, jetOf x ((scale j : ℂ) • (newtonTerm V j + d₁ (d₂ (primitive (newtonTerm V j)))))

def farPart (V : Forms (m + 2)) (x : Point (m + 2)) : Jet (m + 2) := ∑' j, jetOf x ((scale j : ℂ) • Thom.harmonic (newtonTerm V j))

theorem givesTest {A : Atlas (m + 2) F.toFibre} (h : A.WeakAtlasBound y₀) : ∀ᶠ a in atTop, ∀ N, ∀ᶠ k in atTop, ∀ {ht : Mat (m + 2) → ℝ} {μ f D b},
    IsModerate N ht → (∀ g, 0 < ht g) → HasCharacter μ f → BoundedBy ht f → Reduces A.Γ ht a → Inside A y₀ D → (∀ γ ∈ A.Γ, Fixes γ f) → b ≠ 0 →
    F.Concave D → ∀ L : Line F, IsGreen A L D m (farPart (seed μ k b (W f))) → GivesTest A L D m (closedForm (seed μ k b (W f))) := by
  filter_upwards [closed_limit h] with a l N
  filter_upwards [l N] with k l ht μ f D b mod p ch bd red ins fix ne z L far
  obtain ⟨v, w, lim, s⟩ := l mod p ch bd red ins fix ne _ rfl
  replace s (x) (m : x ∈ A.points D) := s x (by have := A.ne m.1; first | exact ⟨this.1, this.2.2⟩ | exact ⟨this.2.2, this.1⟩)
  exact (((far.congr fun x m => (s x m).1.tsum_eq).add (isGreen_of_limit lim z)).congr (w := closedForm _)
    fun x m => (s x m).2.1.tsum_eq.symm).givesTest z fun x m => (congrArg Prod.snd (s x m).2.1.tsum_eq).trans (s x m).2.2

end FormsAsCovers.Infinity.Exact
