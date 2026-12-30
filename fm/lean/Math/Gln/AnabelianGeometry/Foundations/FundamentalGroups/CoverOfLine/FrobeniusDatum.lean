import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CoverOfLine.Statement

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

open B HR

def frobeniusDatumTransport : Prop :=
  ∀ (l p : ℕ) (k k1 : Type) [Field k] [Field k1], IsAlgClosed k → 0 < p →
  ∀ (th : k1 ≃+* k) {n n1 : ℕ} (b : Fin n → Option k) (b1 : Fin n1 → Option k1) (z : MarkedLineTower l b)
    (Th : MarkedLineTower l b1 ≃+* MarkedLineTower l b), (∀ c : k1, Th (cM l b1 c) = cM l b (th c)) → Th (tM l b1) = z →
  ∀ Ad : MarkedLineGaloisGroup l b1 ≃ₜ* lineCoverFixingSubgroup l b z,
    (∀ (σ : MarkedLineGaloisGroup l b1) (x : MarkedLineTower l b), ((Ad σ : MarkedLineGaloisGroup l b) x) = Th (σ (Th.symm x))) →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (F F1 : Subgroup E),
    F1 ≤ F → ∀ al : MarkedLineGaloisGroup l b ≃ₜ* F, (∀ σ, σ ∈ lineCoverFixingSubgroup l b z ↔ ((al σ : F) : E) ∈ F1) →
  ∀ (d f : ℕ) (ph : MarkedLineTower l b ≃+* MarkedLineTower l b) (e : E), FixesLineCoordinate l b ph → ActsAsPowOnConstants l b (p ^ d) ph →
    Rel F l b ph al e →
  ∀ δ : MarkedLineGaloisGroup l b, δ ((⇑ph)^[f] z) = z →
  ∃ (al1 : MarkedLineGaloisGroup l b1 ≃ₜ* F1) (ph1 : MarkedLineTower l b1 ≃+* MarkedLineTower l b1),
    (∀ σ, ((al1 σ : F1) : E) = ((al (Ad σ : MarkedLineGaloisGroup l b) : F) : E)) ∧
    (∀ x, ph1 x = Th.symm (δ ((⇑ph)^[f] (Th x)))) ∧
    FixesLineCoordinate l b1 ph1 ∧ ActsAsPowOnConstants l b1 (p ^ (d * f)) ph1 ∧
    Rel F1 l b1 ph1 al1 (((al δ : F) : E) * e ^ f) ∧
    ∀ (W : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS b)) (Z : Subgroup E),
      Z ≤ F → (∀ σ, σ ∈ twStab W ↔ ((al σ : F) : E) ∈ Z) →
      (∀ a, δ ((⇑ph)^[f] a) ∈ W.1 ↔ a ∈ W.1) →
      ((al δ : F) : E) * e ^ f ∈ Subgroup.normalizer (Z : Set E)

def frobeniusPowDegree : Prop :=
  ∀ (p : ℕ) (K : Type) [Field K] (g : HE.GK K) (u : ValuationSubring (HE.Cl K)) (d f : ℕ),
    1 ≤ f → HE.Fr p g u d → HE.Fr p (g ^ f) u (d * f)

def moebiusFixedCommute : Prop :=
  ∀ (M : Type) [Field M] (ps : M ≃+* M) (m : Fin 2 → Fin 2 → M) (s z : M),
    m 0 0 * m 1 1 - m 0 1 * m 1 0 ≠ 0 → (∀ i j, ps (m i j) = m i j) →
    s * (m 1 0 * z + m 1 1) = m 0 0 * z + m 0 1 → ps s = s → ps z = z

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
