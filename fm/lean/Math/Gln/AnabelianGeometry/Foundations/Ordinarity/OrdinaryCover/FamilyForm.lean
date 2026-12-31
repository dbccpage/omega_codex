import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.OrdinaryCover.TraceStatements
import Gln.AnabelianGeometry.Foundations.Ordinarity.Characters.WeilPairingCharacters

universe u

namespace PadicSections
namespace O
open PadicSections.B

variable (q : ℕ)

def EigenclassTraceFormula : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → g < (q : ℤ) →
    ∀ (m : FrobeniusModel q k F) (N : ℕ) (M : HDiv k F) (hMd : M.deg = 0), 0 < N → N.Coprime q →
      N • M ∈ Prin k F → m.InKer M → M ∉ Prin k F → Pic0ClassOfDegZero M hMd ∈ m.A →
      m.cCoef g (m.ch M) ≠ 0 → CartierInjectiveOnOrbit (k := k) q M

def EigenclassExistence : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → 2 * g + 1 < (q : ℤ) → NoFunctionDegreeLeTwo k F →
    ∀ (_ : FrobeniusModel q k F) (r : ℕ) (β : Fin r → ConstantPreservingAut₃ k F) (κ : Fin r → ℕ),
      (∀ i c, (β i).σ (algebraMap k F c) = algebraMap k F (c ^ (q ^ κ i))) →
      (∀ i, κ i = 0 → ∃ x : F, (β i).σ x ≠ x) →
    ∃ (m : FrobeniusModel q k F) (N : ℕ) (M : HDiv k F) (hMd : M.deg = 0), 1 < N ∧ N.Coprime (2 * q) ∧
      N • M ∈ Prin k F ∧ (∀ n : ℕ, 0 < n → n < N → n • M ∉ Prin k F) ∧ m.InKer M ∧
      Pic0ClassOfDegZero M hMd ∈ m.A ∧ m.cCoef g (m.ch M) ≠ 0 ∧
      ∀ (i : Fin r) (f : F), f ≠ 0 → IsDivOf k F f (N • M) →
        ¬ ∃ h : F, (β i).σ f = f ^ (q ^ κ i) * h ^ N

theorem ordinaryClassFamily_of_eigenclass (hMo : FiniteFieldModelExists.{u} q) (hEx : EigenclassExistence.{u} q)
    (hTr : EigenclassTraceFormula.{u} q) : OrdinaryClassFamily.{u} q := by
  intro k F _ _ _ _ _ hq hk hF g hg hg2 hgq hnd r β κ hβ hβ1
  obtain ⟨m0⟩ := hMo k F hq hk hF
  obtain ⟨m, N, M, hMd, hN1, hNc, hNP, hmin, hker, hA, hc, hβ'⟩ :=
    hEx k F hq hk hF g hg hg2 hgq hnd m0 r β κ hβ hβ1
  obtain ⟨f, hf0, hf⟩ := hNP
  have hMP : M ∉ Prin k F := fun h => hmin 1 one_pos hN1 (by rwa [one_smul])
  have hJJ := hTr k F hq hk hF g hg hg2 (by omega) m N M hMd (by omega)
    (Nat.Coprime.coprime_dvd_right (dvd_mul_left q 2) hNc) ⟨f, hf0, hf⟩ hker hMP hA hc
  exact ⟨N, M, f, hN1, hNc, hMd, hf0, hf, hmin, hJJ, fun i => hβ' i f hf0 hf⟩

end O
end PadicSections
