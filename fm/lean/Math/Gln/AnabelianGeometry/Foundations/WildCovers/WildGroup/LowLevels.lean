import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.WildGroup.Eigenspaces

open Matrix

namespace PadicSections
namespace Y

open PadicSections.B

noncomputable def PrimitiveEigenspaceSum {p : ℕ} [Fact p.Prime] {g : ℕ} (q m : ℕ)
    (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (ζ : PadicAlgCl p) :
    Submodule (PadicAlgCl p) (Fin g × Bool → PadicAlgCl p) :=
  ⨆ j : {j : ZMod (q ^ m) // IsUnit j}, DeckEigenspace Dt ζ j.1.val

def WildGroupTrivialOnLowLevels {p : ℕ} [Fact p.Prime] {g : ℕ} {k : Type} [Field k]
    (ρ : AbsGaloisGroup k →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (q m m0 : ℕ)
    (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (ζ : PadicAlgCl p)
    (P : Subgroup (AbsGaloisGroup k)) : Prop :=
  ∀ j : ZMod (q ^ m), ¬ W_high q m m0 j → ∀ v, PadicAlgClMatrix Dt *ᵥ v = ζ ^ j.val • v →
    ∀ σ : P, PadicAlgClMatrix (ρ σ) *ᵥ v = v

def WildGroupKummerCharacters {p : ℕ} [Fact p.Prime] {g : ℕ} {k : Type} [Field k]
    (ρ : AbsGaloisGroup k →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (χ : AbsGaloisGroup k →* ℤ_[p]ˣ)
    (q m : ℕ) (P : Subgroup (AbsGaloisGroup k)) (d : ℕ) (κ : Fin d → (P →* (PadicAlgCl p)ˣ)) : Prop :=
  (ρ '' (P : Set (AbsGaloisGroup k))).Finite ∧ Nat.Coprime (Nat.card (ρ '' (P : Set (AbsGaloisGroup k)))) p ∧
  (∀ σ : P, χ σ = 1) ∧ ∀ i σ, (κ i σ) ^ (q ^ m) = 1

def ActsAsScalarOnPrimitivePart {p : ℕ} [Fact p.Prime] {g : ℕ} {k : Type} [Field k]
    (ρ : AbsGaloisGroup k →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (χ : AbsGaloisGroup k →* ℤ_[p]ˣ)
    (q m : ℕ) (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (ζ : PadicAlgCl p) : Prop :=
  ∃ h : AbsGaloisGroup k, (∃ M, ρ h = 1 + (p : ℤ_[p]) • M) ∧
    ((χ h : ℤ_[p]) - 1) ∈ Ideal.span {(p : ℤ_[p])} ∧ χ h ≠ 1 ∧
    ∃ al : PadicAlgCl p, al ^ 2 = L9_toΩ (χ h : ℤ_[p]) ∧
      ∀ v ∈ PrimitiveEigenspaceSum q m Dt ζ, PadicAlgClMatrix (ρ h) *ᵥ v = al • v

def PrimitiveScalarLogarithm : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (k : Type) [Field k]
    (ρ : AbsGaloisGroup k →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (χ : AbsGaloisGroup k →* ℤ_[p]ˣ)
    (q m : ℕ) (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (ζ : PadicAlgCl p),
    p ≠ 2 → ActsAsScalarOnPrimitivePart ρ χ q m Dt ζ →
    ∃ (h₀ : AbsGaloisGroup k) (A₀ : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]), IsFirstOrderLogarithm ρ h₀ A₀ ∧
      ∃ c : ℤ_[p], c ≠ 0 ∧ ∀ u, L9_ext u ∈ PrimitiveEigenspaceSum q m Dt ζ → A₀ *ᵥ u = c • u

theorem primitiveSubmodule_le_primitiveEigenspaceSum {p : ℕ} [Fact p.Prime] {g : ℕ} {q m m0 d : ℕ} (hq : q.Prime) (hm : 1 ≤ m)
    (hm0 : m0 ≤ m) {Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]} {ζ : PadicAlgCl p}
    {w : ZMod (q ^ m) → Fin d → (Fin g × Bool → PadicAlgCl p)}
    (hw : ∀ (j : ZMod (q ^ m)) (i : Fin d), W_high q m m0 j →
      PadicAlgClMatrix Dt *ᵥ w j i = ζ ^ j.val • w j i) :
    PrimitiveSubmodule q m d w ≤ PrimitiveEigenspaceSum q m Dt ζ := by
  unfold PrimitiveSubmodule
  rw [Submodule.span_le]
  rintro _ ⟨⟨j, i⟩, rfl⟩
  have h1 : w j.1 i ∈ DeckEigenspace Dt ζ j.1.val := by
    unfold DeckEigenspace
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
    exact hw j.1 i (W_high_of_unit hq hm hm0 j.2)
  exact (le_iSup (fun j : {j : ZMod (q ^ m) // IsUnit j} => DeckEigenspace Dt ζ j.1.val) j) h1

theorem exists_wildEigenlines (hLA : DeckEigenspaceLines) (hSS : PrimitiveScalarLogarithm) {p : ℕ} [Fact p.Prime] {g : ℕ}
    {k : Type} [Field k] {ρ : AbsGaloisGroup k →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]}
    {χ : AbsGaloisGroup k →* ℤ_[p]ˣ} {q m m0 : ℕ} {Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]}
    {ζ : PadicAlgCl p} {P : Subgroup (AbsGaloisGroup k)} {d : ℕ} {κ : Fin d → (P →* (PadicAlgCl p)ˣ)}
    (hp2 : p ≠ 2) (hq : q.Prime) (hq2 : q ≠ 2) (hqp : q ≠ p) (hm0 : 1 ≤ m0) (hm0m : m0 ≤ m)
    (hpq : (p : ZMod q) = -1) (hDt1 : Dt ^ (q ^ m) = 1) (hDt2 : ∀ γ, Dt * ρ γ = ρ γ * Dt)
    (hζ : IsPrimitiveRoot ζ (q ^ m)) (hE : DeckEigenspaceLevelDimension q m m0 d Dt ζ)
    (hR : DeckEigenspaceReduction ρ q m m0 Dt ζ P d κ) (hLow : WildGroupTrivialOnLowLevels ρ q m m0 Dt ζ P)
    (hG : WildGroupKummerCharacters ρ χ q m P d κ) (hS : ActsAsScalarOnPrimitivePart ρ χ q m Dt ζ) :
    ∃ w, WildEigenlines p g k ρ χ q m m0 Dt ζ P d κ w := by
  obtain ⟨w, hw1, hw2, hw3, hw4, hw5⟩ := hLA p g k ρ q m m0 Dt ζ P d κ hq hm0 hm0m hDt1 hDt2 hζ hE hR
  obtain ⟨hfin, hcop, hχ, hκ⟩ := hG
  obtain ⟨h₀, A₀, hA, c, hc, hcs⟩ := hSS p g k ρ χ q m Dt ζ hp2 hS
  have hle := primitiveSubmodule_le_primitiveEigenspaceSum hq (le_trans hm0 hm0m) hm0m hw1
  exact ⟨w, hq, hq2, hqp, hm0, hm0m, hpq, hDt1, hDt2, hζ, hw1, hw2, hw3, hw4, hw5, hLow, hκ,
    hfin, hcop, hχ, h₀, A₀, hA, c, hc, fun u hu => hcs u (hle hu)⟩

end Y
end PadicSections
