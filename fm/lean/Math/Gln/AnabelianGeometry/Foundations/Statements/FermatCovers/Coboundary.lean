import Gln.AnabelianGeometry.Foundations.Algebra.RamifiedWittVectors.Digits

namespace PadicSections
namespace G
namespace FermatCoverSystems

open OrderBoundAtPoint Matrix

noncomputable section

section
variable (A : FrobeniusPsiRing)
def Cob (x y : A.Γ) : Prop := ∃ z : A.Γˣ, x * A.φ z = y * z
def Sfr (A₀ : FrobeniusPsiRing) (h : A₀.Γ →+* A.Γ) (R₀ : Subring A₀.Γ) (R : Subring A.Γ) : Prop := A₀.IsAdmissibleFrobeniusRing ∧ A₀.Q = A.Q ∧ h A₀.y = A.y ∧ (∀ x, h (A₀.φ x) = A.φ (h x)) ∧ A.π ∣ h A₀.π ∧
  ∃ (e : ℕ) (ε : Fin e → A.Γ), (∀ j, A.φ (ε j) = ε j) ∧ (∀ x, ∃! c : Fin e → A₀.Γ, x = ∑ j, ε j * h (c j)) ∧ ∀ c : Fin e → A₀.Γ, ∑ j, ε j * h (c j) ∈ R ↔ ∀ j, c j ∈ R₀
def Gli (R : Subring A.Γ) (S : A.M) : Prop := HasEntriesInSubring₂ A R S ∧ ∃ (S' : A.M) (k : ℕ), HasEntriesInSubring₂ A R S' ∧ S * S' = A.π ^ k • (1 : A.M)
def Cpr (a : ℕ) (Fr : ℕ → A.M) : A.M := ((List.range a).map fun i => (Fr i).map (⇑A.φ)^[i]).prod
end
def PdA : Prop := ForallCompactRationalPoint fun A R t => ∀ (A₀ : FrobeniusPsiRing) h R₀ (t₀ : A₀.Γ) d d₀ Φ N P b c B (c₀ : A₀.Γˣ), Sfr A A₀ h R₀ R → IsLocalSubringWithParameter A₀ R₀ t₀ → h t₀ = t → IsFrobeniusCompatibleDerivation A d → IsFrobeniusCompatibleDerivation A₀ d₀ → IsIntegralTriangularMatrixData A R Φ P b c B → HasNonOrdinaryTrace A R Φ →
  HasEntriesInSubring₂ A R N → IsHorizontalFrobenius A d Φ N → Cob A c (h c₀) → ∃ (Φ₀ N₀ : A₀.M) (P₀ : A₀.Mˣ) (b₀ : A₀.Γˣ) (B₀ : A₀.Γ) (S : A.M), IsIntegralTriangularMatrixData A₀ R₀ Φ₀ P₀ b₀ c₀ B₀ ∧ HasNonOrdinaryTrace A₀ R₀ Φ₀ ∧ HasEntriesInSubring₂ A₀ R₀ N₀ ∧ IsHorizontalFrobenius A₀ d₀ Φ₀ N₀ ∧
    Gli A R S ∧ Φ * S.map A.φ = S * Φ₀.map h ∧ S.map d + N * S = S * N₀.map h
def PdJ : Prop := ∀ A : FrobeniusPsiRing, A.IsAdmissibleFrobeniusRing → ∀ R t, IsLocalSubringWithParameter A R t → ∀ J : Ideal R, J ≠ ⊥ → (∀ r : R, ∀ h : A.π * r ∈ R, (⟨_, h⟩ : R) ∈ J → r ∈ J) →
  (∀ (c : Fin A.Q → R) (r : R), r ∈ J → (r : A.Γ) = ∑ i, A.φ (c i) * A.y ^ (i : ℕ) → ∀ i, c i ∈ J) → J = ⊤
def PdW : Prop := ForallCompactRationalPoint fun A R _ => A.p ≠ 2 → ∀ (Φ : Fin 3 → A.M) (P : Fin 3 → A.Mˣ) (b c : Fin 3 → A.Γˣ) (B : Fin 3 → A.Γ), (∀ i, IsIntegralTriangularMatrixData A R (Φ i) (P i) (b i) (c i) (B i)) → HasNonOrdinaryTrace A R (Φ 1) → c 0 * c 2 = c 1 ^ 2 →
  Cob A (b 1 * c 1 : A.Γˣ) (b 0 * c 2 : A.Γˣ) ∨ Cob A (b 1 * c 1 : A.Γˣ) (c 0 * b 2 : A.Γˣ)
def PdN : Prop := ForallCompactRationalPoint fun A R _ => ∀ Φ P b c B (κ : Rˣ), IsIntegralTriangularMatrixData A R Φ P b c B → Cob A c ((κ : R) : A.Γ) → ¬ HasNonOrdinaryTrace A R Φ
def PdC : Prop := ∀ A : FrobeniusPsiRing, A.IsAdmissibleFrobeniusRing → A.Q = A.p → A.π = A.p → ∀ R t, IsLocalSubringWithParameter A R t → ∀ (a : ℕ) d (Φ Ψ N : A.M) (P : A.Mˣ) (b c : A.Γˣ) (B : A.Γ), 1 ≤ a → IsFrobeniusCompatibleDerivation A d → (∀ r ∈ R, d r ∈ R) →
  HasEntriesInSubring₂ A R Φ → HasEntriesInSubring₂ A R Ψ → HasEntriesInSubring₂ A R N → Φ * Ψ = A.π ^ a • (1 : A.M) → Φ * (P : A.M).map (⇑A.φ)^[a] = (P : A.M) * !![(b : A.Γ), B; 0, A.π ^ a * c] → (⇑A.ψ)^[a] (B * ((b⁻¹ : A.Γˣ) : A.Γ)) = 0 → B ≠ 0 →
  Φ.map d + N * Φ = (A.π ^ a * A.y ^ (A.p ^ a - 1)) • (Φ * N.map (⇑A.φ)^[a]) → ∃ (T : ℕ → A.Mˣ) (S : A.M) (η : ℕ → A.Γˣ) (v : ℕ),
    (∀ i, HasEntriesInSubring₂ A R (T i : A.M) ∧ HasEntriesInSubring₂ A R (((T i)⁻¹ : A.Mˣ) : A.M) ∧ IsUnit ((T i : A.M) 0 0)) ∧ Gli A R S ∧ Φ * S.map (⇑A.φ)^[a] = S * Cpr A a (fun i => (T i : A.M) * !![1, 0; 0, A.π]) ∧
    (((P⁻¹ : A.Mˣ) : A.M) * ((P : A.M).map d + N * (P : A.M))) 0 1 = A.π ^ v * η 0 ∧ η a = η 0 ∧ A.y * η 1 = A.ψ (A.y * η 0 * c * ((b⁻¹ : A.Γˣ) : A.Γ)) ∧
    (∀ i, 1 ≤ i → i < a → A.y * η (i + 1) = A.ψ (A.y * η i)) ∧ ∀ i, 1 ≤ i → i ≤ a → ∃ r ∈ R,
      A.π ∣ (η i : A.Γ) ^ (A.p * (A.p ^ a - 1)) * b ^ A.p ^ (a - i + 1) - r * (T (i - 1) : A.M) 0 0 ^ (2 * (A.p ^ a - 1)) * c ^ A.p ^ (a - i + 1)
def PdE : Prop := ∀ A : FrobeniusPsiRing, A.IsAdmissibleFrobeniusRing → ∀ d Φ N P b c B η Φ' N' P' b' c' B' η' (S : A.M), IsFrobeniusCompatibleDerivation A d → IsNormalTriangularForm A Φ P b c B → IsNormalTriangularForm A Φ' P' b' c' B' → IsKodairaSpencerForm A d N P B η → IsKodairaSpencerForm A d N' P' B' η' → S.det ≠ 0 →
  Φ * S.map A.φ = S * Φ' → S.map d + N * S = S * N' → ∃ x z : A.Γˣ, (b : A.Γ) * A.φ x = x * b' ∧ (c : A.Γ) * A.φ z = z * c' ∧ (η : A.Γ) * z = x * η'
def PdF : Prop := ForallCompactRationalPoint fun A R t => ∀ (A₁ : FrobeniusPsiRing) (h : A₁.Γ ≃+* A.Γ) (j : ℕ) (c₁ : A₁.Γˣ) d Φ N P b c B, A₁.IsAdmissibleFrobeniusRing → A.Q = A₁.Q ^ j → h A₁.y = A.y → h A₁.π = A.π → (∀ x, A.φ (h x) = h ((⇑A₁.φ)^[j] x)) →
  IsLocalSubringWithParameter A₁ (R.comap h.toRingHom) (h.symm t) → IsFrobeniusCompatibleDerivation A₁ d → IsIntegralTriangularMatrixData A R Φ P b c B → HasNonOrdinaryTrace A R Φ → HasEntriesInSubring₂ A R N → IsHorizontalFrobenius A ((h.toAddMonoidHom.comp d).comp h.symm.toAddMonoidHom) Φ N →
  Cob A c (h ((List.range j).map fun i => (⇑A₁.φ)^[i] (c₁ : A₁.Γ)).prod) → ∃ (Φ₁ N₁ S : A₁.M) (P₁ : A₁.Mˣ) (b₁ : A₁.Γˣ) (B₁ : A₁.Γ), IsIntegralTriangularMatrixData A₁ (R.comap h.toRingHom) Φ₁ P₁ b₁ c₁ B₁ ∧
    HasEntriesInSubring₂ A₁ (R.comap h.toRingHom) N₁ ∧ IsHorizontalFrobenius A₁ d Φ₁ N₁ ∧ Gli A₁ (R.comap h.toRingHom) S ∧ Φ * (S.map h).map A.φ = (S * Cpr A₁ j fun _ => Φ₁).map h ∧ S.map d + N.map h.symm * S = S * N₁
def FermatCoboundaryFirstReduction : Prop := L1 → L2 → L3 → K2 → RamifiedWittVectors.WittDigitNormalFormExists → D1 → PdJ → PdF
def FermatCoboundarySecondReduction : Prop := L1 → L2 → L3 → K2 → RamifiedWittVectors.WittDigitNormalFormExists → D1 → PdJ → PdA
def FermatCoboundaryThirdReduction : Prop := L1 → L2 → L3 → L3a → PdW
def FermatCoboundaryFourthReduction : Prop := L1 → L2 → L3 → PdN
def FermatCoboundaryFifthReduction : Prop := K2 → D1 → PdC

end

end FermatCoverSystems
end G
end PadicSections
