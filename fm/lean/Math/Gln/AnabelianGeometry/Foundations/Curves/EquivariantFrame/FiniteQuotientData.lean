import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.EquivariantFrame.IsotypicPartStatements

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def IsFiniteQuotientData {K k : Type} [Field K] [Field k] [Algebra K k] {𝒯 : T2 K k} {Ω : Type} [Field Ω]
    [Algebra k Ω] {l : ℕ} [Fact l.Prime] {N : Subgroup 𝒯.Pg} (𝓕 : Fr 𝒯 Ω l N)
    (ρY : ↥(Sab 𝒯.d 𝒯.ρ' ∅) →* (𝓕.M.C.F ≃ₐ[Ω] 𝓕.M.C.F))
      (ρZ : ↥(Sab 𝒯.d 𝒯.ρ' ∅) →* (𝓕.Zm.C.F ≃ₐ[Ω] 𝓕.Zm.C.F)) (χ : ↥(Sab 𝒯.d 𝒯.ρ' ∅) →* kˣ) {Q : Type} [Group Q] (q : ↥(Sab 𝒯.d 𝒯.ρ' ∅) →* Q)
    (ρQ : Q →* (𝓕.Zm.C.F ≃ₐ[Ω] 𝓕.Zm.C.F)) (ρYQ : Q →* (𝓕.M.C.F ≃ₐ[Ω] 𝓕.M.C.F)) (χQ : Q →* Ωˣ) (s : ℕ) :
    Prop :=
  Function.Surjective q ∧ (∀ g, q g = 1 ↔ (g : 𝒯.Pg) ∈ N) ∧ (∀ g, ρQ (q g) = ρZ g) ∧
    (∀ g, ρYQ (q g) = ρY g) ∧ (∀ g, ((χQ (q g) : Ωˣ) : Ω) = algebraMap k Ω ((χ g : kˣ) : k)) ∧
    1 ≤ s ∧ orderOf χQ = l ^ s

def OrdinaryDifferentialExists : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K k Ω], IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω →
  ∀ N : Subgroup 𝒯.Pg, 𝒯.IsTowerPairLevel N → 𝒯.IsAdmissibleNormalLevel p l Ω N → ∀ 𝓕 : Fr 𝒯 Ω l N, 𝓕.IsValidLevelFrame p →
    ∀ (ρY : ↥(Sab 𝒯.d 𝒯.ρ' ∅) →* (𝓕.M.C.F ≃ₐ[Ω] 𝓕.M.C.F))
      (ρZ : ↥(Sab 𝒯.d 𝒯.ρ' ∅) →* (𝓕.Zm.C.F ≃ₐ[Ω] 𝓕.Zm.C.F)), IsCompatibleActionPair 𝓕 ρY ρZ →
    ∀ (Δ' : CoordinateDerivation₂ 𝓕.Zm.C) (χ : ↥(Sab 𝒯.d 𝒯.ρ' ∅) →* kˣ),
      (∀ g : ↥(Sab 𝒯.d 𝒯.ρ' ∅), (g : 𝒯.Pg) ∈ N → χ g = 1) → χ ≠ 1 → 𝒯.IsOrdinaryCharacter p l Ω χ →
    ∀ (Q : Type) [Group Q] [Fintype Q] (q : ↥(Sab 𝒯.d 𝒯.ρ' ∅) →* Q)
      (ρQ : Q →* (𝓕.Zm.C.F ≃ₐ[Ω] 𝓕.Zm.C.F)) (ρYQ : Q →* (𝓕.M.C.F ≃ₐ[Ω] 𝓕.M.C.F)) (χQ : Q →* Ωˣ) (s : ℕ),
      IsFiniteQuotientData 𝓕 ρY ρZ χ q ρQ ρYQ χQ s →
    ∃ Δ : CoordinateDerivation₂ 𝓕.M.C, IsAdmissibleClassFunction p Δ ρYQ (rm l s χQ)

def CombinationComponentNonconstant : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K k Ω], IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω →
  ∀ N : Subgroup 𝒯.Pg, 𝒯.IsTowerPairLevel N → 𝒯.IsAdmissibleNormalLevel p l Ω N → ∀ 𝓕 : Fr 𝒯 Ω l N, 𝓕.IsValidLevelFrame p →
    ∀ (ρY : ↥(Sab 𝒯.d 𝒯.ρ' ∅) →* (𝓕.M.C.F ≃ₐ[Ω] 𝓕.M.C.F))
      (ρZ : ↥(Sab 𝒯.d 𝒯.ρ' ∅) →* (𝓕.Zm.C.F ≃ₐ[Ω] 𝓕.Zm.C.F)), IsCompatibleActionPair 𝓕 ρY ρZ →
    ∀ (Δ' : CoordinateDerivation₂ 𝓕.Zm.C) (χ : ↥(Sab 𝒯.d 𝒯.ρ' ∅) →* kˣ),
      (∀ g : ↥(Sab 𝒯.d 𝒯.ρ' ∅), (g : 𝒯.Pg) ∈ N → χ g = 1) → χ ≠ 1 → 𝒯.IsOrdinaryCharacter p l Ω χ →
    ∀ (Q : Type) [Group Q] [Fintype Q] (q : ↥(Sab 𝒯.d 𝒯.ρ' ∅) →* Q)
      (ρQ : Q →* (𝓕.Zm.C.F ≃ₐ[Ω] 𝓕.Zm.C.F)) (ρYQ : Q →* (𝓕.M.C.F ≃ₐ[Ω] 𝓕.M.C.F)) (χQ : Q →* Ωˣ) (s : ℕ),
      IsFiniteQuotientData 𝓕 ρY ρZ χ q ρQ ρYQ χQ s →
    ∀ u : Q → ZarhinThetaJacobians.ThetaQuotientGroup 𝓕.T₀ →+ ZarhinThetaJacobians.ThetaQuotientGroup 𝓕.T₀,
      (∀ (x : Q) (X X₁ : 𝓕.T₀.M), (𝓕.i X₁ : 𝓕.M.C.Dv) = B.HDiv.push (ka (ρYQ x)) (𝓕.i X : 𝓕.M.C.Dv) →
        u x (ZarhinThetaJacobians.cl 𝓕.T₀ X) = ZarhinThetaJacobians.cl 𝓕.T₀ X₁) →
    ∃ t : Fin (𝓕.r + 1), ∃ V V' : 𝓕.Zm.C.CurvePlace₂,
      ∑ x : Q, rm l s χQ x • u x (𝓕.pr t (𝓕.π' V - 𝓕.π' 𝓕.Zm.C.inf)) ≠
        ∑ x : Q, rm l s χQ x • u x (𝓕.pr t (𝓕.π' V' - 𝓕.π' 𝓕.Zm.C.inf))

def FixedElementOfNonconstant : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K k Ω], IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω →
  ∀ N : Subgroup 𝒯.Pg, 𝒯.IsTowerPairLevel N → 𝒯.IsAdmissibleNormalLevel p l Ω N → ∀ 𝓕 : Fr 𝒯 Ω l N, 𝓕.IsValidLevelFrame p →
    ∀ (ρY : ↥(Sab 𝒯.d 𝒯.ρ' ∅) →* (𝓕.M.C.F ≃ₐ[Ω] 𝓕.M.C.F))
      (ρZ : ↥(Sab 𝒯.d 𝒯.ρ' ∅) →* (𝓕.Zm.C.F ≃ₐ[Ω] 𝓕.Zm.C.F)), IsCompatibleActionPair 𝓕 ρY ρZ →
    ∀ (Δ' : CoordinateDerivation₂ 𝓕.Zm.C) (χ : ↥(Sab 𝒯.d 𝒯.ρ' ∅) →* kˣ),
      (∀ g : ↥(Sab 𝒯.d 𝒯.ρ' ∅), (g : 𝒯.Pg) ∈ N → χ g = 1) → χ ≠ 1 → 𝒯.IsOrdinaryCharacter p l Ω χ →
    ∀ (Q : Type) [Group Q] [Fintype Q] (q : ↥(Sab 𝒯.d 𝒯.ρ' ∅) →* Q)
      (ρQ : Q →* (𝓕.Zm.C.F ≃ₐ[Ω] 𝓕.Zm.C.F)) (ρYQ : Q →* (𝓕.M.C.F ≃ₐ[Ω] 𝓕.M.C.F)) (χQ : Q →* Ωˣ) (s : ℕ),
      IsFiniteQuotientData 𝓕 ρY ρZ χ q ρQ ρYQ χQ s →
    ∀ u : Q → ZarhinThetaJacobians.ThetaQuotientGroup 𝓕.T₀ →+ ZarhinThetaJacobians.ThetaQuotientGroup 𝓕.T₀,
      (∀ (x : Q) (X X₁ : 𝓕.T₀.M), (𝓕.i X₁ : 𝓕.M.C.Dv) = B.HDiv.push (ka (ρYQ x)) (𝓕.i X : 𝓕.M.C.Dv) →
        u x (ZarhinThetaJacobians.cl 𝓕.T₀ X) = ZarhinThetaJacobians.cl 𝓕.T₀ X₁) →
    ∀ Δ : CoordinateDerivation₂ 𝓕.M.C, IsAdmissibleClassFunction p Δ ρYQ (rm l s χQ) →
    ∀ (t : Fin (𝓕.r + 1)) (V V' : 𝓕.Zm.C.CurvePlace₂),
      ∑ x : Q, rm l s χQ x • u x (𝓕.pr t (𝓕.π' V - 𝓕.π' 𝓕.Zm.C.inf)) ≠
        ∑ x : Q, rm l s χQ x • u x (𝓕.pr t (𝓕.π' V' - 𝓕.π' 𝓕.Zm.C.inf)) →
      ∃ ω ∈ Sl p Δ' 𝓕.T 𝓕.π', ω ≠ 0 ∧
        ∑ x : Q, ((rm l s χQ x : ℤ) : Ω) • Δ'.sh (ρQ x) ω = (Fintype.card Q : Ω) • ω

end PadicSections.G.Mv
