import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.ResidualHypothesis
import Gln.Functoriality.SmallRank.GaloisRepresentations.DeterminantClassesAllRanks.Statement

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.FontaineMazurAllRanks
open PolarisedDeformation DworkFamily

def SplitCyclotomicTower : Prop := ∀ (k : Fld) (N n u : ℕ), Fd k → IsDworkParameterAnyRank N n u → Squarefree N →
  (∀ P : Ideal Zb, P.IsMaximal → (N : Zb) ∈ P → Spl k P) → FieldTower₃ k (k ⊔ K0 N n u)

def TwistingCharacterExists : Prop := ∀ (N n u : ℕ) (φ₀ : Qb →+* ℂ) (J : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l), Jac l j)
  (Fm : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (N u : ℕ), IsDworkParameterAnyRank N n u → ¬ l ∣ N → Fam N n u l j (J l j))
  (L : Fld) [NumberField L] (c : Qb) (D : Set (Ideal Zb)) (hpar : IsDworkParameterAnyRank N n u),
  Squarefree N → Fd L → K0 N n u ≤ L → c ∈ kp L → c ≠ 0 → (∀ P ∈ D, P.IsMaximal ∧ Spl L P) →
  (∀ P ∈ D, (N : Zb) ∉ P) → (∃ B : Finset ℕ, ∀ P ∈ D, ¬ Off B P) →
  ∃ (ψ : ∀ (l : ℕ) [Fact l.Prime], (Ql l ≃+* ℂ) → G → (Ol l)ˣ) (B : Finset ℕ),
    ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ), ¬ l ∣ N → IsRep (Gal L) (c1 (ψ l ι)) ∧
      (∀ s ∈ Gal (kp L), s ∉ Gal L → ∀ g ∈ Gal L,
        eps l g ^ (N - n - 1) * (((ψ l ι g : Ol l) : Ql l) * ((ψ l ι (s * g * s⁻¹) : Ol l) : Ql l)) = 1) ∧
      (∀ P ∈ D, (l : Zb) ∉ P → Unram L P (c1 (ψ l ι))) ∧
      (∀ (l' : ℕ) [Fact l'.Prime] (ι' : Ql l' ≃+* ℂ), ¬ l' ∣ N → ∃ B' : Finset ℕ, ∀ P : Ideal Zb,
        P.IsMaximal → Off B' P → (l : Zb) ∉ P → (l' : Zb) ∉ P → Unram L P (c1 (ψ l ι)) ∧ ∀ φ, IsFrob L P φ →
          ι ((ψ l ι φ⁻¹ : Ol l) : Ql l) = ι' ((ψ l' ι' φ⁻¹ : Ol l') : Ql l')) ∧
      (l ∉ B → (hl : ¬ l ∣ N) → l ≡ 1 [MOD N] →
        (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal L ∧ UnitAt P c) →
        ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.cris 1 l L P (c1 (ψ l ι)) ∧
          PadicHodge.D.dR n l L P (TensorProductLifting.tw ((Fm l (jOf ι φ₀) N u hpar hl).R c 0) fun g => (ψ l ι g)⁻¹) (eta l n))

def DworkBigImageWeight : Prop := ∀ (N n u l e : ℕ) [Fact l.Prime] (jl : Qb →+* Ql l) (ιl : Ql l ≃+* ℂ) (Jl : Jac l jl)
  (Fl : Fam N n u l jl Jl) (K : Fld) [NumberField K] (c : Qb) (χ : G → (Ol l)ˣ) (D : Set (Ideal Zb)),
  IsDworkParameterAnyRank N n u → e.Prime → e ∣ N → l ≡ 1 [MOD N] → 2 * n + 1 < l → Fd K → K0 N n u ≤ K → c ∈ kp K → c ≠ 0 →
  IsSplitPlaceSetAwayFromEll l K D → D.Nonempty → (∀ P ∈ D, TyG ιl K P (TensorProductLifting.tw (Fl.R c 0) χ) e) → IsRep (Gal K) (c1 χ) →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal K) →
  Big K (red (TensorProductLifting.tw (Fl.R c 0) χ))

end DworkFamily.FontaineMazurAllRanks
