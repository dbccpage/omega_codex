import Gln.Functoriality.SmallRank.Statements.AutomorphyLifting.Polarised

open scoped NumberField Polynomial Matrix
open Polynomial NumberField IsDedekindDomain DworkFamily.St AutomorphyLifting.LiftingStatements

noncomputable section
namespace CrystallineAutomorphyCMField
variable {p : ℕ} [Fact p.Prime]

def SplitsIn (F : Fld) (q : ℕ) : Prop := ∀ P : Ideal Zb, P.IsMaximal → (q : Zb) ∈ P → DecompositionGroupAt P ≤ Gal F

def BigRed (F : Fld) (r : AbsGaloisRat → GL (Fin 2) (LadicAlgClValuationRing p)) : Prop :=
  ∃ (i : ZMod p →+* ladicResidueField p) (Y : GL (Fin 2) (ladicResidueField p)) (s : AbsGaloisRat → GL (Fin 2) (ZMod p)),
    (∀ g ∈ Gal F, Y * red r g * Y⁻¹ = Matrix.GeneralLinearGroup.map i (s g)) ∧
    ∀ h : GL (Fin 2) (ZMod p), h.val.det = 1 → ∃ g ∈ Gal F, s g = h

def GenericAt (F : Fld) (r : AbsGaloisRat → GL (Fin 2) (LadicAlgClValuationRing p)) (q : ℕ) : Prop :=
  q.Prime ∧ q ≠ p ∧ SplitsIn F q ∧ (q : ZMod p) ^ 12 ≠ 1 ∧
  (∀ Q : Ideal Zb, Q.IsMaximal → (q : Zb) ∈ Q → ∀ g ∈ Ine Q ⊓ Gal F, red r g = 1) ∧
  ∀ (Q Q' : Ideal Zb) (s s' : AbsGaloisRat) (a b a' b' : ladicResidueField p), Q.IsMaximal → Q'.IsMaximal → (q : Zb) ∈ Q → (q : Zb) ∈ Q' →
    IsFrob F Q s → IsFrob F Q' s' →
    (red r s).val.charpoly = (X - C a) * (X - C b) → (red r s').val.charpoly = (X - C a') * (X - C b') →
    a ≠ b ∧ a ≠ q * b ∧ a * a' ≠ (q : ladicResidueField p) ^ 2 * b * b' ∧ a * a' ≠ (q : ladicResidueField p) ^ 4 * b * b'

def Main : Prop := ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F] [IsCMField F]
  (r : AbsGaloisRat → GL (Fin 2) (LadicAlgClValuationRing p)), C < p → SplitsIn F p → IsRep F (gen r) →
  (∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → ∀ g ∈ Ine P ⊓ Gal F, r g = 1) →
  (∀ g ∈ Gal F, (gen r g).val.det = (eps p g)⁻¹) →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → CrisEta F P (gen r)) →
  BigRed F r → (∃ q : ℕ, GenericAt F r q) →
  ∀ ι : Ql p ≃+* ℂ, ∃ φ : RamanujanSelberg.G F 2 → ℂ, RamanujanSelberg.IsCuspForm φ ∧
    (∀ τ : F →+* ℂ, RamanujanSelberg.HasInfinitesimalCharacter τ φ {1 / 2, -1 / 2}) ∧ Match ι φ (gen r) Eq
end CrystallineAutomorphyCMField
