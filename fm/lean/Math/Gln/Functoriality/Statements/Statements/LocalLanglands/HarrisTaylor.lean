import Gln.Functoriality.Statements.Statements.LocalLanglands.Tempered
import Gln.Functoriality.Statements.Statements.LocalLanglands.FactorsOfPairs
open Matrix LocalCorrespondence.LF
noncomputable section
namespace LocalCorrespondence
variable {x : LF} {n m k : ℕ}
def Irr.EssSq (σ : Irr x n) (t : ℝ) : Prop := 0 < n ∧ ∃ (σ₀ : Irr x n) (χ : x.Kˣ →* ℂˣ), σ₀.HasMatrixCoefficientsInLp {2} ∧
  (∀ z, (χ z : ℂ) = (‖(z : x.K)‖ : ℂ) ^ (t : ℂ)) ∧ σ₀.IsDetCharacterTwist χ σ
def IsLanglandsQuotient₂ {d : Fin k → ℕ} (σ : ∀ i, Irr x (d i)) (π : Irr x n) : Prop :=
  (∃ t : Fin k → ℝ, Antitone t ∧ ∀ i, (σ i).EssSq (t i)) ∧ IsQuotientOfInduced σ 0 π
def FacAll (D : Ms x) (π : Irr x n) (π' : Irr x m) (P Pd ε : ℂ → ℂ) : Prop :=
  ∃ (k l : ℕ) (d : Fin k → ℕ) (d' : Fin l → ℕ) (σ : ∀ i, Irr x (d i)) (τ : ∀ j, Irr x (d' j))
    (Q Qd e : Fin k → Fin l → ℂ → ℂ), IsLanglandsQuotient₂ σ π ∧ IsLanglandsQuotient₂ τ π' ∧ (∀ i j, GenericPairFactors D (σ i) (τ j) (Q i j) (Qd i j) (e i j)) ∧
    P = ∏ i, ∏ j, Q i j ∧ Pd = ∏ i, ∏ j, Qd i j ∧ ε = ∏ i, ∏ j, e i j
structure IsHarrisTaylorCorrespondence (a : ArtinMapFamily) (ε : EpsilonFactorFunction) (r : Rec) : Prop where
  inj : ∀ x n (σ τ : Irr x n), σ.Iso τ ↔ (r x n σ).Iso (r x n τ)
  surj : ∀ x n (V : WD x n), ∃ σ, (r x n σ).Iso V
  pair : ∀ x (D : Ms x) n m (π : Irr x n) (π' : Irr x m) (U U' : WD x (n * m)) Φ, (r x n π).IsTensorProductWD (r x m π') U →
    U.IsDual U' → deg Φ = -1 → FacAll D π π' (U.WeilDeligneLFactorInv Φ) (U'.WeilDeligneLFactorInv Φ) (U.eps ε Φ D.ψ)
  tw : ∀ x n (σ τ : Irr x n) (χ : x.Kˣ →* ℂˣ), Continuous χ → σ.IsDetCharacterTwist χ τ → ∃ X : GL (Fin n) ℂ, (r x n τ).N * X.val = X.val * (r x n σ).N ∧
    ∀ w, (r x n τ).ρ w * X.val = (χ (a x w) : ℂ) • (X.val * (r x n σ).ρ w)
  cc : ∀ x n (σ : Irr x n) ω, σ.IsCentralCharacter ω → ∀ w, ((r x n σ).ρ w).det = ω (a x w)
  dual : ∀ x n (σ τ : Irr x n), σ.IsDual τ → (r x n σ).IsDual (r x n τ)
def Unique (a : ArtinMapFamily) (ε : EpsilonFactorFunction) (r : Rec) : Prop := ∀ (x : LF) (D : Ms x) (r' : ∀ n, Irr x n → WD x n),
  (∀ (σ : Irr x 1) ω, σ.IsCentralCharacter ω → ∀ w, ((r' 1 σ).ρ w).det = ω (a x w)) →
  (∀ n m (π : Irr x n) (π' : Irr x m) (U : WD x (n * m)) Φ, (r' n π).IsTensorProductWD (r' m π') U → deg Φ = -1 →
    ∃ Pd, FacAll D π π' (U.WeilDeligneLFactorInv Φ) Pd (U.eps ε Φ D.ψ)) → ∀ n σ, (r' n σ).Iso (r x n σ)
def HarrisTaylorCorrespondence : Prop := (∀ (x : LF) (D : Ms x) n m (π : Irr x n) (π' : Irr x m),
    ∃! f : (ℂ → ℂ) × (ℂ → ℂ) × (ℂ → ℂ), FacAll D π π' f.1 f.2.1 f.2.2) ∧
  ∀ a ε, IsArt a → IsEps a ε → (∃ r, IsHarrisTaylorCorrespondence a ε r) ∧ ∀ r, (IsHarrisTaylorCorrespondence a ε r → Unique a ε r) ∧ (IsHarrisTaylorCorrespondence a ε r ↔ IsLocalLanglandsCorrespondence a ε r)
end LocalCorrespondence
end
