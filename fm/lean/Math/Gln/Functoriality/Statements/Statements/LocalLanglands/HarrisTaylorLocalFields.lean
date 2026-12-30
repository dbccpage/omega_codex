import Gln.Functoriality.Statements.Statements.LocalLanglands.LocalFields
open MeasureTheory Matrix LocalLanglandsLocalField.LF
noncomputable section
namespace LocalLanglandsLocalField
variable {x : LF} {n m k : ℕ}
instance (x : LF) (n : ℕ) : MeasurableSpace (GeneralLinearGroup.det : x.G n →* x.Kˣ).ker := borel _
def Irr.IsUnitaryWithCoefficientsInLp (σ : Irr x n) (S : Set ℝ) : Prop := ∃ B : σ.V →ₗ[ℂ] σ.V →ₗ⋆[ℂ] ℂ,
  (∀ g a b, B (σ.π g a) (σ.π g b) = B a b) ∧ (∀ a b, B a b = star (B b a)) ∧ (∀ a, a ≠ 0 → 0 < (B a a).re) ∧
  ∀ ν : Measure (GeneralLinearGroup.det : x.G n →* x.Kˣ).ker, ν.IsHaarMeasure → ∀ p ∈ S, ∀ a b,
    MemLp (fun h => B (σ.π h.1 a) b) (ENNReal.ofReal p) ν
def Euler (x : LF) (P : ℂ → ℂ) : Prop := ∃ p : Polynomial ℂ, p.eval 0 = 1 ∧ ∀ s, P s = p.eval ((x.q : ℂ) ^ (-s))
def GenericPairLocalFactors (D : MeasureData x) (σ : Irr x n) (τ : Irr x m) (P Pd ε : ℂ → ℂ) : Prop :=
  Euler x P ∧ Euler x Pd ∧ HasLAndEpsilonFactors D σ τ P Pd ε ∧ HasLAndEpsilonFactors D τ σ P Pd ε
def Irr.EssSq (σ : Irr x n) (t : ℝ) : Prop := 0 < n ∧ ∃ (σ₀ : Irr x n) (χ : x.Kˣ →* ℂˣ), σ₀.IsUnitaryWithCoefficientsInLp {2} ∧
  (∀ z, (χ z : ℂ) = (x.ab z : ℂ) ^ (t : ℂ)) ∧ σ₀.IsTwistByCharacter χ σ
def IsLanglandsQuotientOverLocalField {d : Fin k → ℕ} (σ : ∀ i, Irr x (d i)) (π : Irr x n) : Prop :=
  (∃ t : Fin k → ℝ, Antitone t ∧ ∀ i, (σ i).EssSq (t i)) ∧ IsQuotientOfInduced₂ σ 0 π
def FacAll (D : MeasureData x) (π : Irr x n) (π' : Irr x m) (P Pd ε : ℂ → ℂ) : Prop :=
  ∃ (k l : ℕ) (d : Fin k → ℕ) (d' : Fin l → ℕ) (σ : ∀ i, Irr x (d i)) (τ : ∀ j, Irr x (d' j))
    (Q Qd e : Fin k → Fin l → ℂ → ℂ), IsLanglandsQuotientOverLocalField σ π ∧ IsLanglandsQuotientOverLocalField τ π' ∧ (∀ i j, GenericPairLocalFactors D (σ i) (τ j) (Q i j) (Qd i j) (e i j)) ∧
    P = ∏ i, ∏ j, Q i j ∧ Pd = ∏ i, ∏ j, Qd i j ∧ ε = ∏ i, ∏ j, e i j
structure IsHarrisTaylorLocalCorrespondence (a : ArtinMapFamily₂) (ε : EpsilonSystem) (r : Rec) : Prop where
  inj : ∀ x n (σ τ : Irr x n), σ.Iso τ ↔ (r x n σ).Iso (r x n τ)
  surj : ∀ x n (V : FrobeniusSemisimpleWeilDeligneRep x n), ∃ σ, (r x n σ).Iso V
  pair : ∀ x (D : MeasureData x) n m (π : Irr x n) (π' : Irr x m) (U U' : FrobeniusSemisimpleWeilDeligneRep x (n * m)) Φ, (r x n π).IsTensorProduct₂ (r x m π') U →
    U.IsDual U' → deg Φ = -1 → FacAll D π π' (U.InverseLFactor Φ) (U'.InverseLFactor Φ) (U.weilDeligneEpsilon ε Φ D.ψ)
  tw : ∀ x n (σ τ : Irr x n) (χ : x.Kˣ →* ℂˣ), Continuous χ → σ.IsTwistByCharacter χ τ → ∃ X : GL (Fin n) ℂ, (r x n τ).N * X.val = X.val * (r x n σ).N ∧
    ∀ w, (r x n τ).ρ w * X.val = (χ (a x w) : ℂ) • (X.val * (r x n σ).ρ w)
  cc : ∀ x n (σ : Irr x n) ω, σ.IsCentralCharacter₂ ω → ∀ w, ((r x n σ).ρ w).det = ω (a x w)
  dual : ∀ x n (σ τ : Irr x n), σ.IsDual τ → (r x n σ).IsDual (r x n τ)
def Unique (a : ArtinMapFamily₂) (ε : EpsilonSystem) (r : Rec) : Prop := ∀ (x : LF) (D : MeasureData x) (r' : ∀ n, Irr x n → FrobeniusSemisimpleWeilDeligneRep x n),
  (∀ (σ : Irr x 1) ω, σ.IsCentralCharacter₂ ω → ∀ w, ((r' 1 σ).ρ w).det = ω (a x w)) →
  (∀ n m (π : Irr x n) (π' : Irr x m) (U : FrobeniusSemisimpleWeilDeligneRep x (n * m)) Φ, (r' n π).IsTensorProduct₂ (r' m π') U → deg Φ = -1 →
    ∃ Pd, FacAll D π π' (U.InverseLFactor Φ) Pd (U.weilDeligneEpsilon ε Φ D.ψ)) → ∀ n σ, (r' n σ).Iso (r x n σ)
def HarrisTaylorLocalFields : Prop := (∀ (x : LF) (D : MeasureData x) n m (π : Irr x n) (π' : Irr x m),
    ∃! f : (ℂ → ℂ) × (ℂ → ℂ) × (ℂ → ℂ), FacAll D π π' f.1 f.2.1 f.2.2) ∧
  ∀ a ε, IsArt a → IsEps a ε → (∃ r, IsHarrisTaylorLocalCorrespondence a ε r) ∧ ∀ r, (IsHarrisTaylorLocalCorrespondence a ε r → Unique a ε r) ∧ (IsHarrisTaylorLocalCorrespondence a ε r ↔ IsLocalLanglandsCorrespondence a ε r)
end LocalLanglandsLocalField
end
