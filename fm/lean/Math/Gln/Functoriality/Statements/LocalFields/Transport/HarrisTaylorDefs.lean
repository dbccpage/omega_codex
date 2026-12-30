import Gln.Functoriality.Statements.LocalFields.Transport.Defs
import Gln.Functoriality.Statements.Statements.LocalLanglands.HarrisTaylor
import Gln.Functoriality.Statements.Statements.LocalLanglands.HarrisTaylorLocalFields
open Matrix MeasureTheory
noncomputable section
namespace LocalCorrespondence
open LF
def HtP (ε : EpsilonFactorFunction) (r : Rec) (x : LF) : Prop := (∀ (D : Ms x) n m (π : Irr x n) (π' : Irr x m) (U U' : WD x (n * m)) Φ, (r x n π).IsTensorProductWD (r x m π') U →
      U.IsDual U' → deg Φ = -1 → FacAll D π π' (U.WeilDeligneLFactorInv Φ) (U'.WeilDeligneLFactorInv Φ) (U.eps ε Φ D.ψ))
def HarrisTaylorAt (a : ArtinMapFamily) (r : Rec) (x : LF) : Prop := (∀ n (σ τ : Irr x n), σ.Iso τ ↔ (r x n σ).Iso (r x n τ)) ∧
  (∀ n (V : WD x n), ∃ σ, (r x n σ).Iso V) ∧
  (∀ n (σ τ : Irr x n) (χ : x.Kˣ →* ℂˣ), Continuous χ → σ.IsDetCharacterTwist χ τ → ∃ X : GL (Fin n) ℂ, (r x n τ).N * X.val = X.val * (r x n σ).N ∧
      ∀ w, (r x n τ).ρ w * X.val = (χ (a x w) : ℂ) • (X.val * (r x n σ).ρ w)) ∧
  (∀ n (σ : Irr x n) ω, σ.IsCentralCharacter ω → ∀ w, ((r x n σ).ρ w).det = ω (a x w)) ∧
  (∀ n (σ τ : Irr x n), σ.IsDual τ → (r x n σ).IsDual (r x n τ))
theorem ht_iff (a : ArtinMapFamily) (ε : EpsilonFactorFunction) (r : Rec) : IsHarrisTaylorCorrespondence a ε r ↔ ∀ x, HarrisTaylorAt a r x ∧ HtP ε r x :=
  ⟨fun h x => ⟨⟨h.inj x, h.surj x, h.tw x, h.cc x, h.dual x⟩, h.pair x⟩,
    fun h => ⟨fun x => (h x).1.1, fun x => (h x).1.2.1, fun x => (h x).2, fun x => (h x).1.2.2.1,
      fun x => (h x).1.2.2.2.1, fun x => (h x).1.2.2.2.2⟩⟩
end LocalCorrespondence
namespace LocalLanglandsLocalField
open LF
def HtP (ε : EpsilonSystem) (r : Rec) (x : LF) : Prop := (∀ (D : MeasureData x) n m (π : Irr x n) (π' : Irr x m) (U U' : FrobeniusSemisimpleWeilDeligneRep x (n * m)) Φ, (r x n π).IsTensorProduct₂ (r x m π') U →
      U.IsDual U' → deg Φ = -1 → FacAll D π π' (U.InverseLFactor Φ) (U'.InverseLFactor Φ) (U.weilDeligneEpsilon ε Φ D.ψ))
def HarrisTaylorAtField (a : ArtinMapFamily₂) (r : Rec) (x : LF) : Prop := (∀ n (σ τ : Irr x n), σ.Iso τ ↔ (r x n σ).Iso (r x n τ)) ∧
  (∀ n (V : FrobeniusSemisimpleWeilDeligneRep x n), ∃ σ, (r x n σ).Iso V) ∧
  (∀ n (σ τ : Irr x n) (χ : x.Kˣ →* ℂˣ), Continuous χ → σ.IsTwistByCharacter χ τ → ∃ X : GL (Fin n) ℂ, (r x n τ).N * X.val = X.val * (r x n σ).N ∧
      ∀ w, (r x n τ).ρ w * X.val = (χ (a x w) : ℂ) • (X.val * (r x n σ).ρ w)) ∧
  (∀ n (σ : Irr x n) ω, σ.IsCentralCharacter₂ ω → ∀ w, ((r x n σ).ρ w).det = ω (a x w)) ∧
  (∀ n (σ τ : Irr x n), σ.IsDual τ → (r x n σ).IsDual (r x n τ))
theorem ht_iff (a : ArtinMapFamily₂) (ε : EpsilonSystem) (r : Rec) : IsHarrisTaylorLocalCorrespondence a ε r ↔ ∀ x, HarrisTaylorAtField a r x ∧ HtP ε r x :=
  ⟨fun h x => ⟨⟨h.inj x, h.surj x, h.tw x, h.cc x, h.dual x⟩, h.pair x⟩,
    fun h => ⟨fun x => (h x).1.1, fun x => (h x).1.2.1, fun x => (h x).2, fun x => (h x).1.2.2.1,
      fun x => (h x).1.2.2.2.1, fun x => (h x).1.2.2.2.2⟩⟩
end LocalLanglandsLocalField
namespace LocalFieldTransport
def TLp : Prop := ∀ k x (T : Tr k x) n (σ : LocalCorrespondence.Irr x n), (∀ S, (T.irr σ).IsUnitaryWithCoefficientsInLp S ↔ σ.HasMatrixCoefficientsInLp S) ∧ ∀ t, (T.irr σ).EssSq t ↔ σ.EssSq t
def TFa : Prop := ∀ k x (T : Tr k x) (D' : LocalLanglandsLocalField.MeasureData k) (D : LocalCorrespondence.Ms x), D'.ψ = T.ps D.ψ → ∀ n m (σ : LocalCorrespondence.Irr x n) (τ : LocalCorrespondence.Irr x m) P Pd ε,
  LocalLanglandsLocalField.FacAll D' (T.irr σ) (T.irr τ) P Pd ε ↔ LocalCorrespondence.FacAll D σ τ P Pd ε
def PHa : Prop := ∀ k x (T : Tr k x) a' a r' r, T.ArtinCompatible a' a → T.ReciprocityCompatible r' r → (LocalLanglandsLocalField.HarrisTaylorAtField a' r' k ↔ LocalCorrespondence.HarrisTaylorAt a r x)
def PHp : Prop := ∀ k x (T : Tr k x) ε' ε r' r, T.EpsilonCompatible ε' ε → T.ReciprocityCompatible r' r → (LocalLanglandsLocalField.HtP ε' r' k ↔ LocalCorrespondence.HtP ε r x)
end LocalFieldTransport
end
