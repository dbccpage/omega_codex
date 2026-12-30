import Gln.Functoriality.SmallRank.Statements.SolubleTransfers.Statement
open NumberField Filter RamanujanSelberg
noncomputable section
namespace SolubleTowers
def SolubleClosure (K K' : Type) [Field K] [Field K'] [Algebra K K'] : Prop := ∃ (L : Type) (_ : Field L) (_ : NumberField L)
  (_ : Algebra K L) (_ : IsGalois K L), Group.IsSolvable Gal(L/K) ∧ Nonempty (K' →ₐ[K] L)
def TensorProductWithTemperedFactor (K : Type) [Field K] [NumberField K] : Prop := ∀ f f' : Form K, f.IsTemperedAtAlmostAllPlaces → ∃ S : RealIsobaricSum K, S.rank = f.n * f'.n ∧ S.Unitary ∧
  (∀ w a a', Sat w f.φ a → Sat w f'.φ a' → S.HasIsobaricSatakeParameters w (a.bind fun z => a'.map (z * ·))) ∧
  ∀ τ l l', HasInfinitesimalCharacter τ f.φ l → HasInfinitesimalCharacter τ f'.φ l' → S.HasIsobaricInfinitesimalCharacter τ (l.bind fun z => l'.map (z + ·))
def NonNormal : Prop := ∀ (K : Type) [Field K] [NumberField K], Admissible K →
  (∀ (K' : Type) [Field K'] [NumberField K'] [Algebra K K'], SolubleClosure K K' → C1 K K' ∧ BaseChangeExists K K') ∧
  TensorProductWithTemperedFactor K ∧ SymmetricPowerLifts K ∧ ArtinIf K fun _ ρ => Group.IsSolvable ρ.range
end SolubleTowers
