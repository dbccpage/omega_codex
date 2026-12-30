import Gln.AutomorphicForms.GeneralLinear.Background.TemperedEveryPlace
import Gln.AutomorphicForms.GeneralLinear.Background.TransferHypotheses
import Gln.AutomorphicForms.GeneralLinear.Background.DiagonalCharacterForms

open NumberField IsDedekindDomain Filter RamanujanSelberg

namespace GeneralLinearForms.SatakeSystemBackground

section
variable (k : Type) [Field k] [NumberField k]
def InfinitesimalCharactersAdd : Prop := ∀ (c d : Form k) (W : RealIsobaricSum k) τ l l' L, IsWeakProduct c d W → HasInfinitesimalCharacter τ c.φ l → HasInfinitesimalCharacter τ d.φ l' → W.HasIsobaricInfinitesimalCharacter τ L → L = l.bind fun z => l'.map (z + ·)
def C2T : Prop := ∀ f f' : Form k, f.IsTemperedAtAlmostAllPlaces ∨ f'.IsTemperedAtAlmostAllPlaces → ∃ S : RealIsobaricSum k, S.rank = f.n * f'.n ∧ S.Unitary ∧
  (∀ v a a', Sat v f.φ a → Sat v f'.φ a' → S.HasIsobaricSatakeParameters v (a.bind fun z => a'.map (z * ·))) ∧ ∀ τ l l', HasInfinitesimalCharacter τ f.φ l → HasInfinitesimalCharacter τ f'.φ l' → S.HasIsobaricInfinitesimalCharacter τ (l.bind fun z => l'.map (z + ·))
def TemperedOfOneFinitePlace₂ : Prop := ∀ f : Form k, ((∃ v a, Sat v f.φ a ∧ ∀ z ∈ a, ‖z‖ = 1) ∨ ∃ v r ξ α, HasDiagonalCharacterExponents v f r ξ α ∧ ∀ z ∈ α, ‖z‖ = 1) → f.Tempered
def TemperedOfOneInfinitePlace : Prop := ∀ (f : Form k) τ l l', HasInfinitesimalCharacter τ f.φ l → HasInfinitesimalCharacter (ComplexEmbedding.conjugate τ) f.φ l' → (∀ z ∈ l + l', z.re = 0) → f.Tempered
def Uns : Prop := (∀ c d : Form k, Eigen c → Eigen d → ∃ W : RealIsobaricSum k, W.Unitary ∧ IsWeakProduct c d W) → ∀ f : Form k, f.Tempered
def SinglePlaceTemperednessFacts : Prop := TemperedOfAlmostEverywhereTempered k ∧ TemperedOfOneFinitePlace₂ k ∧ TemperedOfOneInfinitePlace k ∧ Uns k ∧ C2T k ∧ ((∀ n, TemperedAlmostEverywhereInRank k n) → C2 k)
end

def LastRep : Prop := ∀ (k : Type) [Field k] [NumberField k] (f : Form k), ∃ g : Form k, g.n = f.n ∧ Eigen g ∧ (∀ v a, Sat v f.φ a → Sat v g.φ a) ∧
  ∀ τ, (∃ l, HasInfinitesimalCharacter τ g.φ l) ∧ ∀ l, HasInfinitesimalCharacter τ f.φ l → HasInfinitesimalCharacter τ g.φ l
def ExactnessOfWeakTransfers : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K], WeakInduction k K → C1 k K ∧ (WPr k → InfinitesimalCharactersAdd k → WeakBaseChange k K → BaseChangeExists k K)
def ExactTransfersOverSolubleTowers : Prop := TransferInputs → ∀ (k : Type) [Field k] [NumberField k], Reach k → SinglePlaceTemperednessFacts k ∧
  ∀ (K : Type) [Field K] [NumberField K] [Algebra k K] [IsGalois k K], Group.IsSolvable Gal(K/k) → C1 k K ∧ BaseChangeExists k K
def ExactTransfersOverAllFields : Prop := LiftsAndProducts → HalfIntegralExponents → ExponentsAdd → FieldsBelow.TransfersInClass (fun _ _ _ => True) →
  (∀ (k : Type) [Field k] [NumberField k], SinglePlaceTemperednessFacts k ∧ ∀ (K : Type) [Field K] [NumberField K] [Algebra k K], C1 k K ∧ BaseChangeExists k K) ∧
  ∀ (k₀ : Type) [Field k₀] [NumberField k₀], (∀ n, TemperedAlmostEverywhereInRank k₀ n) → ∀ (k : Type) [Field k] [NumberField k], (∀ f : Form k, f.Tempered) ∧ C2 k

end GeneralLinearForms.SatakeSystemBackground
