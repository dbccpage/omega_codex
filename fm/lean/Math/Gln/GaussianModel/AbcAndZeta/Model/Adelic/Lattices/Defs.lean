import Gln.ForMathlib.NumberField.Prime.Weight
import Gln.GaussianModel.AbcAndZeta.Foundations.Place.Pairing

open NumberField IsDedekindDomain ValuedModule RankModule PlaceModule Matrix Finset

noncomputable section

variable {K G : Type} [Field K] [NumberField K] [Monoid G] {M : RankModule K}

structure LocalLattices (action : M.Action G) (𝔭 : HeightOneSpectrum (𝓞 K))
    extends place : PlaceModule (𝓞 (AlgebraicClosure K)), place.IntegralStructure (𝓞 K) M where
  isValuedBy : place.IsValuedBy fun a : 𝓞 K => 𝔭.ord (a : K)
  placeAction : place.Action G
  isEquivariant : toIntegralStructure.IsEquivariant action placeAction.genericFibre

attribute [instance] LocalLattices.isValuedBy

abbrev GlobalLattices (action : M.Action G) := ∀ 𝔭, LocalLattices action 𝔭

namespace GlobalLattices

variable {action : M.Action G} (L : GlobalLattices action)
  {ι κ : Type} [Fintype ι] [Fintype κ]

def index (s : Finset (HeightOneSpectrum (𝓞 K))) (n : ℕ) (t : Matrix κ ι (𝓞 K)) (S : M.Sub ι) : ℝ :=
  ∑ 𝔭 ∈ s, 𝔭.normalizedLogNorm * (L 𝔭).truncatedIndex t S n

variable {t : Matrix κ ι (𝓞 K)} {S : M.Sub ι}

@[simp] theorem index_empty (n) : L.index ∅ n t S = 0 := rfl

theorem index_mono {s s' n n'} (subset : s ⊆ s') (le : n ≤ n') :
    L.index s n t S ≤ L.index s' n' t S := by
  have pos (𝔭 : HeightOneSpectrum (𝓞 K)) := 𝔭.normalizedLogNorm_pos.le
  calc _ ≤ L.index s n' t S := sum_le_sum fun 𝔭 _ =>
        mul_le_mul_of_nonneg_left ((L 𝔭).truncatedIndex_mono t S le) (pos 𝔭)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg subset fun 𝔭 _ _ =>
        mul_nonneg (pos 𝔭) ((L 𝔭).truncatedIndex_nonneg ..)

theorem truncatedIndex_app (𝔭) (g : G) :
    (L 𝔭).truncatedIndex t ((action g).app S) = (L 𝔭).truncatedIndex t S := funext fun n => by
  simp only [IntegralStructure.truncatedIndex, ← Hom.app_map, Action.val_app,
    IntegralStructure.lattice_app (L 𝔭).isEquivariant]
  rw [← (L 𝔭).placeAction.app_ball g, ← Hom.app_mapSup, Action.val_app, Action.app_ball]

theorem index_app (g : G) (s n) : L.index s n t ((action g).app S) = L.index s n t S := by
  simp only [index, truncatedIndex_app]

variable (s : Finset (HeightOneSpectrum (𝓞 K)))

def degreeChange (x : HeightOneSpectrum (𝓞 K) → RealFiltration (M.Sub ι)) (S : M.Sub ι) : ℝ :=
  ∑ 𝔭 ∈ s, 𝔭.normalizedLogNorm * (L 𝔭).pairing.degreeChange (x 𝔭) S

theorem degreeChange_bot (x) : L.degreeChange s x (⊥ : M.Sub ι) = 0 := by
  simp [degreeChange, FiltrationPairing.degreeChange_bot]

def MapsLattices (t : Matrix κ ι (𝓞 K)) (a : 𝓞 K) (S : M.Sub ι)
    (x : HeightOneSpectrum (𝓞 K) → RealFiltration (M.Sub ι))
    (z : HeightOneSpectrum (𝓞 K) → RealFiltration (M.Sub κ)) : Prop :=
  ∃ g, (t - a • g).mapAlgebraMap K ∈ S.hom ⊥ ∧ ∀ 𝔭 ∈ s, (L 𝔭).MapsReesLattice g S (x 𝔭) (z 𝔭)

end GlobalLattices
