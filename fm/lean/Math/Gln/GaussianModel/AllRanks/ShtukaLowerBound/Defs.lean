import Gln.GaussianModel.AllRanks.ShtukaLowerBound.LegHeights
import Gln.GaussianModel.AllRanks.ShtukaLowerBound.HeightIndependence
import Gln.GaussianModel.AllRanks.Chain.Radii

noncomputable section
namespace Grand
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Grand.Count Grand.Volume Lower FarHeightComposite
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n]

instance : Module ℚ (Exponent n) := .compHom _ (algebraMap ℚ ℝ)

theorem Lower.isUnits {S : Finset (FarHeightComposite L n)} {I : Type} {𝒰 : Ultrafilter I} {u : Exponent n → I → _} (h : ∀ ψ, Tracks S 𝒰 (u ψ) fun _ => ψ) :
    IsUnits (Sht.scaling _ n) (heights S) 𝒰 u :=
  isUnits_of_tracks (π := fun _ => Exponent.incl.toAddMonoidHom) h fun s _ ψ => ⟨_, fun _ => s.ρ.bound.choose_spec.2 ψ⟩

variable (L n) in
structure Setting where
  sights : Finset (FarHeightComposite L n)
  u : Exponent n → ℕ → InvertibleMatrixClass (Sht (matrices L) n)
  tracks (ψ) : Tracks sights atTop (u ψ) fun _ => ψ
  upLow : (heights sights).UpLow (2 * frank n) fun _ => True
  stable : Stable (Sht.scaling _ n) (heights sights) (hyperfilter ℕ) (2 * frank n)
  edge : Fin (2 * frank n) → Exponent n
  even (j) : (edge j).exponentFieldMirror.exponentFieldMirror = edge j
  leg : ∃ (j : _) (ψ : Test (Fin n) ℝ), ∫ x, ψ x = 0 ∧ (edge j).val = Chain.shrink 2 ψ - ψ
  rough : Rough (Sht.scaling _ n) (heights sights) (hyperfilter ℕ) (2 * frank n) (cubeSys (Sht.consts _ n) fun j => u (edge j))
  isUnits : IsUnits (Sht.scaling _ n) (heights sights) (hyperfilter ℕ) u
  vol_cube : Volume.vol (isUnits.numbers stable) (cube edge) = 1

abbrev Setting.numbers (𝓖 : Setting L n) : Numbers (Exponent n) (2 * frank n) := 𝓖.isUnits.numbers 𝓖.stable

theorem Setting.agrees (𝓖 : Setting L n) {s} (m : s ∈ 𝓖.sights) (ψ) : s.Agrees atTop (𝓖.u ψ) ψ := (𝓖.tracks ψ).gap m

end Grand
