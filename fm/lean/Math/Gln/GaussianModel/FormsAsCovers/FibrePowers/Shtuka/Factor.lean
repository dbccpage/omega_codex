import Gln.GaussianModel.FormsAsCovers.FibrePowers.Defs
import Gln.GaussianModel.AllRanks.ShtukaLowerBound.Main
import Gln.GaussianModel.AllRanks.Growth.Tame

noncomputable section
namespace FormsAsCovers.Powers
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Count Filter Topology Grand.Lower FarHeightComposite

structure Factor.IsSharp (𝓕 : Factor) : Prop where
  one : 𝓕.𝒯 1
  flow {N} {t : ℝ} : 0 < t → 𝓕.𝒯 N → 𝓕.𝒯 (𝓕.φ.flow t N)
  size {N} : 𝓕.𝒯 N → ∃ s, 𝓕.H.Size N s
  le {ε : ℝ} : 0 < ε → ∃ C, ∀ N, 𝓕.𝒯 N → ∀ q > 1, ∃ b, ∀ a r : ℕ, 0 < r →
    ent 𝓕.k (𝓕.φ.run N q a ^ r) ≤ (𝓕.d + ε) * (a * Real.log q) + C * Real.log r + b

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n]

abbrev _root_.Grand.Setting.factor (𝓖 : Setting L n) : Factor where
  F := Sht (matrices L) n
  k := Sht.consts _ n
  φ := Sht.scaling _ n
  H := heights 𝓖.sights
  d := 2 * frank n
  𝒯 := Sht.IsTame
  upLow := 𝓖.upLow_tame
  grows := ⟨_, fun _ t _ => t.grows⟩
  stable := 𝓖.stable
  E := Exponent n
  u := 𝓖.u
  isUnits := 𝓖.isUnits
  cauchy := forall_heights.2 fun s m ψ => have t := ((𝓖.tracks ψ).gap m).mono_left Nat.hyperfilter_le_atTop
    s.agree_of_gap (ψ := fun _ => ψ) (t.comp tendsto_fst) (t.comp tendsto_snd)
  big := ⟨_, isPolytope_cube 𝓖.edge, one_pos.trans_eq 𝓖.vol_cube.symm⟩

end FormsAsCovers.Powers
