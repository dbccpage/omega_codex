import Gln.GaussianModel.FormsAsCovers.FibrePowers.Shtuka.Main
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Sign
import Gln.GaussianModel.AllRanks.ModeratePlaces.NumberFieldShtukas

namespace FormsAsCovers.Powers.Shtuka
open GaussianFoundations GaussianFoundations.Galois Maass Grand
open GaussianFoundations.Laurent (Op OpHom)
open Grand.Variety (late)

variable {L : Lin} [World L] [Arith L]

theorem isSteady {n : ℕ} [HasField n] [NeZero n] (𝓖 : Setting L n) : Sign.IsSteady 𝓖.factor.numbers := fun ψ k u => by
  simpa [Place.numbers] using! Sign.isSteady_of_seesChains (Place.seesChains (Value.hasChains 𝓖)) (-ψ) k (-u)

variable {I : Type} [Fintype I] [DecidableEq I] {r : I → ℕ} [∀ i, HasField (r i)] [∀ i, NeZero (r i)] {B : Base} {x : ∀ i, B.Point L (r i)} {𝓖 : ∀ i, Setting L (r i)}

theorem Base.Independent.signed (h : Independent x) (sees : ∀ i, (𝓖 i).SeesLegs) (two : ∃ i, 2 ≤ frank (r i)) {R} :
    letI 𝓚 := total fun i => (x i).part (sees i)
    ∀ 𝓢 : 𝓚.smallness.Stable late (𝓚.ruler R), ∃ e : 𝓢.D = (2 * (1 + ∑ i, (frank (r i) - 1)) : ℕ), (𝓚.numbers 𝓢 e).Signed := fun 𝓢 => by
  refine ⟨((h.expected_part sees two).dim_total 𝓢).trans (congrArg _ (by ring)), ?_⟩
  obtain ⟨i, -⟩ := two
  let σ := ((x i).emb.comp (Sht.consts _ _).incl).codRestrict (B.consts L) fun _ _ X => (x i).const (SubField.incl_mem _ X)
  have : RamanujanBound.IsHard (B.consts L).lin := .map σ.toEmb
  let _ := Variety.algebraAlong ℚ (OpHom.ofFEmb σ)
  let _ := Variety.algebraAlong ℚ (Variety.emb (Op (B.consts L).lin) (Op (B.Field L)))
  exact Compositum.signed _ 𝓢 (fun i => isSteady (𝓖 i)) _ (by omega)

end FormsAsCovers.Powers.Shtuka
