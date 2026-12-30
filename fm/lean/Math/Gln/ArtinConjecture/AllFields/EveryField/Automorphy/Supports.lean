import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.AutomorphicPoints
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Block.SmallSlopeClassicality
import Gln.ArtinConjecture.AllFields.EveryField.FieldsWeightsLevelsLemmas
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.WeightRepresentationProperties
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy
open ArtinSoluble ArtinSoluble.L Gal
variable {p : ℕ} [Fact p.Prime] 

theorem supports {𝔫 : ∀ D : Setting p, Sh.Num D.K} (V : ∀ D, An.Block D (𝔫 D)) : Supports fun D S => (V D).Φ S := by
  refine fun D A w hw => Filter.eventually_map.2 (.of_forall fun S => ?_)
  obtain ⟨𝒱, wt⟩ := Loc.Weight.exists_wt (Nat.succ_pos _) (D.h + Pi.single 0 (w : ℤ)) fun i k l => by
    have : D.h k < D.h i := mul_lt_mul_of_pos_left (sub_lt_sub_left (Int.ofNat_lt.2 l) _) (Int.natCast_pos.2 D.κ_pos)
    simp only [Pi.add_apply, Pi.single_apply, if_neg (Fin.ne_zero_of_lt l)]
    split_ifs <;> omega
  have deep := Setting.Cls.Level.isDeep (A := A) S
  let E u := IntermediateField.normalClosure ℚ_[p] ((V D).𝒦 u) (PadicAlgCl p)
  exact ⟨⨆ u, E u, (V D).Ψ S.1 𝒱, inferInstance, (V D).closed_Φ deep (le_iSup E), (V D).closed_Ψ deep (le_iSup E) 𝒱,
    (V D).control deep (dvd_of_mul_left_dvd hw) wt, aut_of_mem (V D) deep 𝒱⟩

end ArtinAllFields.EF.EveryFieldAutomorphy
