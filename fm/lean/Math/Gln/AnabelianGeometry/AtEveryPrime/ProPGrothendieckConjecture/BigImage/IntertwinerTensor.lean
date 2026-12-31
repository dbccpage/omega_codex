import Gln.AnabelianGeometry.ProPGrothendieckConjecture.BigImage.IntertwinerTensor
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.BigImage.DiscFrameStatements
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.Monodromy.LemmasPart02.Part08
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.Monodromy.LemmasPart05.Part05


noncomputable section

namespace ProPGrothendieck.BigImage₂
open ProPGrothendieck.MonodromyTensorLemmas ProPGrothendieck.MonodromyTensorLemmas.D ProPGrothendieck.MonodromyTensorLemmas.M
open scoped MvPowerSeries.WithPiTopology Kronecker Matrix

set_option maxHeartbeats 800000 in
theorem existsIntertwinerTensor_holds_atEveryPrime : ExistsIntertwinerTensorAtEveryPrime := by
  rintro p _ G _ _ _ W X k g σ π - pd N r c i j _ nn le ci rfl ⟨ev, sp⟩ tr
  have := CharacterVariety.uniqueFactorizationMonoid_series_ring (p := p) (h := k)
  have : Nonempty (Fin r) := by_contra fun n => by
    have := X.U.sf.1
    have := (Finset.card_le_card (s := .univ) (t := {i, j}) fun y _ => by simpa using (ci.2.2 y).1 fun ⟨x, _⟩ => n ⟨x⟩).trans Finset.card_le_two
    simp at this; omega
  rw [Set.image_eq_range] at sp
  obtain ⟨δ, a, b, e, f⟩ := exists_primitive_stable_mixed_tensor (σ := X.σ) (J := X.J) (u := X.u) (π := π) (σ' := σ) (fun b => ⟨(pd.2 b).2.1, (pd.2 b).2.2.1⟩) ci ((X.z _).2 ⟨_, character_sub_one_mem_cocycles X.c, X.hr.symm⟩) X.ke (fun e e' w o => (X.l e e' o).2) nn (fun _ o => ringAction_eq_one_of_mem_ker_atEveryPrime X (le o)) ev sp tr rfl
  obtain ⟨x, y⟩ := exists_isLineMultiplier (σ := σ) (A := fun e => π false (X.u e) • K.tn ![((X.J e)⁻¹.1ᵀ ⊗ₖ (X.J e)⁻¹.1ᵀ).map (π false), ((X.J e).1 ⊗ₖ (X.J e).1).map (π true)]) a b e
  exact ⟨δ, x, a, y, f⟩

end ProPGrothendieck.BigImage₂
