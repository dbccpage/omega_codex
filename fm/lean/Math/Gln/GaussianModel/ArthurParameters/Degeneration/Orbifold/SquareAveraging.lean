import Gln.GaussianModel.ArthurParameters.SquareIntegrable.Main
import Gln.GaussianModel.ArthurParameters.Degeneration.Orbifold.Averaging

namespace ArthurParameters.Cut
open RamanujanBound Variety Lift Average Square

instance goodAveraging : GoodAveraging := by
  constructor
  intro k _ _ _ p _ _ _ P _ _ Γ Ω H _ _ _ _ _ π 𝒞 _ L _ ρ weak B good reg z hz lci ζ zero
  have sm : π.Smooth := ⟨good.smooth⟩
  obtain ⟨-, -, lef, _, _, out⟩ := L
  obtain ⟨𝔽, _⟩ := exists_isHard p
  obtain ⟨𝔽', ⟨j⟩, out⟩ := out 𝔽
  obtain ⟨Λ⟩ := out 𝔽' le_rfl
  have := IsHard.map j.toEmb
  obtain ⟨F, -⟩ := exists_frames p sm.out.regular (Projective.exists_polarises (X := P)).choose_spec
  obtain ⟨R, _⟩ := Tower.exists_symmetric B
  obtain ⟨O, -, start⟩ := Λ.exists_start lef sm.out
  obtain ⟨_, -, ⟨S⟩⟩ := start _ (𝔽'.spaces_over k)
  obtain ⟨W, one⟩ := exists_unit (k := k) 𝔽'
  obtain ⟨w, t⟩ := exists_tends (w := (·.rootEuler p 0)) (S.colouring W) F fun x m V o => by simp [GrMod.Colouring.cls_eq _ m o, S.euler, one]
  rw [← dot_euler hz]
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun ℓ => remove_factor hz (isWeight_euler upper) isRoots_push (tends_rootEuler Λ lef) ℓ
    (remove_factor hz (isWeight_rootEuler Λ lef) (isRoots_dual F) t _ fun ζ zero => ?_) ζ zero
  rw [(Tower.nearFibres Λ R F lef reg hz lci t).dot_eq_zero (t.isWeight (isRoots_dual F) upper (isWeight_rootEuler Λ lef)) hz weak
    (twists_eq_zero R.e zero), map_zero]

end ArthurParameters.Cut
