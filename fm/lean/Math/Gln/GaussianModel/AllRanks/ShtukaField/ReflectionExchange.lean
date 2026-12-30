import Gln.GaussianModel.AllRanks.ShtukaField.Legs
import Gln.GaussianModel.AllRanks.MirrorAutomorphism.CrossingLift
import Gln.GaussianModel.AllRanks.MirrorAutomorphism.Main

noncomputable section

namespace Grand.Mirror

open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Far

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] {ι : Type} [Finite ι] {Z : L.Sub ι} (m : Mirror (matrices L) n)

variable [NeZero n] (z : legField L n Z)
include z

theorem emb_leg₁ : m.isGeneric.emb (Sht.leg₁ L n Z) = ulim m.𝒰 fun i => (m.𝕜 i).codeValue (m.scale i) Z :=
  let ⟨_, c, o⟩ := exists_on Z; m.emb_values (Sht.hasValues_leg₁ n z) c fun _ => o

theorem emb_leg₂ : m.isGeneric.emb (Sht.leg₂ L n Z) = ulim m.𝒰 fun i => (m.𝕜 i).codeValue (m.scale i * density (m.c i).g) Z := by
  obtain ⟨S, c, o⟩ := exists_on Z
  have k := legField_le_closure L n z
  rw [m.emb_values (Sht.hasValues_leg₂ n z) c fun _ => (frob L _).toPPoint.on k o]
  refine congrArg _ (funext fun i => congrArg (m.𝕜 i).lim (funext fun j => ?_))
  rw [density_farPoint, ← (closedFlow L).add _ _ k, ← Real.log_mul (mul_pos (pow_pos (Nat.cast_pos.2 (m.p i).2.pos) _) (m.scale_pos i)).ne' (density_pos _).ne', mul_assoc]

theorem map_leg₁ : m (Sht.leg₁ L n Z) = Sht.leg₂ L n Z :=
  m.isGeneric.emb.eq_iff.1 ((m.emb_apply _).trans ((m.symm.emb_leg₁ z).trans (m.emb_leg₂ z).symm))

theorem map_leg₂ : m (Sht.leg₂ L n Z) = Sht.leg₁ L n Z := by rw [← m.symm.map_leg₁ z, apply_symm_apply]

end Grand.Mirror
