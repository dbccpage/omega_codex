import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityLiftingCM.TransportStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.Adequacy
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField
noncomputable section
namespace ModularityOverCMFields.ModelFieldAutomorphy

theorem ringHom_zmod_eq_zk {l : ℕ} [Fact l.Prime] (i : ZMod l →+* kl l) (a : ZMod l) : i a = zk l a := by
  rw [RingHom.ext_zmod i (ZMod.castHom (dvd_refl l) (kl l)), ZMod.castHom_apply, ZMod.cast_eq_val]; rfl

theorem det_transpose_inv_eq_one {l : ℕ} [Fact l.Prime] (s : Matrix (Fin 2) (Fin 2) (ZMod l)) (hs : s.det = 1) : (sᵀ)⁻¹.det = 1 := by
  rw [Matrix.det_nonsing_inv, Matrix.det_transpose, hs]; simp

theorem imG : ImG := by
  intro l _ k r R res ⟨i, X, hX⟩
  have key : ∀ g ∈ Gal k, (X⁻¹ * red R g * X⁻¹⁻¹).val = (((r g)⁻¹.val)ᵀ).map (zk l) := fun g hg => by
    rw [inv_inv]
    have e : ((r g)⁻¹.val)ᵀ.map i = ((r g)⁻¹.val)ᵀ.map (zk l) := by ext a b; simp [ringHom_zmod_eq_zk]
    rw [Units.val_mul, Units.val_mul, hX g hg, e]
    simp [Matrix.mul_assoc]
  refine ⟨X⁻¹, fun g hg => ⟨_, key g hg.1⟩, fun s hs => ?_⟩
  have h0 : (sᵀ)⁻¹.det ≠ 0 := by rw [det_transpose_inv_eq_one s hs]; exact one_ne_zero
  let t : GL (Fin 2) (ZMod l) := Matrix.GeneralLinearGroup.mkOfDetNeZero (sᵀ)⁻¹ h0
  have tv : t.val = (sᵀ)⁻¹ := rfl
  obtain ⟨g, hg, hgt⟩ := res.full t (by rw [tv]; exact det_transpose_inv_eq_one s hs)
  refine ⟨g, ⟨hg, TotallyRealModularity.SLTwoPerfect.mem_gal_cyclotomic_of_modCyclotomic_eq_one ?_⟩, ?_⟩
  · rw [← res.det g hg, hgt, tv]; exact det_transpose_inv_eq_one s hs
  · rw [key g hg, hgt]
    congr 1
    rw [Matrix.coe_units_inv, tv, Matrix.nonsing_inv_nonsing_inv _ (by rw [Matrix.det_transpose, hs]; exact isUnit_one),
      Matrix.transpose_transpose]
end ModularityOverCMFields.ModelFieldAutomorphy
