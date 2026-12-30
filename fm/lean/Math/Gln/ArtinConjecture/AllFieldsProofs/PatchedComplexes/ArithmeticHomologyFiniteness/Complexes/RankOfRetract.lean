import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.SmoothModuleDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open CategoryTheory Limits

namespace ArtinAllFieldsProofs.NeatLevelResolution

theorem rankAt_retract {R : Type} [CommRing R] {Y Y' : ArtinAllFields.OperatorCalculus.Cx R} (inc : Y ⟶ Y') (tr : Y' ⟶ Y) (u q : R) (hu : IsUnit u)
    {c b : ℕ} (le : c ≤ b) (comp : inc ≫ tr = (u * q ^ c) • 𝟙 Y) (i : ℤ) (h' : ArtinAllFields.OperatorCalculus.RankAt (.id R) (𝟙 Y') i 0) :
    ArtinAllFields.OperatorCalculus.RankAt (.id R) (q ^ b • 𝟙 Y) i 0 := by
  obtain ⟨h, hh, α, β, s, t, e⟩ := h'
  rw [show RingHom.ker (RingHom.id R) = ⊥ from RingHom.injective_iff_ker_eq_bot _ |>.1 Function.injective_id, Submodule.bot_smul, Submodule.mem_bot] at e
  obtain rfl : s = 0 := by ext x k; exact k.elim0
  rw [Limits.zero_comp, sub_zero, sub_sub, sub_eq_zero, HomologicalComplex.id_f] at e
  refine ⟨h * u, hh.mul hu, q ^ (b - c) • inc.f i ≫ α ≫ tr.f (i - 1), q ^ (b - c) • inc.f (i + 1) ≫ β ≫ tr.f i, 0, 0, ?_⟩
  have k : (u * q ^ c) • 𝟙 (Y.X i) = inc.f i ≫ tr.f i := by simpa using (congr(($comp).f i)).symm
  have k' : q ^ (b - c) • h • (u * q ^ c) • 𝟙 (Y.X i) = q ^ (b - c) • (inc.f i ≫ (h • 𝟙 (Y'.X i)) ≫ tr.f i) := by rw [k]; simp
  rw [e] at k'
  convert Submodule.zero_mem _
  rw [Limits.zero_comp, sub_zero, sub_sub, sub_eq_zero, HomologicalComplex.smul_f_apply, HomologicalComplex.id_f, smul_smul]
  convert k' using 1
  · rw [smul_smul, smul_smul]; congr 1
    rw [show b = b - c + c by omega, pow_add, Nat.add_sub_cancel]; ring
  · simp

end ArtinAllFieldsProofs.NeatLevelResolution
