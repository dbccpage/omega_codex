import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SolutionDefs
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.Continuity
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.DualNumberGroupLift
open ArtinSoluble TrivSqZeroExt

variable {K : Type} [CommRing K]

noncomputable def scale₃ (c : K) : DualNumber K →+* DualNumber K where
  toFun z := inl z.fst + inr (c * z.snd)
  map_one' := by ext <;> simp
  map_mul' a b := by ext <;> simp; ring
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp; ring

theorem epsilonScaling_apply (c : K) (z : DualNumber K) : scale₃ c z = inl z.fst + inr (c * z.snd) := rfl

theorem inl_mul_cancel [IsDomain K] {s : K} (hs : s ≠ 0) {z z' : DualNumber K} (h : inl s * z = inl s * z') :
    z = z' := by
  have h1 := congrArg fst h
  have h2 := congrArg snd h
  simp at h1 h2
  ext
  · exact h1.resolve_right hs
  · exact h2.resolve_right hs

theorem jacobson_le_dual :
    Ring.jacobson K ≤ (Ring.jacobson (DualNumber K)).comap (algebraMap K (DualNumber K)) := by
  intro r hr
  rw [Ideal.mem_comap, ← Ideal.jacobson_bot, Ideal.mem_jacobson_bot]
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_bot] at hr
  intro z
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
  simpa [TrivSqZeroExt.algebraMap_eq_inl] using hr z.fst

noncomputable def epsLin (c : K) : DualNumber K →ₗ[K] DualNumber K :=
  (TrivSqZeroExt.inrHom K K).comp ((c • LinearMap.id).comp (TrivSqZeroExt.sndHom K K))

theorem epsLin_apply (c : K) (z : DualNumber K) : epsLin c z = inr (c * z.snd) := by
  simp [epsLin]

end ArtinAllFieldsProofs.DualNumberGroupLift
