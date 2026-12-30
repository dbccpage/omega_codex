import Gln.GaussianModel.FiniteCovers.Algebraicity.Defs
import Gln.GaussianModel.FiniteCovers.Algebraicity.Surface.Main
import Gln.GaussianModel.FiniteCovers.Algebraicity.Chebotarev.Main

namespace FiniteCoverTheory
open GaussianFoundations GaussianFoundations.Motives FiniteCoverTheory.DivisibilityMarkings FiniteCoverTheory.DivisibilityMarkings.Surf

variable {Z : Flow} {L : Lin} [World L] [Sheaves L] [Places L] (S : Stage L Z)

theorem Stage.existence_of_roots
    (h : ∀ (G : Type) [Group G] [Fintype G] (K : Av.Cells S.Θ.primes G), Av.Square K → HasRoots (Nat.card G) K.Split) : S.Existence := by
  intro H z one
  have := ChebotarevSplittingField.finiteIndex H.isOpen
  have c : IsClosed (H.1.normalCore : Set Z) := Subgroup.normalCore_isClosed _ H.isClosed
  have o := Subgroup.isOpen_of_isClosed_of_finiteIndex _ c
  have real t : Z.real t ∈ H.1.normalCore := Set.eq_univ_iff_forall.1 ((IsClopen.preimage ⟨c, o⟩ Z.continuous_real).eq_univ ⟨0, by simp⟩) t
  have : Z.ker.Normal := MonoidHom.normal_ker _
  obtain ⟨Z', q, k⟩ : ∃ (Z' : Flow) (q : Z.Hom Z'), ∀ z, q z = 1 ↔ z ∈ H.1.normalCore ⊓ Z.ker :=
    ⟨_, Z.toQuotient (H.1.normalCore ⊓ Z.ker) (c.inter Z.isCompact_ker.isClosed) inf_le_right, fun _ => Z.toQuotient_eq_one ..⟩
  let f : Z →* Z'.ker := colour.comp q.1.1
  have onto : Function.Surjective f := Function.Surjective.comp (g := colour) (fun σ => ⟨σ, colour_coe σ⟩) q.surjective
  have e : f.ker = H.1.normalCore := by
    ext z
    rw [MonoidHom.mem_ker, Subtype.ext_iff, show (f z).1 = q (Z.phase z) by
      rw [Flow.phase_apply, map_mul, q.map_real, ← q.pos_map]; rfl]
    exact (k _).trans ((and_iff_left (Z.pos_phase z)).trans (Subgroup.mul_mem_cancel_left _ (real _)))
  have card : H.1.normalCore.index = Nat.card Z'.ker := e ▸ Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f onto).toEquiv
  have := @Fintype.ofFinite Z'.ker (Nat.finite_of_card_ne_zero (card ▸ Subgroup.FiniteIndex.index_ne_zero))
  obtain ⟨K, split, ⟨Q⟩⟩ := S.exists_square (.ofHom q)
  exact H.1.normalCore_le (S.mem_of_hasRoots o (split.mono fun p s m => s (e.ge m)) (card ▸ h _ K Q) z one)

end FiniteCoverTheory
