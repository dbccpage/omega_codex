import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LiftingAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA Filter IsLocalRing Function
open scoped Classical Matrix

theorem res_onto {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n : ℕ} (S : D.K.Lev)
    (le : plainSolutionIdeal O (0 : Exp Empty n) D.K.G S ≤ (sols O n S).comap (plainToLadder O D n)) :
    ∀ u : 𝒰 O D.K n ⧸ sols O n S, ∃ a : PlainUniversalRing O D Empty n ⧸ plainSolutionIdeal O (0 : Exp Empty n) D.K.G S,
      u - Ideal.quotientMap (sols O n S) (plainToLadder O D n).toRingHom le a ∈ maximalIdeal (𝒰 O D.K n ⧸ sols O n S) := by
  intro u
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective u
  refine ⟨Ideal.Quotient.mk _ (algebraMap O _ (Ser.const O r)), ?_⟩
  have h := IsLocalHom.of_surjective (Ideal.Quotient.mk (sols O n S)) Ideal.Quotient.mk_surjective
  show Ideal.Quotient.mk (sols O n S) r - Ideal.Quotient.mk (sols O n S) (plainToLadder O D n (algebraMap O _ (Ser.const O r))) ∈ _
  rw [AlgHom.commutes, ← map_sub]
  exact map_nonunit (Ideal.Quotient.mk (sols O n S)) _ (Ser.sub_const_mem_max r)

end ArtinAllFieldsProofs.LiftingAtP
