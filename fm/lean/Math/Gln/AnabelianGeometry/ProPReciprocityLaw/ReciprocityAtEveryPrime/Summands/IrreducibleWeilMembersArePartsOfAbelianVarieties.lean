import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.WeilLayerStatements
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.AbelianSummands.MembersInTateModules
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TateModule.Motives

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Summands

open Filter Matrix Module AnabelianReciprocityLaw ProP.Count ProP.Motives ProP.Motives.GlobalMembers
open Eigenforms (Automorphism)
open Eigenforms.Summands (nonempty_layer isSubquotient_layer)

variable {p : ℕ} [Fact p.Prime]

theorem isTateSubrepresentation {g : ℕ} {K P : Type} [Field K] [NumberField K] {X : Extension K} [Group P]
    [TopologicalSpace P] {m : Marking X P} {t : Character p P} {ι : AlgebraicClosure K →+* PadicAlgCl p}
    {Ψ : Automorphism p → MulAut P} (hΨ : m.Induces ι (globalGalois _) Ψ) (ht : IsOpen (t.ker : Set P))
    (weil : Galois.AbelianIffWeil) (hX : IsWeil p g X)
    (pos : 0 < finrank (PadicAlgCl p) (Member t)) (irreducible : ActsIrreducibly t (globalGalois _) Ψ) :
    IsTateSubrepresentation fun σ => memberAction t (Ψ σ) := by
  rw [Subspace.dual_finrank_eq] at pos
  have := Module.finite_of_finrank_pos pos
  obtain ⟨Y⟩ := nonempty_levelAction m ht
  obtain ⟨V⟩ := nonempty_layer Y.toLevel hX.surface hX.unmarked
  let b := finBasis (PadicAlgCl p) (cohomology t)
  obtain ⟨s, hs⟩ := Y.exists_rep b (fun _ hf => hf.1) Y.comp_mem_cohomology
  have span := Y.span_eq_top hs hΨ irreducible _ univ_mem
  rw [Set.image_univ] at span
  obtain ⟨A, T, i, simple, injective, hi⟩ := exists_tate pos span <|
    Galois.abelianSubquotient Galois.jordanHolder _ _ _ _ _ _ (isSubquotient_layer hX.surface hX.unmarked Y V hs)
      ((weil _ _ _ _).1.2 (hX.layers _ V))
  refine ⟨Y.L, inferInstance, inferInstance, ι.comp Y.τ.toRingEquiv.toRingHom, A, T,
    i ∘ₗ b.dualBasis.equivFun.toLinearMap, simple, injective.comp b.dualBasis.equivFun.injective, ?_⟩
  filter_upwards [Y.eventually_exists_aut hΨ univ_mem] with σ ⟨r, _, hσ, hr⟩
  refine ⟨Y.proj r, hσ, fun v => (congrArg i ?_).trans (hi _ _)⟩
  rw [← hr, ← Y.toMatrix_memberAction hs]
  exact (LinearMap.toMatrix_mulVec_repr b.dualBasis b.dualBasis _ v).symm

theorem weilMembersAreParts_of_abelianIffWeil (weil : AnabelianReciprocityLaw.Galois.AbelianIffWeil) (quotient : AnabelianReciprocityLaw.Motives.QuotientOfJacobian)
    (lattices : AbelianUniformBounds.LatticeUniformBounds) : WeilMembersAreParts p := fun g K _ _ X θ Ψ V t j hX hΨ ht pos irreducible => by
  have := nontrivial_of_finrank_pos pos
  obtain ⟨κ, hκ⟩ := changeOfEmbedding j _ _ (fun σ => memberAction t (restrictAut V.toSubgroup (Ψ σ))) Set.finite_empty
  obtain ⟨A⟩ := Two.Tate.subquotientsAreEigenspaces (faltings_of_lattices p lattices) _ κ _ _ irreducible <|
    uniformisation quotient (jacobiansExist p) _ κ _ _
      (isTateSubrepresentation (hΨ.restrict V.isOpen) ht weil hX pos irreducible)
  obtain ⟨B, -⟩ := Two.Tate.eigenspacesAreParts _ κ _ _ _ Set.finite_empty A
  exact (hκ B).nonempty

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Summands
