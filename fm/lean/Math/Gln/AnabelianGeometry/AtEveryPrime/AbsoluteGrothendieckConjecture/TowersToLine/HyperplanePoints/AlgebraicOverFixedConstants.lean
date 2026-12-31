import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.HyperplanePoints.AlgebraicOverFixedConstants
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.Defs

namespace AbsoluteGrothendieck.TowerFormsPoints.PT
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem isAlgebraicOverSubfield_embedding_of_coordinate_atEveryPrime (hg : CrossedProductTowers.GaloisTheoryStatementAtEveryPrime p) (T : Pre0AtEveryPrime A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
    {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC) (hio : IsEmbeddingOverAlgClosure₃AtEveryPrime T G io) (K : Subfield G.CC)
    (hx : isAlgebraicOverSubfield K (io T.x)) (hq : ∀ c : Qb p, isAlgebraicOverSubfield K (G.io (algebraMap (Qb p) ℂ_[p] c))) :
    ∀ b ∈ T.M V, isAlgebraicOverSubfield K (io b) := by
  classical
  intro b hb
  have := (hg X A T V hV).1
  let S : Set G.CC := insert (io T.x) (Set.range fun c : Qb p => G.io (algebraMap (Qb p) ℂ_[p] c))
  let L1 : Subfield G.CC := Subfield.closure ((K : Set G.CC) ∪ S)
  let E : IntermediateField (Qb p) T.KK := (L1.comap io).toIntermediateField fun s => by
    rw [Subfield.mem_comap, hio]
    exact Subfield.subset_closure (Set.mem_union_right _ (Set.mem_insert_of_mem _ ⟨s, rfl⟩))
  have hle : IntermediateField.adjoin (Qb p) {algebraMap (RatFunc (Qb p)) T.KK RatFunc.X} ≤ E :=
    IntermediateField.adjoin_simple_le_iff.mpr
      (Subfield.subset_closure (Set.mem_union_right _ (Set.mem_insert _ _)))
  have hr : ∀ r : RatFunc (Qb p), io (algebraMap (RatFunc (Qb p)) T.KK r) ∈ L1 := fun r => hle (pt_rat r)
  refine pt_alg_trans K S ?_ ?_
  · rintro t (rfl | ⟨c, rfl⟩)
    · exact hx
    · exact hq c
  · let g0 : T.M V := ⟨b, hb⟩
    obtain ⟨Q, hQm, hQ⟩ := Algebra.IsIntegral.isIntegral (R := RatFunc (Qb p)) g0
    let ψ : T.M V →+* G.CC := io.comp (algebraMap (T.M V) T.KK)
    refine ⟨Q.map (ψ.comp (algebraMap (RatFunc (Qb p)) (T.M V))), (hQm.map _).ne_zero, fun k => ?_, ?_⟩
    · rw [Polynomial.coeff_map]
      exact hr _
    · rw [Polynomial.eval_map, show io b = ψ g0 from rfl, ← Polynomial.hom_eval₂, hQ, map_zero]

end

end AbsoluteGrothendieck.TowerFormsPoints.PT
