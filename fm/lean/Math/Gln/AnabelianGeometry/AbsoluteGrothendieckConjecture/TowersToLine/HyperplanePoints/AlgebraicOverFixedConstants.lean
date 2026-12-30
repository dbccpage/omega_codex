import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.HyperplanePoints.Lift

namespace AbsoluteGrothendieck.TowerFormsPoints.PT
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY
noncomputable section

variable {p : ℕ} [Fact p.Prime]

abbrev fixedConstantsThetaField {n : ℕ} (G : GaussField₂ p n) (U : Subgroup (padicInertiaSubgroup p)) : Subfield G.CC :=
  (Subfield.closure (G.io '' GaussFieldAbelConverse.fixSet U ∪ Set.range G.θ)).topologicalClosure

theorem pt_H0_le {n : ℕ} (G : GaussField₂ p n) (U : Subgroup (padicInertiaSubgroup p)) : fixedConstantsThetaField G U ≤ G.FF := by
  have hFFc : IsClosed (G.FF : Set G.CC) := by rw [G.FF_eq]; exact isClosed_closure
  have hsub : ∀ a ∈ Subfield.closure ((G.C' : Set G.CC) ∪ Set.range G.θ), a ∈ G.FF := by
    intro a ha
    rw [← SetLike.mem_coe, G.FF_eq]
    exact subset_closure ha
  refine Subfield.topologicalClosure_minimal _ ?_ hFFc
  refine Subfield.closure_le.mpr (Set.union_subset ?_ ?_)
  · rintro _ ⟨a, -, rfl⟩
    exact hsub _ (Subfield.subset_closure (Set.mem_union_left _ ((G.memIffMemRangeEmbedding _).mpr ⟨a, rfl⟩)))
  · rintro _ ⟨k, rfl⟩
    exact hsub _ (Subfield.subset_closure (Set.mem_union_right _ ⟨k, rfl⟩))

theorem pt_θ_H0 {n : ℕ} (G : GaussField₂ p n) (U : Subgroup (padicInertiaSubgroup p)) (k : Fin n) : G.θ k ∈ fixedConstantsThetaField G U :=
  Subfield.le_topologicalClosure _ (Subfield.subset_closure (Set.mem_union_right _ ⟨k, rfl⟩))

theorem isAlgebraicOverSubfield_fixedConstantsThetaField {n : ℕ} (G : GaussField₂ p n) (U : Subgroup (padicInertiaSubgroup p)) (c : Qb p) :
    isAlgebraicOverSubfield (fixedConstantsThetaField G U) (G.io (algebraMap (Qb p) ℂ_[p] c)) := by
  have hfix : ∀ q : ℚ_[p], G.io (algebraMap (Qb p) ℂ_[p] (algebraMap ℚ_[p] (Qb p) q)) ∈ fixedConstantsThetaField G U := by
    intro q
    refine Subfield.le_topologicalClosure _ (Subfield.subset_closure (Set.mem_union_left _ ⟨_, fun u _ => ?_, rfl⟩))
    show ((u : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • algebraMap (Qb p) ℂ_[p] (algebraMap ℚ_[p] (Qb p) q) = _
    refine (padicAbsGalois_smul_coe _ _).trans ?_
    exact congrArg (algebraMap (Qb p) ℂ_[p]) (((u : padicInertiaSubgroup p) : padicAbsGaloisGroup p).commutes q)
  have hc : IsIntegral ℚ_[p] c := Algebra.IsIntegral.isIntegral c
  let ψ : Qb p →+* G.CC := G.io.comp (algebraMap (Qb p) ℂ_[p])
  refine ⟨(minpoly ℚ_[p] c).map (ψ.comp (algebraMap ℚ_[p] (Qb p))), ((minpoly.monic hc).map _).ne_zero,
    fun k => ?_, ?_⟩
  · rw [Polynomial.coeff_map]
    exact hfix _
  · rw [Polynomial.eval_map, show G.io (algebraMap (Qb p) ℂ_[p] c) = ψ c from rfl, ← Polynomial.hom_eval₂,
      ← Polynomial.aeval_def, minpoly.aeval, map_zero]

variable {X : Ctx p} {A : Arith X}

theorem isAlgebraicOverSubfield_embedding_of_coordinate (hg : CrossedProductTowers.GaloisTheoryStatement p) (T : Pre0 A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
    {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC) (hio : IsEmbeddingOverAlgClosure₃ T G io) (K : Subfield G.CC)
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
