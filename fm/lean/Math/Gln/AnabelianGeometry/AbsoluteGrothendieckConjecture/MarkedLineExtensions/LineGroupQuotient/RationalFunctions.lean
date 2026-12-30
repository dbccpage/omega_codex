import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineGroupQuotient.FieldAction

namespace AbsoluteGrothendieck.LocalLinesDensityOne.LineGroupQuotient
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.LocalLinesDensityOne
open scoped IntermediateField
noncomputable section
variable {p : ℕ} [Fact p.Prime] {KK : Type} [Field KK] [Algebra (Qb p) KK]

def ratFuncEvalTranscendental (t : KK) (htr : Transcendental (Qb p) t) : RatFunc ℚ_[p] →+* KK :=
  RatFunc.liftRingHom (Polynomial.eval₂RingHom ((algebraMap (Qb p) KK).comp (algebraMap ℚ_[p] (Qb p))) t)
    fun q hq ↦ by
      rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
      intro h0
      apply htr
      refine ⟨q.map (algebraMap ℚ_[p] (Qb p)), Polynomial.map_ne_zero (nonZeroDivisors.ne_zero hq), ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      exact h0

theorem ratFuncEvalTranscendental_poly (t : KK) (htr : Transcendental (Qb p) t) (q : Polynomial ℚ_[p]) :
    ratFuncEvalTranscendental t htr (algebraMap _ _ q) = q.eval₂ ((algebraMap (Qb p) KK).comp (algebraMap ℚ_[p] (Qb p))) t := by
  rw [ratFuncEvalTranscendental, RatFunc.liftRingHom_algebraMap]
  rfl

theorem ratFuncEvalTranscendental_X₂ (t : KK) (htr : Transcendental (Qb p) t) : ratFuncEvalTranscendental t htr RatFunc.X = t := by
  rw [← RatFunc.algebraMap_X, ratFuncEvalTranscendental_poly, Polynomial.eval₂_X]

theorem ratFuncEvalTranscendental_C₂ (t : KK) (htr : Transcendental (Qb p) t) (c : ℚ_[p]) :
    ratFuncEvalTranscendental t htr (RatFunc.C c) = algebraMap (Qb p) KK (algebraMap ℚ_[p] (Qb p) c) := by
  rw [← RatFunc.algebraMap_C, ratFuncEvalTranscendental_poly, Polynomial.eval₂_C]
  rfl

variable {k : Type} [Field k] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {pr : E →* AbsGaloisGroup₂ k} {ι : Kb k →+* Qb p} {N : Subgroup E}
  {ac : Gam pr p ι →* RingAut KK} {t : KK} {m : ℕ} {x : Fin (m + 3) → E} {y : Fin (m + 2) → ℚ_[p]}

theorem isAlgebraic_over_ratFunc_padic (hT : IsGaloisFieldOverLine pr x p ι N ac t y) [Algebra ℚ_[p] KK] [IsScalarTower ℚ_[p] (Qb p) KK]
    [Algebra (RatFunc ℚ_[p]) KK] [IsScalarTower ℚ_[p] (RatFunc ℚ_[p]) KK]
    (hXK : algebraMap (RatFunc ℚ_[p]) KK RatFunc.X = t) (z : KK) : IsAlgebraic (RatFunc ℚ_[p]) z := by
  let A := algebraicClosure (RatFunc ℚ_[p]) KK
  have hle : ((Qb p)⟮t⟯ : IntermediateField (Qb p) KK).toSubfield ≤ A.toSubfield := by
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
    rintro _ (⟨s, rfl⟩ | h)
    · show _ ∈ A
      rw [mem_algebraicClosure_iff]
      exact ((Algebra.IsAlgebraic.isAlgebraic s : IsAlgebraic ℚ_[p] s).algebraMap (A := KK)).tower_top _
    · rw [Set.mem_singleton_iff.1 h, ← hXK]
      exact mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap _)
  let i : (Qb p)⟮t⟯ →+* A :=
    { toFun := fun w ↦ ⟨w, hle w.2⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl,
      map_add' := fun _ _ ↦ rfl }
  let _ : Algebra (Qb p)⟮t⟯ A := i.toAlgebra
  have : IsScalarTower (Qb p)⟮t⟯ A KK := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact ((hT.alg z).tower_top A).restrictScalars _

end
end AbsoluteGrothendieck.LocalLinesDensityOne.LineGroupQuotient
