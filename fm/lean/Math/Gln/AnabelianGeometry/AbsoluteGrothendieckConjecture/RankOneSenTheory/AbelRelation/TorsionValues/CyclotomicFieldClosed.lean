import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.Statement

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅

noncomputable section

variable {p : ℕ} [Fact p.Prime]

example : NormedSpace ℚ_[p] ℂ_[p] := inferInstance

theorem isClosed_cyclotomicSubfield {n : ℕ} {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ (p ^ n)) :
    IsClosed ((cyclotomicSubfield p ζ : Subfield ℂ_[p]) : Set ℂ_[p]) := by
  have hpos : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  have hint : IsIntegral ℚ_[p] ζ := by
    refine ⟨Polynomial.X ^ (p ^ n) - Polynomial.C 1, Polynomial.monic_X_pow_sub_C 1 hpos.ne', ?_⟩
    rw [← Polynomial.aeval_def]
    simp [hζ.pow_eq_one]
  have : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] {ζ}) :=
    IntermediateField.adjoin.finiteDimensional hint
  have e : ((cyclotomicSubfield p ζ : Subfield ℂ_[p]) : Set ℂ_[p]) =
      ((IntermediateField.adjoin ℚ_[p] {ζ}).toSubalgebra.toSubmodule : Set ℂ_[p]) := by
    rw [cyclotomicSubfield]
    rfl
  rw [e]
  exact Submodule.closed_of_finiteDimensional _

theorem ιE_cont {n : ℕ} {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ (p ^ n))
    (ιE : cyclotomicSubfield p ζ →+* ℂ_[p]) (hιE : ∀ q : ℚ_[p], ιE ⟨algebraMap ℚ_[p] ℂ_[p] q,
      Subfield.subset_closure (Or.inl ⟨q, rfl⟩)⟩ = algebraMap ℚ_[p] ℂ_[p] q) :
    Continuous ιE := by
  have hpos : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  have hint : IsIntegral ℚ_[p] ζ := by
    refine ⟨Polynomial.X ^ (p ^ n) - Polynomial.C 1, Polynomial.monic_X_pow_sub_C 1 hpos.ne', ?_⟩
    rw [← Polynomial.aeval_def]
    simp [hζ.pow_eq_one]
  set K := IntermediateField.adjoin ℚ_[p] {ζ} with hK
  have hfd : FiniteDimensional ℚ_[p] K := IntermediateField.adjoin.finiteDimensional hint
  set M : Submodule ℚ_[p] ℂ_[p] := K.toSubalgebra.toSubmodule with hM
  have hfdM : FiniteDimensional ℚ_[p] M := hfd
  have hmem : ∀ x : ℂ_[p], x ∈ M ↔ x ∈ cyclotomicSubfield p ζ := fun x => Iff.rfl
  let g : M →ₗ[ℚ_[p]] ℂ_[p] :=
    { toFun := fun x => ιE ⟨x, (hmem x).1 x.2⟩
      map_add' := fun x y => by
        rw [← map_add]; rfl
      map_smul' := fun q x => by
        have e : (⟨(q • x : M), (hmem _).1 (q • x).2⟩ : cyclotomicSubfield p ζ) =
            ⟨algebraMap ℚ_[p] ℂ_[p] q, Subfield.subset_closure (Or.inl ⟨q, rfl⟩)⟩ *
              ⟨x, (hmem x).1 x.2⟩ := by
          apply Subtype.ext
          show q • (x : ℂ_[p]) = algebraMap ℚ_[p] ℂ_[p] q * x
          rw [Algebra.smul_def]
        simp only [RingHom.id_apply]
        rw [e, map_mul, hιE, Algebra.smul_def] }
  have hg : Continuous g := LinearMap.continuous_of_finiteDimensional g
  have hc : Continuous fun x : cyclotomicSubfield p ζ => (⟨(x : ℂ_[p]), (hmem _).2 x.2⟩ : M) :=
    continuous_subtype_val.subtype_mk _
  have : (ιE : cyclotomicSubfield p ζ → ℂ_[p]) = g ∘ fun x : cyclotomicSubfield p ζ => (⟨(x : ℂ_[p]), (hmem _).2 x.2⟩ : M) := by
    funext x; rfl
  rw [this]
  exact hg.comp hc

end

end AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
