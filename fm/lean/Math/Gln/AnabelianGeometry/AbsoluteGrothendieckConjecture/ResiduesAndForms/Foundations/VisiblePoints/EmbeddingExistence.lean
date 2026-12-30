import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.VisiblePoints.TraceStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveAndResidues.ConjugatePoints

open MvPolynomial

open scoped IntermediateField.algebraAdjoinAdjoin

noncomputable section

namespace AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂

theorem exists_adjoin_algHom_apply_eq (k0 Ω : Type) [Field k0] [Field Ω] [Algebra k0 Ω] {n : ℕ} (v v' : Fin n → Ω)
    (hs : sameVanishingIdeal k0 v v') :
    ∃ σ : IntermediateField.adjoin k0 (Set.range v) →ₐ[k0] Ω,
      ∀ j, σ ⟨v j, IntermediateField.subset_adjoin k0 _ ⟨j, rfl⟩⟩ = v' j := by
  classical
  obtain ⟨σA, hσA⟩ := exists_hom_aeval_range_of_ker_le (k := k0) (L := Ω) v (algebraMap k0 Ω) v'
    (fun P hP => (hs P).mp (by rw [← MvPolynomial.aeval_def]; exact hP))
  let gR : (aeval (R := k0) v).range →ₐ[k0] Ω :=
    { σA with
      commutes' := fun c => by
        have e : (algebraMap k0 (aeval (R := k0) v).range c) =
            ⟨aeval v (C c), AlgHom.mem_range_self _ _⟩ := Subtype.ext (by simp)
        simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
          MonoidHom.coe_coe]
        rw [e, hσA, eval₂_C] }
  have hgR : ∀ P, gR ⟨aeval v P, AlgHom.mem_range_self _ P⟩ = eval₂ (algebraMap k0 Ω) v' P :=
    fun P => hσA P
  have hinjR : Function.Injective gR := by
    rw [injective_iff_map_eq_zero]
    intro z h0
    obtain ⟨P, hP⟩ := z.2
    have hz : z = ⟨aeval v P, AlgHom.mem_range_self _ P⟩ := Subtype.ext hP.symm
    rw [hz, hgR] at h0
    rw [hz]
    apply Subtype.ext
    simp only [ZeroMemClass.coe_zero]
    rw [MvPolynomial.aeval_def]
    exact (hs P).mpr h0
  have heq := Algebra.adjoin_range_eq_range_aeval k0 v
  let g : Algebra.adjoin k0 (Set.range v) →ₐ[k0] Ω :=
    gR.comp (Subalgebra.equivOfEq _ _ heq).toAlgHom
  have hg : Function.Injective g := hinjR.comp (Subalgebra.equivOfEq _ _ heq).injective
  refine ⟨IsFractionRing.liftAlgHom (K := IntermediateField.adjoin k0 (Set.range v)) hg,
    fun j => ?_⟩
  have e1 : (⟨v j, IntermediateField.subset_adjoin k0 _ ⟨j, rfl⟩⟩ :
      IntermediateField.adjoin k0 (Set.range v)) =
      algebraMap (Algebra.adjoin k0 (Set.range v)) (IntermediateField.adjoin k0 (Set.range v))
        ⟨v j, Algebra.subset_adjoin ⟨j, rfl⟩⟩ := rfl
  rw [e1, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  have e2 : Subalgebra.equivOfEq _ _ heq ⟨v j, Algebra.subset_adjoin ⟨j, rfl⟩⟩ =
      ⟨aeval v (X j), AlgHom.mem_range_self _ _⟩ := Subtype.ext (by simp)
  show gR (Subalgebra.equivOfEq _ _ heq ⟨v j, Algebra.subset_adjoin ⟨j, rfl⟩⟩) = v' j
  rw [e2, hgR, eval₂_X]

theorem componentEmbeddingsVisiblePoints_thm {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K] (hK : isDiscretelyValuedNorm K) {d : ℕ} {HH : Type} [Field HH]
    [Algebra (GaussCompletion K d) HH] [FiniteDimensional (GaussCompletion K d) HH] [IsGalois (GaussCompletion K d) HH]
    {D' : Fin (d + 1) → Derivation ℤ HH HH} {Y : Type} [Fintype Y]
    {u : Y → Fin (d + 1) → HH} {M : Y → HH} {Γ : Type} [Fintype Γ] {x : Γ → Fin (d + 1) → K}
    (h : isHyperplaneMomentData K d HH D' u M x) (Ω : Type) [Field Ω] [Algebra HH Ω]
    (k0 : Type) [Field k0] [Algebra k0 Ω] (y y' : Y)
    (hs : sameVanishingIdeal k0 (fun j => algebraMap HH Ω (u y j)) (fun j => algebraMap HH Ω (u y' j))) :
    ∃ σ : IntermediateField.adjoin k0 (Set.range (fun j => algebraMap HH Ω (u y j))) →ₐ[k0] Ω,
      ∀ j, σ ⟨algebraMap HH Ω (u y j), IntermediateField.subset_adjoin k0 _ ⟨j, rfl⟩⟩ =
        algebraMap HH Ω (u y' j) :=
  exists_adjoin_algHom_apply_eq k0 Ω _ _ hs

theorem componentEmbeddingsVisiblePoints_check : componentEmbeddingsVisiblePoints = type_of% @componentEmbeddingsVisiblePoints_thm := rfl

end AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂
