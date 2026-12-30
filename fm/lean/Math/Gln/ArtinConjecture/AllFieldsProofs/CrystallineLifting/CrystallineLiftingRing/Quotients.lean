import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.CrystallineLiftingRing.Coefficients
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option linter.style.haveILetI false
noncomputable section
namespace ArtinAllFieldsProofs.CrystallineLiftingRing
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal ArtinAllFieldsProofs.CrystallinePath
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime]

section
variable {E : PField p} [FiniteDimensional ℚ_[p] E] (R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (J : Ideal R.R)

def qAlg : Algebra (IntegerSubring₂ E) (R.R ⧸ J) :=
  ((Ideal.Quotient.mk J).comp ((algebraMap (LocalLiftingRing.OE E) R.R).comp (integersRingEquiv₂ E).toRingHom)).toAlgebra

theorem qAlg_apply (a : IntegerSubring₂ E) :
    @algebraMap _ _ _ _ (qAlg R J) a = Ideal.Quotient.mk J (algebraMap (LocalLiftingRing.OE E) R.R (integersRingEquiv₂ E a)) := rfl

theorem q_nontriv (hJ : J ≠ ⊤) : Nontrivial (R.R ⧸ J) := Ideal.Quotient.nontrivial_iff.2 hJ

theorem quotient_isCNL (hJ : J ≠ ⊤) : @CA.IsCNL (R.R ⧸ J) _ := by
  haveI := R.complete
  haveI := q_nontriv R J hJ
  exact CA.isCNL_of_surjective_of_nontrivial (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective

theorem q_mk_loc (hJ : J ≠ ⊤) : haveI := quotient_isCNL R J hJ; IsLocalHom (Ideal.Quotient.mk J) := by
  haveI := quotient_isCNL R J hJ
  exact Function.Surjective.isLocalHom _ Ideal.Quotient.mk_surjective

theorem q_loc (hJ : J ≠ ⊤) : letI := qAlg R J; haveI := quotient_isCNL R J hJ;
    IsLocalHom (algebraMap (IntegerSubring₂ E) (R.R ⧸ J)) := by
  letI := qAlg R J
  haveI := quotient_isCNL R J hJ
  haveI := q_mk_loc R J hJ
  refine ⟨fun a ha => ?_⟩
  by_contra hn
  have h1 : algebraMap (LocalLiftingRing.OE E) R.R (integersRingEquiv₂ E a) ∈ IsLocalRing.maximalIdeal R.R := R.lam _ (IntegerSubring₂.not_isUnit.1 hn)
  rw [qAlg_apply] at ha
  exact (IsLocalRing.mem_maximalIdeal _).1 h1 ((isUnit_map_iff (Ideal.Quotient.mk J) _).1 ha)

theorem q_fin (hJ : J ≠ ⊤) : haveI := quotient_isCNL R J hJ; Finite (IsLocalRing.ResidueField (R.R ⧸ J)) := by
  letI := qAlg R J
  haveI := quotient_isCNL R J hJ
  haveI := q_loc R J hJ
  haveI := q_mk_loc R J hJ
  refine Finite.of_surjective (IsLocalRing.ResidueField.map (algebraMap (IntegerSubring₂ E) (R.R ⧸ J))) fun y => ?_
  obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective y
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨o, ho⟩ := R.res r
  refine ⟨IsLocalRing.residue _ ((integersRingEquiv₂ E).symm o), ?_⟩
  rw [IsLocalRing.ResidueField.map_residue]
  show Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _
  rw [Ideal.Quotient.eq, qAlg_apply, RingEquiv.apply_symm_apply, ← map_sub]
  have := map_nonunit (Ideal.Quotient.mk J) _ ho
  rw [← neg_sub, map_neg]
  exact (Ideal.neg_mem_iff _).2 this

theorem q_max (hJ : J ≠ ⊤) : haveI := quotient_isCNL R J hJ;
    IsLocalRing.maximalIdeal (R.R ⧸ J) = (IsLocalRing.maximalIdeal R.R).map (Ideal.Quotient.mk J) := by
  haveI := quotient_isCNL R J hJ
  exact (IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective).symm

theorem algebraMap_integer_mem_maximalIdeal (a : IntegerSubring₂ E) (ha : ‖(a : PadicAlgCl p)‖ < 1) :
    algebraMap (LocalLiftingRing.OE E) R.R (integersRingEquiv₂ E a) ∈ IsLocalRing.maximalIdeal R.R := R.lam _ ha
end

end ArtinAllFieldsProofs.CrystallineLiftingRing
