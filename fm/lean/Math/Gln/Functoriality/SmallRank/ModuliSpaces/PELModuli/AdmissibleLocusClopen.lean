import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.AdmissibleClopen
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.ValuativeReduction
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Defs02
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Statements
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Markings
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.ShimuraVarietyExistence
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.LieAlgebraStatements
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open IsLocalRing
noncomputable section
namespace SG.Adm
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.Adm
export _root_.UnitaryShimuraModels.Adm (comap_eq exists_val)
open AbS
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D}

theorem good_val {K : Type} [Field K] [IsAlgClosed K] (A : ValuationSubring K)
    (hu : ∀ m : ℕ, 0 < m → IsUnit (m : A)) (v : NaiveModuliObject₃ i A) {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    {φ : A →+* Ω} {u : NaiveModuliObject₃ i Ω} {gA : u.X.A ⟶ v.X.A} (hb : v.IsNaiveObjectBaseChange₃ φ u gA) : Good hb := by
  have := v.X.bundle.proper
  refine good_of hu A.subtype v (fun z => ?_) (fun x x' e => ?_) (fun n z hn hz => ?_) hb
  · obtain ⟨y, hy, -⟩ := ReductionValuativeLifting.existsUnique_valuative_lift A v.X.f z.1 (𝟙 _) (z.2.trans (Category.comp_id _).symm)
    exact ⟨⟨y, hy.1⟩, Subtype.ext hy.2⟩
  · have e' : spm A.subtype ≫ x.1 = spm A.subtype ≫ x'.1 := congrArg Subtype.val e
    have h0 : (spm A.subtype ≫ x.1) ≫ v.X.f = spm A.subtype ≫ 𝟙 _ := by rw [Category.assoc, x.2]
    exact Subtype.ext ((ReductionValuativeLifting.existsUnique_valuative_lift A v.X.f _ (𝟙 _) h0).unique ⟨x.2, rfl⟩ ⟨x'.2, e'.symm⟩)
  · have hz0 : z ≠ 0 := by
      rintro rfl
      rw [zero_pow hn.ne'] at hz
      exact zero_ne_one hz
    have hzA : z ∈ A := by
      rcases A.mem_or_inv_mem z with h | h
      · exact h
      · have e : z = (z⁻¹) ^ (n - 1) := by
          have e1 : z * z ^ (n - 1) = 1 := by rw [← pow_succ', Nat.sub_add_cancel hn, hz]
          rw [inv_pow]
          exact eq_inv_of_mul_eq_one_left e1
        rw [e]
        exact pow_mem h _
    exact ⟨⟨z, hzA⟩, Subtype.ext hz, rfl⟩



theorem markingSpecializationInvariant_holds₃ : MarkingSpecializationInvariant := by
  intro k _ _ D i T _ _ _ u x y hxy
  obtain ⟨K, _, _, A, ψ, h1, h2⟩ := exists_val x y ((PrimeSpectrum.le_iff_specializes x y).2 hxy)
  let κ := AlgebraicClosure (ResidueField A)
  let ρ : A →+* κ := (algebraMap (ResidueField A) κ).comp (residue A)
  have hρ : RingHom.ker (ρ.comp ψ) = y.asIdeal := by
    ext t
    rw [RingHom.mem_ker, ← h2]
    show algebraMap (ResidueField A) κ _ = 0 ↔ _
    rw [map_eq_zero_iff _ (algebraMap (ResidueField A) κ).injective, residue_eq_zero_iff]
  have hq : ∀ m : ℕ, 0 < m → IsUnit (m : T) := fun m hm => by
    have := ((Nat.cast_ne_zero.2 hm.ne' : (m : ℚ) ≠ 0).isUnit).map (algebraMap ℚ T)
    simpa using this
  have hu : ∀ m : ℕ, 0 < m → IsUnit (m : A) := fun m hm => by
    have := (hq m hm).map ψ
    simpa using this
  have c₀ : CharZero K := charZero_of_injective_ringHom ((A.subtype.comp ψ).comp (algebraMap ℚ T)).injective
  have c₁ : CharZero κ := charZero_of_injective_ringHom ((ρ.comp ψ).comp (algebraMap ℚ T)).injective
  have bc := (objectBaseChange_of_baseChange bcEx_holds bcHom_holds)
  obtain ⟨v, gv, hv⟩ := (bc k D T A ψ).1 i u
  obtain ⟨u₁, g₁, h₁⟩ := (bc k D T K (A.subtype.comp ψ)).1 i u
  obtain ⟨u₂, g₂, h₂⟩ := (bc k D T κ (ρ.comp ψ)).1 i u
  obtain ⟨_, ha⟩ := baseChange_comp_cancel₂ hv h₁
  obtain ⟨_, hb⟩ := baseChange_comp_cancel₂ hv h₂
  have e₁ := comap_eq _ x h1
  have e₂ := comap_eq _ y hρ
  constructor
  · intro h
    have m₁ : MarkAt u₁ := markingWellDefined_holds₃ k D i T u K _ u₁ g₁ h₁ (by rw [e₁]; exact h)
    exact ⟨κ, inferInstance, inferInstance, _, u₂, g₂, h₂, e₂,
      mark_transfer hu (good_val A hu v ha) (good_val A hu v hb) m₁⟩
  · intro h
    have m₂ : MarkAt u₂ := markingWellDefined_holds₃ k D i T u κ _ u₂ g₂ h₂ (by rw [e₂]; exact h)
    exact ⟨K, inferInstance, inferInstance, _, u₁, g₁, h₁, e₁,
      mark_transfer hu (good_val A hu v hb) (good_val A hu v ha) m₂⟩
end SG.Adm
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS bcEx_holds bcHom_holds spm)
theorem admissible_locus_clopen : AdmClopen := admissible_clopen_of_marking₂ Adm.markingWellDefined_holds₃ Adm.markingSpecializationInvariant_holds₃
end SG

end
end
end MiddleDegreeVanishing
