import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.DivisorClassGroup
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.Repartitions
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.AdelicIndex
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.IsCurveOver
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RiemannRoch.IndexOfSpecialtyFormula
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.Repartitions.AdeleSpaceEqRepartitions
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.TwoChartCech
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.CechSectionsOfDivisor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.Repartitions.RiemannStrongApproximation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RiemannRochSpace.FiniteDimensional
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.Repartitions.IndexOfSpecialtyCohomology
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RiemannRoch.RiemannGenusStable
section
namespace FermatProofs.S_AlgebraicCurve_mem_repartitionsOf_iff_coe_mem_adeleBdd

set_option autoImplicit false

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place Divisor repartitions repartitionsOf adeleBdd"
p2m_open "AlgebraicCurve"

open WithZero

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

end AlgebraicCurve

open _root_.AlgebraicCurve _root_.FermatProofs.S_AlgebraicCurve_mem_repartitionsOf_iff_coe_mem_adeleBdd.AlgebraicCurve WithZero in
theorem solution {K F : Type*} [Field K] [Field F] [Algebra K F] {D : Divisor K F} {α : ↥(repartitions K F)} :
    α ∈ repartitionsOf D ↔ (α : Place K F → F) ∈ adeleBdd D := Iff.rfl
end S_AlgebraicCurve_mem_repartitionsOf_iff_coe_mem_adeleBdd
end FermatProofs
end
section

namespace AlgebraicCurve
theorem mem_repartitionsOf_iff_coe_mem_adeleBdd {K F : Type*} [Field K] [Field F] [Algebra K F] {D : Divisor K F} {α : ↥(repartitions K F)} :
    α ∈ repartitionsOf D ↔ (α : Place K F → F) ∈ adeleBdd D := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicCurve_mem_repartitionsOf_iff_coe_mem_adeleBdd.solution
end AlgebraicCurve
end
section
namespace FermatProofs.S_AlgebraicCurve_finite_H1_of_genusReached

set_option autoImplicit false

open AlgebraicCurve in
theorem solution {K F : Type*} [Field K] [Field F] [Algebra K F] [IsCurveOver K F]
    [Nonempty (Place K F)] [FiniteDimensional K ↥(LSpace (0 : Divisor K F))]
    {γ : ℤ} {D₀ : Divisor K F} (h : RiemannGenusReachedAt γ D₀) (D : Divisor K F) :
    Module.Finite K (H1 D) := by
  obtain ⟨hfin, -⟩ := indexOfSpecialty_eq_of_genusReached h D
  let e : ↥(adeleSpace K F) →ₗ[K] ↥(repartitions K F) :=
    { toFun := fun a => ⟨(a : Place K F → F), mem_adeleSpace_iff_mem_repartitions.mp a.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let φ : ↥(adeleSpace K F) →ₗ[K] H1 D := (repartitionsOf D ⊔ principalRepartitions K F).mkQ ∘ₗ e
  have hφ : Function.Surjective φ := by
    intro q
    obtain ⟨β, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    refine ⟨⟨(β : Place K F → F), mem_adeleSpace_iff_mem_repartitions.mpr β.2⟩, ?_⟩
    rfl
  have hker : adeleBddPrincipal K F D ≤ LinearMap.ker φ := by
    refine sup_le ?_ ?_
    · intro a ha
      rw [LinearMap.mem_ker]
      show Submodule.Quotient.mk (e a) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact Submodule.mem_sup_left (mem_repartitionsOf_iff_coe_mem_adeleBdd.mpr ha)
    · intro a ha
      rw [LinearMap.mem_ker]
      show Submodule.Quotient.mk (e a) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      obtain ⟨f, hf⟩ := LinearMap.mem_range.mp ha
      refine Submodule.mem_sup_right (mem_principalRepartitions_iff.mpr ⟨f, ?_⟩)
      funext v
      have hv := congrFun hf v
      rw [diagonalHom_apply] at hv
      exact hv.symm
  have hψ : Function.Surjective ((adeleBddPrincipal K F D).liftQ φ hker) := by
    intro q
    obtain ⟨a, rfl⟩ := hφ q
    exact ⟨Submodule.Quotient.mk a, rfl⟩
  exact Module.Finite.of_surjective _ hψ
end S_AlgebraicCurve_finite_H1_of_genusReached
end FermatProofs
end
section

namespace AlgebraicCurve
theorem finite_H1_of_genusReached {K F : Type*} [Field K] [Field F] [Algebra K F] [IsCurveOver K F]
    [Nonempty (Place K F)] [FiniteDimensional K ↥(LSpace (0 : Divisor K F))]
    {γ : ℤ} {D₀ : Divisor K F} (h : RiemannGenusReachedAt γ D₀) (D : Divisor K F) :
    Module.Finite K (H1 D) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicCurve_finite_H1_of_genusReached.solution
end AlgebraicCurve
end
section
namespace FermatProofs.CechAdelicCohomologyComparison

set_option autoImplicit false

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place Divisor repartitions repartitionsOf principalRepartitions mem_principalRepartitions_iff IsCurveOver LSpace adeleBdd mem_adeleBdd adeleSpace diagonal_mem_adeleSpace mem_adeleSpace_iff RiemannGenusReachedAt lSpaceOn mem_range_cechDiff_iff extendOffChart coe_extendOffChart_apply_of_mem coe_extendOffChart_apply_of_not_mem algebraMap_mem_principalRepartitions cechH1ToH1 cechH1ToH1_mk mem_adeleSpace_iff_mem_repartitions exists_forall_adicValuation_sub_le_of_riemannGenusReachedAt"
p2m_open "AlgebraicCurve"

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem finite_setOf_not_adicValuation_le_of_mem_adeleBdd {E : Divisor K F} {β : Place K F → F}
    (hβ : β ∈ adeleBdd E) (D : Divisor K F) :
    {v : Place K F | ¬ v.adicValuation (β v) ≤ WithZero.exp (D v)}.Finite := by
  refine ((E - D).support.finite_toSet).subset ?_
  intro v hv
  simp only [Set.mem_setOf_eq, not_le] at hv
  have hE := (mem_adeleBdd.mp hβ) v
  have hlt : WithZero.exp (D v) < WithZero.exp (E v) := lt_of_lt_of_le hv hE
  rw [WithZero.exp_lt_exp] at hlt
  simp only [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.sub_apply]
  omega

theorem finite_setOf_not_adicValuation_le_of_mem_adeleSpace {β : Place K F → F}
    (hβ : β ∈ adeleSpace K F) (D : Divisor K F) :
    {v : Place K F | ¬ v.adicValuation (β v) ≤ WithZero.exp (D v)}.Finite := by
  obtain ⟨E, hE⟩ := mem_adeleSpace_iff.mp hβ
  exact finite_setOf_not_adicValuation_le_of_mem_adeleBdd hE D

end AlgebraicCurve

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place Divisor repartitions repartitionsOf principalRepartitions mem_principalRepartitions_iff IsCurveOver LSpace adeleBdd mem_adeleBdd adeleSpace diagonal_mem_adeleSpace mem_adeleSpace_iff RiemannGenusReachedAt lSpaceOn mem_range_cechDiff_iff extendOffChart coe_extendOffChart_apply_of_mem coe_extendOffChart_apply_of_not_mem algebraMap_mem_principalRepartitions cechH1ToH1 cechH1ToH1_mk mem_adeleSpace_iff_mem_repartitions exists_forall_adicValuation_sub_le_of_riemannGenusReachedAt"
p2m_open "AlgebraicCurve"

theorem cechH1ToH1_injective {K F : Type*} [Field K] [Field F] [Algebra K F]
    {S₀ S₁ : Set (Place K F)} (hcover : S₀ ∪ S₁ = Set.univ) (D : Divisor K F) :
    Function.Injective (cechH1ToH1 hcover D) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [LinearMap.mem_ker, cechH1ToH1_mk, Submodule.Quotient.mk_eq_zero, Submodule.mem_sup] at hx
  obtain ⟨a, ha, p, hp, hap⟩ := hx
  obtain ⟨h, hh⟩ := mem_principalRepartitions_iff.mp hp
  have ha' : ∀ v : Place K F, v.adicValuation ((a : Place K F → F) v) ≤ WithZero.exp (D v) := ha
  rw [Submodule.Quotient.mk_eq_zero, mem_range_cechDiff_iff]

  have key : ∀ v : Place K F,
      (a : Place K F → F) v + h = (extendOffChart K S₀ (f : F) : Place K F → F) v := by
    intro v
    have := congrArg (fun α : ↥(repartitions K F) => (α : Place K F → F) v) hap
    simpa only [AddMemClass.coe_add, Pi.add_apply, hh] using this

  have hhS₀ : h ∈ lSpaceOn S₀ D := by
    intro v hv
    have hv' := key v
    rw [coe_extendOffChart_apply_of_mem _ hv] at hv'
    rw [eq_neg_of_add_eq_zero_right hv', Valuation.map_neg]
    exact ha' v

  have hfh : (f : F) - h ∈ lSpaceOn S₁ D := by
    intro v hv
    by_cases hv₀ : v ∈ S₀
    · exact (Valuation.map_sub _ _ _).trans (max_le (f.2 v ⟨hv₀, hv⟩) (hhS₀ v hv₀))
    · have hv' := key v
      rw [coe_extendOffChart_apply_of_not_mem _ hv₀] at hv'
      rw [show (f : F) - h = (a : Place K F → F) v by rw [← hv']; ring]
      exact ha' v
  rw [show (f : F) = h + ((f : F) - h) by ring]
  exact Submodule.add_mem_sup hhS₀ hfh

end AlgebraicCurve

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place Divisor repartitions repartitionsOf principalRepartitions mem_principalRepartitions_iff IsCurveOver LSpace adeleBdd mem_adeleBdd adeleSpace diagonal_mem_adeleSpace mem_adeleSpace_iff RiemannGenusReachedAt lSpaceOn mem_range_cechDiff_iff extendOffChart coe_extendOffChart_apply_of_mem coe_extendOffChart_apply_of_not_mem algebraMap_mem_principalRepartitions cechH1ToH1 cechH1ToH1_mk mem_adeleSpace_iff_mem_repartitions exists_forall_adicValuation_sub_le_of_riemannGenusReachedAt"
p2m_open "AlgebraicCurve"

theorem cechH1ToH1_surjective {K F : Type*} [Field K] [Field F] [Algebra K F] [IsCurveOver K F]
    [FiniteDimensional K ↥(LSpace (0 : Divisor K F))]
    {γ : ℤ} {D₀ : Divisor K F} (h : RiemannGenusReachedAt γ D₀)
    {S₀ S₁ : Set (Place K F)} (hcover : S₀ ∪ S₁ = Set.univ) (h₀ : ∃ v, v ∉ S₀) (h₁ : ∃ v, v ∉ S₁)
    (D : Divisor K F) :
    Function.Surjective (cechH1ToH1 hcover D) := by
  classical
  obtain ⟨v₀, hv₀⟩ := h₀
  obtain ⟨v₁, hv₁⟩ := h₁
  intro x
  obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have hαA : (α : Place K F → F) ∈ adeleSpace K F := mem_adeleSpace_iff_mem_repartitions.mpr α.2

  obtain ⟨hf, hhf⟩ := exists_forall_adicValuation_sub_le_of_riemannGenusReachedAt h S₀ hv₀ D (α : Place K F → F)
    ((finite_setOf_not_adicValuation_le_of_mem_adeleSpace hαA D).subset fun v hv => hv.2)

  set α'' : Place K F → F := fun v => if v ∈ S₀ then 0 else (α : Place K F → F) v - hf with hα''
  have hα''fin : {v : Place K F | ¬ v.adicValuation (α'' v) ≤ WithZero.exp (D v)}.Finite := by
    have hA' : (fun v => (α : Place K F → F) v - hf) ∈ adeleSpace K F := by
      have := Submodule.sub_mem _ hαA (diagonal_mem_adeleSpace (K := K) hf)
      convert this using 1
      rfl
    refine (finite_setOf_not_adicValuation_le_of_mem_adeleSpace hA' D).subset ?_
    intro v hv
    simp only [Set.mem_setOf_eq] at hv ⊢
    by_cases hvS : v ∈ S₀
    · simp only [hα'', if_pos hvS] at hv; exact absurd (by simp) hv
    · simp only [hα'', if_neg hvS] at hv; exact hv
  obtain ⟨g, hg⟩ := exists_forall_adicValuation_sub_le_of_riemannGenusReachedAt h S₁ hv₁ D α'' (hα''fin.subset fun v hv => hv.2)

  have hgL : g ∈ lSpaceOn (S₀ ∩ S₁) D := by
    intro v hv
    have := hg v hv.2
    simp only [hα'', if_pos hv.1, zero_sub, Valuation.map_neg] at this
    exact this
  refine ⟨Submodule.Quotient.mk ⟨g, hgL⟩, ?_⟩
  rw [cechH1ToH1_mk, Submodule.Quotient.eq]

  have hbdd : α - algebraMap F (↥(repartitions K F)) hf - extendOffChart K S₀ g ∈ repartitionsOf D := by
    intro v
    rw [AddSubgroupClass.coe_sub, AddSubgroupClass.coe_sub, Pi.sub_apply, Pi.sub_apply,
      Subalgebra.coe_algebraMap, Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    by_cases hvS : v ∈ S₀
    · rw [coe_extendOffChart_apply_of_mem g hvS, sub_zero]
      exact hhf v hvS
    · have hv₁' : v ∈ S₁ := by
        have : v ∈ S₀ ∪ S₁ := hcover ▸ Set.mem_univ v
        exact this.resolve_left hvS
      rw [coe_extendOffChart_apply_of_not_mem g hvS]
      have := hg v hv₁'
      simp only [hα'', if_neg hvS] at this
      exact this
  have hprin := algebraMap_mem_principalRepartitions (K := K) (F := F) hf
  have hmem : α - extendOffChart K S₀ g ∈ repartitionsOf D ⊔ principalRepartitions K F := by
    have heq : α - extendOffChart K S₀ g
        = (α - algebraMap F (↥(repartitions K F)) hf - extendOffChart K S₀ g)
          + algebraMap F (↥(repartitions K F)) hf := by abel
    rw [heq]
    exact Submodule.add_mem_sup hbdd hprin
  have := Submodule.neg_mem _ hmem
  rwa [neg_sub] at this

end AlgebraicCurve

open _root_.AlgebraicCurve _root_.FermatProofs.CechAdelicCohomologyComparison.AlgebraicCurve in
theorem solution {K F : Type*} [Field K] [Field F] [Algebra K F] [IsCurveOver K F]
    [FiniteDimensional K ↥(LSpace (0 : Divisor K F))]
    {γ : ℤ} {D₀ : Divisor K F} (h : RiemannGenusReachedAt γ D₀)
    {S₀ S₁ : Set (Place K F)} (hcover : S₀ ∪ S₁ = Set.univ) (h₀ : ∃ v, v ∉ S₀) (h₁ : ∃ v, v ∉ S₁)
    (D : Divisor K F) :
    Function.Bijective (cechH1ToH1 hcover D) :=
  ⟨cechH1ToH1_injective hcover D, cechH1ToH1_surjective h hcover h₀ h₁ D⟩
end CechAdelicCohomologyComparison
end FermatProofs
end
section

namespace AlgebraicCurve
theorem cechH1ToH1_bijective {K F : Type*} [Field K] [Field F] [Algebra K F] [IsCurveOver K F]
    [FiniteDimensional K ↥(LSpace (0 : Divisor K F))]
    {γ : ℤ} {D₀ : Divisor K F} (h : RiemannGenusReachedAt γ D₀)
    {S₀ S₁ : Set (Place K F)} (hcover : S₀ ∪ S₁ = Set.univ) (h₀ : ∃ v, v ∉ S₀) (h₁ : ∃ v, v ∉ S₁)
    (D : Divisor K F) :
    Function.Bijective (cechH1ToH1 hcover D) := by p2m_exact_reverting @_root_.FermatProofs.CechAdelicCohomologyComparison.solution
end AlgebraicCurve
end
section
namespace FermatProofs.S_AlgebraicCurve_cechRiemannRoch_of_genusReached

set_option autoImplicit false

open AlgebraicCurve in
theorem solution {K F : Type*} [Field K] [Field F] [Algebra K F] [IsCurveOver K F]
    [FiniteDimensional K ↥(LSpace (0 : Divisor K F))]
    {γ : ℤ} {D₀ : Divisor K F} (h : RiemannGenusReachedAt γ D₀)
    {S₀ S₁ : Set (Place K F)} (hcover : S₀ ∪ S₁ = Set.univ) (h₀ : ∃ v, v ∉ S₀) (h₁ : ∃ v, v ∉ S₁)
    (D : Divisor K F) :
    FiniteDimensional K ↥(cechH0 S₀ S₁ D) ∧ Module.Finite K (cechH1 S₀ S₁ D) ∧
      Module.finrank K ↥(cechH0 S₀ S₁ D) = ell D ∧
      Module.finrank K (cechH1 S₀ S₁ D) = indexOfSpecialty D ∧
      (Module.finrank K ↥(cechH0 S₀ S₁ D) : ℤ) - Module.finrank K (cechH1 S₀ S₁ D)
        = Divisor.degree D + 1 - γ ∧
      (D₀ ≤ D → Subsingleton (cechH1 S₀ S₁ D)) := by
  obtain ⟨v₀, hv₀⟩ := h₀
  haveI : Nonempty (Place K F) := ⟨v₀⟩
  haveI : FiniteDimensional K ↥(LSpace D) := finiteDimensional_lSpace (K := K) (F := F) D
  haveI : Module.Finite K (H1 D) := finite_H1_of_genusReached h D
  let e0 := cechH0Equiv hcover D
  let e1 : cechH1 S₀ S₁ D ≃ₗ[K] H1 D :=
    LinearEquiv.ofBijective (cechH1ToH1 hcover D) (cechH1ToH1_bijective h hcover ⟨v₀, hv₀⟩ h₁ D)
  haveI : Module.Finite K (cechH1 S₀ S₁ D) := Module.Finite.equiv e1.symm
  have h0 : Module.finrank K ↥(cechH0 S₀ S₁ D) = ell D := e0.finrank_eq
  have h1 : Module.finrank K (cechH1 S₀ S₁ D) = indexOfSpecialty D := by
    rw [e1.finrank_eq, indexOfSpecialty_eq_finrank_H1]
  obtain ⟨-, hidx⟩ := indexOfSpecialty_eq_of_genusReached h D
  refine ⟨LinearEquiv.finiteDimensional e0.symm, inferInstance, h0, h1, ?_, fun hD => ?_⟩
  · rw [h0, h1]; omega
  · have hreach := h.eq_of_ge hD
    have hi0 : Module.finrank K (cechH1 S₀ S₁ D) = 0 := by
      have : (indexOfSpecialty D : ℤ) = 0 := by rw [hidx]; omega
      rw [h1]; exact_mod_cast this
    exact Module.finrank_zero_iff.mp hi0
end S_AlgebraicCurve_cechRiemannRoch_of_genusReached
end FermatProofs
end
section

namespace AlgebraicCurve
theorem cechRiemannRoch_of_genusReached {K F : Type*} [Field K] [Field F] [Algebra K F] [IsCurveOver K F]
    [FiniteDimensional K ↥(LSpace (0 : Divisor K F))]
    {γ : ℤ} {D₀ : Divisor K F} (h : RiemannGenusReachedAt γ D₀)
    {S₀ S₁ : Set (Place K F)} (hcover : S₀ ∪ S₁ = Set.univ) (h₀ : ∃ v, v ∉ S₀) (h₁ : ∃ v, v ∉ S₁)
    (D : Divisor K F) :
    FiniteDimensional K ↥(cechH0 S₀ S₁ D) ∧ Module.Finite K (cechH1 S₀ S₁ D) ∧
      Module.finrank K ↥(cechH0 S₀ S₁ D) = ell D ∧
      Module.finrank K (cechH1 S₀ S₁ D) = indexOfSpecialty D ∧
      (Module.finrank K ↥(cechH0 S₀ S₁ D) : ℤ) - Module.finrank K (cechH1 S₀ S₁ D)
        = Divisor.degree D + 1 - γ ∧
      (D₀ ≤ D → Subsingleton (cechH1 S₀ S₁ D)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicCurve_cechRiemannRoch_of_genusReached.solution
end AlgebraicCurve
end
