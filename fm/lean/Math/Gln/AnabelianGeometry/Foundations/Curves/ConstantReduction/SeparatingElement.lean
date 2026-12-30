import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.NormMatrices
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Specialization.FunctionFieldFinite
import Gln.AnabelianGeometry.Foundations.FieldTheory.SeparatingUniformizer.Main
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.MovingLemma
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.ResidueMap02
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscCount.Part02
noncomputable section
open Polynomial IntermediateField
namespace PadicSections.G.LocalCurveModels
namespace SeparableBaseChange
variable {k K F' L : Type} [Field k] [Field K] [Field F'] [Field L] [Algebra k K] [Algebra k F'] [Algebra K L] [Algebra F' L]
  (hc : ∀ c, algebraMap F' L (algebraMap k F' c) = algebraMap K L (algebraMap k K c)) (hE : PadicSections.V.IsConstantFieldExtension k F' K L)
  (t : F') (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ F']
include hc hE ht
theorem fd_up : FiniteDimensional K⟮algebraMap F' L t⟯ L :=
  Module.Finite.of_basis (BasisBaseChange.bup hc hE t ht (Module.finBasis k⟮t⟯ F'))
theorem adj_top : IntermediateField.adjoin K⟮algebraMap F' L t⟯ (Set.range (algebraMap F' L)) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ Submodule.span K⟮algebraMap F' L t⟯ (Set.range (BasisBaseChange.bup hc hE t ht (Module.finBasis k⟮t⟯ F'))) := by
    rw [(BasisBaseChange.bup hc hE t ht (Module.finBasis k⟮t⟯ F')).span_eq]; trivial
  refine Submodule.span_induction (fun y hy => ?_) (zero_mem _) (fun _ _ _ _ ha hb => add_mem ha hb)
    (fun c _ _ ha => ?_) hx
  · obtain ⟨i, rfl⟩ := hy
    rw [BasisBaseChange.basisBaseChange_apply]; exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
  · rw [Algebra.smul_def]; exact mul_mem (IntermediateField.algebraMap_mem _ c) ha
theorem sep_up [Algebra.IsSeparable k⟮t⟯ F'] : Algebra.IsSeparable K⟮algebraMap F' L t⟯ L := by
  have hs : ∀ x ∈ Set.range (algebraMap F' L), IsSeparable K⟮algebraMap F' L t⟯ x := by
    rintro _ ⟨z, rfl⟩
    have hz : IsSeparable k⟮t⟯ z := Algebra.IsSeparable.isSeparable _ z
    have hi : IsIntegral k⟮t⟯ z := hz.isIntegral
    have hdvd : minpoly K⟮algebraMap F' L t⟯ (algebraMap F' L z) ∣ (minpoly k⟮t⟯ z).map (BasisBaseChange.iota hc t) := by
      apply minpoly.dvd
      rw [BasisBaseChange.aeval_iota, minpoly.aeval, map_zero]
    have hz' : (minpoly k⟮t⟯ z).Separable := hz
    exact Polynomial.Separable.of_dvd (Polynomial.Separable.map hz') hdvd
  have := (IntermediateField.isSeparable_adjoin_iff_isSeparable (F := K⟮algebraMap F' L t⟯) (S := Set.range (algebraMap F' L))).2 hs
  rw [adj_top hc hE t ht] at this
  exact Algebra.IsSeparable.of_algHom _ _ (IntermediateField.topEquiv (F := K⟮algebraMap F' L t⟯) (E := L)).symm.toAlgHom
end SeparableBaseChange

namespace SeparableBaseChange
open PadicSections.B
open ArtinSchreierPicard (Val)
theorem choose_t {k F' : Type} [Field k] [IsAlgClosed k] [Field F'] [Algebra k F'] (hF : IsFunField k F') (P : HPlace k F')
    (T : Finset (HPlace k F')) : ∃ t : F', Val P t 0 ∧ (∀ V ∈ T, V ≠ P → ¬ Val V t 0) ∧ Transcendental k t ∧
      FiniteDimensional k⟮t⟯ F' ∧ Algebra.IsSeparable k⟮t⟯ F' := by
  classical
  obtain ⟨h, E, hh, hE, hS⟩ := PadicSections.K.moving_lemma_curve k F' hF (-Finsupp.single P 1) (insert P T)
  obtain ⟨π, hπ⟩ := (PadicSections.V.CBaseT_base k F' hF).2.1 P
  have hP1 : E P = 1 := by
    have := hS P (Finset.mem_insert_self _ _); simp at this; omega
  have hvP : P.1.valuation h = P.1.valuation π := by rw [hE P π hπ, hP1, zpow_one]
  have hVal : Val P h 0 := by
    show P.1.valuation (h - algebraMap k F' 0) < 1
    rw [map_zero, sub_zero, hvP]; exact hπ.1
  have hU : IsUnif P h := ⟨by rw [hvP]; exact hπ.1, fun a ha => by rw [hvP]; exact hπ.2 a ha⟩
  have htr : Transcendental k h := by
    intro halg
    obtain ⟨c, rfl⟩ := hF.2.2 h halg
    have hc0 : c ≠ 0 := by rintro rfl; exact hh (map_zero _)
    have := CompositePlace.cunit P.1 P.2.1 hc0
    have h2 := hU.1; rw [this] at h2; exact lt_irrefl _ h2
  obtain ⟨-, hfd⟩ := PadicSections.G.HR.of_transc hF htr
  refine ⟨h, hVal, fun V hV hVP => ?_, htr, hfd, ?_⟩
  · obtain ⟨πV, hπV⟩ := (PadicSections.V.CBaseT_base k F' hF).2.1 V
    have h0 : E V = 0 := by
      have := hS V (Finset.mem_insert_of_mem hV)
      simp [Finsupp.single_apply, Ne.symm hVP] at this; omega
    intro hv
    have : V.1.valuation h = 1 := by rw [hE V πV hπV, h0, zpow_zero]
    have hv' : V.1.valuation (h - algebraMap k F' 0) < 1 := hv
    rw [map_zero, sub_zero, this] at hv'; exact lt_irrefl _ hv'
  · obtain ⟨p, hp⟩ := CharP.exists k
    rcases CharP.char_is_prime_or_zero k p with hpr | rfl
    · exact PadicSections.G.uniformiserSeparating_holds p k F' hpr hp ‹IsAlgClosed k› hF P h hU
    · have := CharP.charP_to_charZero k
      have : CharZero k⟮h⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮h⟯).injective
      have : Algebra.IsIntegral k⟮h⟯ F' := Algebra.IsIntegral.of_finite _ _
      exact Algebra.IsSeparable.of_integral _ _
end SeparableBaseChange
end PadicSections.G.LocalCurveModels
