import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscDivisorClasses.PrescribedVanishing
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscDivisorClasses.ConstantReduction
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
namespace PoleOfReducedParameter
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F}
theorem valeq {K L : Type} [Field K] [Field L] [Algebra K L] (V : HPlace K L) (x : L) (c c' : K)
    (h1 : Val V x c) (h2 : Val V x c') : c = c' := by
  have : c' - c = 0 := by
    apply DiscParameterValuation.small V
    have e : algebraMap K L (c' - c) = (x - algebraMap K L c) - (x - algebraMap K L c') := by rw [map_sub]; ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 h2)
  exact (sub_eq_zero.1 this).symm
theorem mem_of_value {K L : Type} [Field K] [Field L] [Algebra K L] (V : HPlace K L) (x : L) (c : K) (h : Val V x c) :
    x ∈ V.1 := by
  have e : x = (x - algebraMap K L c) + algebraMap K L c := by ring
  rw [e]
  exact V.1.add_mem _ _ ((V.1.valuation_le_one_iff _).1 (le_of_lt h)) (V.2.1 c)
theorem value_eq_zero_of_valuation_lt_one {K L : Type} [Field K] [Field L] [Algebra K L] (V : HPlace K L) (x : L) (c : K) (h : Val V x c)
    (hx : V.1.valuation x < 1) : c = 0 := by
  apply DiscParameterValuation.small V
  have e : algebraMap K L c = x - (x - algebraMap K L c) := by ring
  rw [e]
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hx h)
theorem tin (w : M.SpecialFibrePlace) (ht : M.red w.1 M.t ∈ w.2.1) (P : HPlace Ω F) (hP : M.PlaceReducesTo₂ P w) : M.t ∈ P.1 := by
  have hch : M.ch w = M.t := by unfold GaussModel.ch; rw [if_pos ht]
  have hti : M.t ∈ IntegralOverChart b (M.ch w) := by
    rw [hch]
    exact isIntegral_algebraMap (x := (⟨M.t, Subring.subset_closure (Set.mem_insert _ _)⟩ :
      Subring.closure (insert M.t (algebraMap Ω F '' (b.O : Set Ω)))))
  obtain ⟨c, hc, -⟩ := hP M.t hti
  exact mem_of_value P _ _ hc
theorem pole_of_parameter (i : Fin M.n) : ∃ W : HPlace κ (M.Fb i), M.red i M.t ∉ W.1 := by
  have : IsAlgClosed κ := b.ok.1.2.1
  by_contra hno
  push Not at hno
  obtain ⟨c0, hc0⟩ := ConstantReductionOnComponent.exists_const_of_no_pole (M.rd i).1 _ hno
  obtain ⟨c, hc⟩ := b.ok.2.1 c0
  have hG := (M.ff.2.2.2 (M.V i)).2 ⟨i, rfl⟩
  have hv := hG.2 c c.2
  have htV : M.t - algebraMap Ω F c ∈ M.V i := ((M.V i).valuation_le_one_iff _).1 hv.le
  have hcV : algebraMap Ω F c ∈ M.V i := (hG.1 c).2 c.2
  have htV' : M.t ∈ M.V i := by
    have e : M.t = (M.t - algebraMap Ω F c) + algebraMap Ω F c := by ring
    rw [e]; exact (M.V i).add_mem _ _ htV hcV
  have hr : M.R i ⟨_, htV⟩ = 0 := by
    have e : (⟨_, htV⟩ : M.V i) = ⟨M.t, htV'⟩ - ⟨algebraMap Ω F c, hcV⟩ := rfl
    rw [e, map_sub, (M.rd i).2.2.2 c hcV]
    have : M.red i M.t = M.R i ⟨M.t, htV'⟩ := by unfold GaussModel.red; rw [dif_pos htV']
    rw [← this, hc0, hc, sub_self]
  have hu : IsUnit (⟨_, htV⟩ : M.V i) := ((M.V i).valuation_eq_one_iff _).2 hv
  have := hu.map (M.R i)
  rw [hr] at this
  exact not_isUnit_zero this
end PoleOfReducedParameter
end PadicSections.G.LocalCurveModels
