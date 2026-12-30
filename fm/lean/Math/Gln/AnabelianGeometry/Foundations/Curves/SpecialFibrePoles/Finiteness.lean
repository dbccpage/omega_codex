import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibrePoles.Statement
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierGenus.Main
import Gln.AnabelianGeometry.Foundations.FunctionFields.Genus.DivisorExistence
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.FunctionFields.UniformizerExistence
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
namespace SpecialFibrePolesFinite
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
theorem red_ne (M : GaussModel b F) (i : Fin M.n) (c : κ) : M.red i M.t ≠ algebraMap κ (M.Fb i) c := by
  intro h
  obtain ⟨c', hc'⟩ := b.ok.2.1 c
  have hG : LiesOverGaussPoint₂ b M.t (M.V i) := (M.ff.2.2.2 (M.V i)).2 ⟨i, rfl⟩
  have h1 : (M.V i).valuation (M.t - algebraMap Ω F c') = 1 := hG.2 c' c'.2
  have hc_mem : algebraMap Ω F c' ∈ M.V i := (hG.1 c').2 c'.2
  have hd_mem : M.t - algebraMap Ω F c' ∈ M.V i := (ValuationSubring.valuation_le_one_iff _ _).1 h1.le
  have ht_mem : M.t ∈ M.V i := by simpa using (M.V i).add_mem _ _ hd_mem hc_mem
  have hu : IsUnit (⟨_, hd_mem⟩ : M.V i) := (ValuationSubring.valuation_eq_one_iff (M.V i) ⟨_, hd_mem⟩).2 h1
  have hR := (M.rd i).2.1
  have hRu : IsUnit (M.R i ⟨_, hd_mem⟩) := hu.map _
  apply hRu.ne_zero
  have hs : (⟨_, hd_mem⟩ : M.V i) = ⟨M.t, ht_mem⟩ - ⟨_, hc_mem⟩ := rfl
  have e0 : M.red i M.t = M.R i ⟨M.t, ht_mem⟩ := dif_pos ht_mem
  have e2 : M.R i ⟨_, hc_mem⟩ = algebraMap κ _ (b.r c') := (M.rd i).2.2.2 c' hc_mem
  rw [hs, map_sub, ← e0, h, e2, hc', sub_self]
end SpecialFibrePolesFinite
theorem specialFibrePolesFinite_holds (h0 : M0) : SpecialFibrePolesFinite := by
  intro l _ Ω κ F _ _ _ _ b M
  have hfun : ∀ i, IsFunField κ (M.Fb i) := fun i => (M.rd i).1
  have hfin : ∀ i, {W : HPlace κ (M.Fb i) | M.red i M.t ∉ W.1}.Finite := fun i => by
    obtain ⟨D, hD⟩ := PadicSections.H.exists_divisor_of_ne_zero κ (M.Fb i) (hfun i) (M.red i M.t) (by simpa using SpecialFibrePolesFinite.red_ne M i 0)
    refine D.support.finite_toSet.subset (fun W hW => ?_)
    obtain ⟨s, hs⟩ := PadicSections.V.Sec4RUnifB_unif.{0} κ (M.Fb i) (hfun i) W
    rw [Finset.mem_coe, Finsupp.mem_support_iff]
    intro hz
    have h1 := hD W s hs
    rw [hz, zpow_zero] at h1
    exact hW ((ValuationSubring.valuation_le_one_iff _ _).1 h1.le)
  refine ⟨(Set.finite_iUnion (fun i => (hfin i).image (Sigma.mk i))).subset (fun w hw => Set.mem_iUnion.2 ⟨w.1, w.2, hw, rfl⟩), ?_⟩
  obtain ⟨M', hM't, hn⟩ := ((h0 l Ω F).2 κ b).2.2 M.t M.ff.1 M.ff.2.1
  have hG' : LiesOverGaussPoint₂ b M.t (M'.V ⟨0, hn⟩) := hM't ▸ (M'.ff.2.2.2 (M'.V ⟨0, hn⟩)).2 ⟨⟨0, hn⟩, rfl⟩
  obtain ⟨i, -⟩ := (M.ff.2.2.2 _).1 hG'
  by_contra hno
  simp only [not_exists, not_not] at hno
  obtain ⟨c, hc⟩ := PadicSections.G.RegularFunctionConstant.const_of_reg (PadicSections.G.PrincipalDivisorDegreeZero₃.finrank_riemannRochSpace_zero₃ (hfun i)) (M.red i M.t) (fun W => hno ⟨i, W⟩)
  exact SpecialFibrePolesFinite.red_ne M i c hc.symm
end PadicSections.G.LocalCurveModels
