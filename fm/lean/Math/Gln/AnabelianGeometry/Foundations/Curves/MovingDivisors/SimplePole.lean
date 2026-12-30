import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisors.SimplePoleStatement
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisors.SimplePoleInChart
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisors.IntegralChart
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
theorem existsSimplePoleOverGoodPlace_holds (hM1 : M1) (hM2 : M2) (hM3 : M3) (hM6 : M6) (hCn : ModelConstantsStatement) : ExistsSimplePoleOverGoodPlace := by
  intro l _ Ω κ F _ _ _ _ b M T hT _ Q w hw hQ
  obtain ⟨c, hc⟩ := exists_const_inv_sub_integral_at_bad_places hM3 M (T ∪ {w}) (hT.union (Set.finite_singleton w))
  let m : Polynomial b.O := Polynomial.X - Polynomial.C c
  have hm : m.Monic := Polynomial.monic_X_sub_C c
  have hmd : 0 < m.natDegree := by rw [Polynomial.natDegree_X_sub_C]; norm_num
  obtain ⟨hff, hOG⟩ := hM6 l Ω κ F b M m hm hmd
  have hev : m.eval₂ (ArtinSchreierPicard.up b.O) M.t = M.t - algebraMap Ω F c := by
    simp [m, ArtinSchreierPicard.up]
  let M' : GaussModel b F := {M with t := (m.eval₂ (ArtinSchreierPicard.up b.O) M.t)⁻¹, ff := hff}
  have ht' : M'.t = (M.t - algebraMap Ω F c)⁻¹ := by show (m.eval₂ (ArtinSchreierPicard.up b.O) M.t)⁻¹ = _; rw [hev]
  have hin : ∀ v : M.SpecialFibrePlace, v ∈ (T ∪ {w}) ∪ {v | ¬ M.Gd v} → M'.red v.1 M'.t ∈ v.2.1 := fun v hv => by
    rw [ht']; exact hc v hv
  have hG' : ∀ v : M'.SpecialFibrePlace, M'.red v.1 M'.t ∉ v.2.1 → M'.Gd v := by
    intro v hv
    rw [(hOG v).2]
    by_contra hb
    exact hv (hin v (Or.inr hb))
  have hwa : M'.red w.1 M'.t ∈ w.2.1 := hin w (Or.inl (Or.inr rfl))
  have hfin : {W' : HPlace κ (M.Fb w.1) | (⟨w.1, W'⟩ : M.SpecialFibrePlace) ∈ T ∧ W' ≠ w.2}.Finite :=
    (Set.Finite.preimage (f := fun W' => (⟨w.1, W'⟩ : M.SpecialFibrePlace)) (fun _ _ _ _ h => eq_of_heq (Sigma.mk.inj h).2) hT).subset
      fun W' h => h.1
  let T0 := hfin.toFinset
  have hT0 : ∀ W' ∈ T0, M'.red w.1 M'.t ∈ W'.1 := fun W' h =>
    hin ⟨w.1, W'⟩ (Or.inl (Or.inl (hfin.mem_toFinset.1 h).1))
  have hWT : w.2 ∉ T0 := fun h => (hfin.mem_toFinset.1 h).2 rfl
  obtain ⟨ph, E, e, hD, hDe, hV, hEQ, polarization_condition, heW, hr0, hTv⟩ :=
    exists_function_simple_pole_in_chart hM1 hM2 hM3 hCn M' hG' w.1 w.2 Q ((hOG w).2.2 hw) hwa (((hOG w).1 Q).2 hQ) T0 hT0 hWT
  refine ⟨ph, E, e, hD, hDe, hV, hEQ, ?_, heW, hr0, ?_⟩
  · intro R hRQ hneg v hRv hvT
    obtain ⟨w', hRw', hw'⟩ := polarization_condition R hRQ hneg
    have hg' : M.Gd w' := (hOG w').2.1 (hG' w' hw')
    have hvw : v = w' := eq_of_Ov_of_Gd hM2 M hg' (((hOG w').1 R).1 hRw') hRv
    subst hvw
    exact hw' (hin v (Or.inl (Or.inl hvT)))
  · intro v hvT hvw hv1
    obtain ⟨i, W'⟩ := v
    simp only at hv1
    subst hv1
    exact hTv W' (hfin.mem_toFinset.2 ⟨hvT, fun h => hvw (by rw [h])⟩)
end PadicSections.G.LocalCurveModels
