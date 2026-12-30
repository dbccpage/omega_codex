import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.ChartStatement
import Gln.AnabelianGeometry.Foundations.Curves.ModelCharts.SpecialFibreReduction
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.RiemannRochSpaces
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
theorem badPlacesInMonicChart_of (hM2 : M2) : BadPlacesInMonicChart := by
  intro l _ Ω κ F _ _ _ _ b M hfin
  have : IsAlgClosed κ := b.ok.1.2.1
  have hE := specialFibreParamValues_holds hM2 l Ω κ F b M
  let v : M.SpecialFibrePlace → κ := fun w => if h : ∃ c, Val w.2 (M.red w.1 M.t) c then h.choose else 0
  have hv : ∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∈ w.2.1 → Val w.2 (M.red w.1 M.t) (v w) := by
    intro w hw
    have h1 : ∃ c, Val w.2 (M.red w.1 M.t) c := (hE Polynomial.X Polynomial.monic_X (by simp) w).1 hw
    have e : v w = h1.choose := dif_pos h1
    rw [e]; exact h1.choose_spec
  have hSf : (v '' {w | ¬ M.Gd w}).Finite := hfin.image v
  obtain ⟨ζ, hζ⟩ := Set.Finite.exists_notMem hSf
  obtain ⟨e, he⟩ := b.ok.2.1 ζ
  let m : Polynomial b.O := Polynomial.X - Polynomial.C e
  have hm : m.Monic := Polynomial.monic_X_sub_C e
  have hmd : 0 < m.natDegree := by rw [Polynomial.natDegree_X_sub_C]; exact one_pos
  have hev : ∀ c : κ, (m.map b.r).eval c = c - ζ := by intro c; simp [m, he]
  refine ⟨m, hm, hmd, ?_, ?_⟩
  · intro w hw
    by_cases ht : M.red w.1 M.t ∈ w.2.1
    · exact ((hE m hm hmd w).2.2 (v w) (hv w ht)).2 (by
        rw [hev]; exact sub_ne_zero.2 (fun e' => hζ ⟨w, hw, e'⟩))
    · exact (hE m hm hmd w).2.1 ht
  · intro i
    have hex : ∃ P : HPlace κ (M.Fb i), Val P (M.red i M.t) ζ := by
      by_contra hno
      push Not at hno
      have hx0 : M.red i M.t - algebraMap κ _ ζ ≠ 0 := by
        intro h0
        apply aeval_reduced_param_ne_zero M i (Polynomial.X - Polynomial.C ζ) (Polynomial.X_sub_C_ne_zero _)
        rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, ← red_eq_residue_of_mem₃ M i M.t (param_mem_partValuationRing M i)]
        exact h0
      have hinl : InL (0 : HDiv κ (M.Fb i)) (M.red i M.t - algebraMap κ _ ζ)⁻¹ := by
        intro V t ht
        rw [Finsupp.coe_zero, Pi.zero_apply, neg_zero, zpow_zero, map_inv₀]
        have h1 : ¬ V.1.valuation (M.red i M.t - algebraMap κ _ ζ) < 1 := hno V
        exact inv_le_one_of_one_le₀ (not_lt.1 h1)
      obtain ⟨c, hc⟩ := PadicSections.V.const_of_finrank le_rfl
        ((PadicSections.V.CBaseT_base κ (M.Fb i) (M.rd i).1).2.2.2.1) (Submodule.subset_span hinl)
      have hx : M.red i M.t - algebraMap κ _ ζ = algebraMap κ _ c⁻¹ := by
        rw [map_inv₀, ← hc, inv_inv]
      apply aeval_reduced_param_ne_zero M i (Polynomial.X - Polynomial.C (c⁻¹ + ζ)) (Polynomial.X_sub_C_ne_zero _)
      rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, ← red_eq_residue_of_mem₃ M i M.t (param_mem_partValuationRing M i), map_add]
      linear_combination hx
    obtain ⟨P, hP⟩ := hex
    refine ⟨P, fun hmem => ?_⟩
    have h2 := ((hE m hm hmd ⟨i, P⟩).2.2 ζ hP).1 hmem
    rw [hev, sub_self] at h2
    exact h2 rfl
end PadicSections.G.LocalCurveModels
