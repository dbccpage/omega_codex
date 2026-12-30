import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.EffectiveDivisors.PencilDimension
import Gln.AnabelianGeometry.Foundations.Curves.CartierRankReduction.NoSections
import Gln.AnabelianGeometry.Foundations.Curves.RegularDifferentials.CanonicalDimension
import Gln.AnabelianGeometry.Foundations.Curves.ThetaQuasiPeriodicity.PrincipalDegree
import Gln.AnabelianGeometry.Foundations.Curves.ConverseTheorem.ZerosAndPoles
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.LaurentExpansion
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem EffectiveRepresentative₂.deg_pos {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) {Bd : C.Dv} (h0 : 0 ≤ Bd) (hne : Bd ≠ 0) :
    0 < B.HDiv.deg Bd := by
  have : IsAlgClosed Ω := hU.2.2.1
  have hdeg1 : ∀ V : C.CurvePlace₂, V.deg = 1 := (PadicSections.V.CBaseT_base Ω C.F hC.1).2.2.2.2.2.1
  unfold B.HDiv.deg Finsupp.sum
  apply Finset.sum_pos
  · intro V hV
    show 0 < Bd V * ((V.deg : ℕ) : ℤ)
    rw [hdeg1]
    have h1 := Finsupp.mem_support_iff.1 hV
    have h2 := Finsupp.le_def.1 h0 V
    simp only [Finsupp.coe_zero, Pi.zero_apply] at h2
    push_cast
    omega
  · exact Finsupp.support_nonempty_iff.2 hne

theorem EffectiveRepresentative₂.deg_eq_zero_of_principal₂ {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) {Y : C.Dv} (hY : Y ∈ B.Prin Ω C.F) : B.HDiv.deg Y = 0 := by
  obtain ⟨f, hf, hD⟩ := hY
  exact LeadingCoefficientPrincipal.deg_eq_zero_of_isDivOf₇ hU.2.2.1 hC hf hD

theorem EffectiveRepresentative₂.deg_nsmul_divisor₃ (n : ℕ) {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}
    (D : C.Dv) : B.HDiv.deg (n • D) = n * B.HDiv.deg D := by
  show B.degHom Ω C.F (n • D) = n * B.degHom Ω C.F D
  rw [map_nsmul, nsmul_eq_mul]

theorem EffectiveRepresentative₂.eff {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) {D : C.Dv} (h1 : 1 ≤ C.ℓ D) :
    ∃ E : C.Dv, 0 ≤ E ∧ E - D ∈ B.Prin Ω C.F := by
  have hfd := (hC.2.1.1 D).1
  have hpos : 0 < Module.finrank Ω (B.LSp D) := by unfold Cv.ℓ at h1; omega
  obtain ⟨⟨f, hfL⟩, hf0⟩ := Module.finrank_pos_iff_exists_ne_zero.1 hpos
  have hf0' : f ≠ 0 := fun h => hf0 (Subtype.ext h)
  obtain ⟨Df, hDf⟩ := CapCntZ.div_exists hC.1 hf0'
  refine ⟨Df + D, ?_, ⟨f, hf0', by simpa using hDf⟩⟩
  have hin := mem_riemannRochSpace_iff_inL₃.1 hfL
  rw [Finsupp.le_def]
  intro V
  obtain ⟨u, -, -, hu⟩ := (gn_holds₃ p K k Ω hp hU C hC).1 V
  have h3 := hin V _ hu
  rw [hDf V _ hu] at h3
  have hpos' : 0 < V.1.valuation (u - algebraMap Ω C.F (C.vl V u)) :=
    zero_lt_iff.2 (B.Voc_unif_ne_zero V hu)
  have h4 := (zpow_right_strictAnti₀ hpos' hu.1).le_iff_ge.1 h3
  simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply]
  omega

end PadicSections.G.Mv
