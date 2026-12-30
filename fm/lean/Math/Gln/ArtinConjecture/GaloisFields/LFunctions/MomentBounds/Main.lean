import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
import Gln.ArtinConjecture.GaloisFields.LFunctions.MomentBounds.LargeMember
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.CutoffMomentBound
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.HankelTransformContinuation

theorem main (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hP : ArtinGalois.MeanValueSeriesProperties.Poly) (h31 : ArtinGalois.LabelledConfigurationBounds.ExponentialFiniteSumIdentity) (hcut : ArtinGalois.LabelledConfigurationBounds.CutInt)
    (h61 : ArtinGalois.A6.TameDataBound) (h71 : ArtinGalois.LabelledConfigurationBounds.BiasLengthSymmetrySize₂) (h72 : ArtinGalois.LabelledConfigurationBounds.IntegratedMeanBound) : ArtinGalois.A9.CutoffMomentBound₂ := by
  intro B c Y p hA hY _
  obtain ⟨e₀, he₀⟩ := h72 c
  refine ⟨max e₀ 0, fun e₂ he₂ => ⟨0, fun e₃ _ => ⟨0, fun e₄ _ => ?_⟩⟩⟩
  obtain ⟨N₀, hN₀⟩ := he₀ e₂ ((le_max_left _ _).trans he₂)
  refine ⟨2, N₀, fun W hN hW => ?_⟩
  intro ε hε
  obtain ⟨C, hC⟩ := exists_twiceDiffBoundedCut_twoPointCutoff
  obtain ⟨Kk, hKk0, hKk⟩ := integral_norm_kk_line_le hcut
  obtain ⟨C', hC'⟩ := h71 c e₂ ((le_max_right _ _).trans he₂)
  obtain ⟨ha, hd0, -, hε0, -, -, -⟩ := consts B
  set n₀ := p.natDegree with hn₀
  obtain ⟨h, hh'⟩ : ∃ h, h = hh B n₀ := ⟨_, rfl⟩
  have hcast : (h : ℝ) = 40 * ((aa B : ℝ) + 1) * ((n₀ : ℝ) + 1) := by rw [hh']; unfold hh; push_cast; ring
  obtain ⟨M, hMdef⟩ : ∃ M, M = ⌊1 / ε₁ B⌋₊ := ⟨_, rfl⟩
  have hM1 : (M : ℝ) ≤ 1 / ε₁ B := hMdef ▸ Nat.floor_le (by positivity)
  obtain ⟨NB, hNB⟩ : ∃ NB, NB = (2 * M + 2) * (2 + h * 2) := ⟨_, rfl⟩
  have hNB1 : 2 + h * 2 ≤ NB := hNB ▸ Nat.le_mul_of_pos_left _ (by omega)
  have hNB2 : (2 + h * 2) * (2 * M) ≤ NB := by
    rw [hNB, mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨P, hPdef⟩ : ∃ P, P = 2 + 2 * M * (h + 3) := ⟨_, rfl⟩
  have hP0 : (0 : ℝ) < P := by rw [hPdef]; positivity
  obtain ⟨e, hedef⟩ : ∃ e, e = ε / P := ⟨_, rfl⟩
  have he : 0 < e := hedef ▸ div_pos hε hP0
  obtain ⟨⟨K₁, hK₁⟩, hnsq, hDls⟩ := h61 B c W hW NB
  obtain ⟨K₂, T₁, -, hT₁⟩ := hnsq 1 one_pos
  obtain ⟨K₃, T₂, hK₃0, hT₂⟩ := hDls e he
  obtain ⟨K₄, T₃, -, hT₃⟩ := hC' B W hW NB
  obtain ⟨K₅, T₄, hK₅0, hT₄⟩ := hN₀ B W hN hW NB e he
  set K₀ := max (max K₃ K₅) (max 1 (1 / e)) with hK₀
  set W₀ := max 1 (max (C * ((3 * aa B + 5) * W.N + 2) * (2 * Real.exp ((3 * aa B + 5) * W.N + 2)))
    (max (C * LargeMemberFactorialConstant W.N h) (C * ((2 * aa B + 4) * W.N + 2) * (2 * Real.exp (W.N + 1)) * LargeMemberFactorialConstant W.N h *
      (Real.exp e₄ * Kk)))) with hW₀
  have hW1 : 1 ≤ W₀ := le_max_left _ _
  have hK1 : 1 ≤ K₀ := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨2 * (2 * W₀) ^ (2 * M) * K₀ ^ P,
    max (max (max T₁ T₂) (max T₃ T₄)) (Real.exp (max (max 1 (2 + 4 * (h : ℝ) ^ 2)) (W.N / δ₁ B))),
    by positivity, fun i hTi => ?_⟩
  simp only [max_le_iff] at hTi
  obtain ⟨⟨⟨t1, t2⟩, t3, t4⟩, t5⟩ := hTi
  have hT : 0 < W.T i := by linarith [hW.T1 i]
  have hl := (Real.le_log_iff_exp_le hT).2 t5
  simp only [max_le_iff] at hl
  obtain ⟨⟨l1, l2⟩, l3⟩ := hl
  have hTe : 1 ≤ W.T i ^ e := Real.one_le_rpow (by linarith [hW.T1 i]) he.le
  obtain ⟨R, hR⟩ : ∃ R, R = K₀ * W.T i ^ e := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := hR ▸ one_le_mul_of_one_le_of_one_le hK1 hTe
  have b : Big W i R := by
    refine ⟨hW.T1 i, l1, ?_⟩
    refine (Real.log_le_rpow_div hT.le he).trans ?_
    rw [hR, div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)
  have E : Env W c i e₂ NB R := {
    hM := hM
    h31 := h31
    hW := hW
    hι := b.facts.2.2.1.le
    one_le := hR1
    bd := ⟨fun q => K₁ * (nm q : ℝ) ^ (-c.ϑ), hK₁ i⟩
    hD := fun a a' h1 h2 z hz => (hT₂ i t2 a a' h1 h2 z hz).trans (hR ▸ mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_left _ _)) (by positivity))
    sym := fun z q => by
      have h1 := ((hP B c W hW.pl hW.a3).2 i).2.2.1 q z.2
      have h2 := ((hT₃ i t3).1 q).2
      simp only [lz, map_sub]
      rw [h1.1, h2]
      rfl }
  have h72' : IntegratedMeanBoundAt W c i e₂ NB R := fun U _ μ G a h1 h2 h3 h4 =>
    (hT₄ i t4 U μ G a h1 h2 h3 h4).trans (mul_le_mul_of_nonneg_right (hR ▸ mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_left _ _)) (by positivity)) (integral_nonneg fun _ => norm_nonneg _))
  have hKT : 2 * (2 * W₀) ^ (2 * M) * R ^ P = 2 * (2 * W₀) ^ (2 * M) * K₀ ^ P * W.T i ^ ε := by
    rw [hR, mul_pow K₀, ← Real.rpow_natCast (W.T i ^ e), ← Real.rpow_mul hT.le, hedef, div_mul_cancel₀ _ hP0.ne']
    ring
  intro m hm u hu
  have hmM : m ≤ M := hMdef ▸ Nat.le_floor hm
  obtain ⟨r1, r2⟩ := member E h72' (fun a ha => ((hT₁ i t1) a ha).1) hC hKk hKk0 hY n₀ hcast e₄ hW1
    ((le_max_left _ _).trans (le_max_right _ _))
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
    hA hM1 hNB1 hNB2 b ((div_le_iff₀' hd0).1 l3) l2 (hW.a5.pos i) hmM hu
  rw [← hPdef, hKT] at r1 r2
  refine ⟨r1, fun vdm ψ η j hadm => ?_⟩
  subst hh'
  obtain ⟨-, h1, h2, h3⟩ := hadm
  exact r2 vdm ψ η j ⟨h1, h2, h3⟩

end ArtinGaloisProofs.CutoffMomentBound

theorem ArtinGalois.MeanValueTheory.cutoffMomentBoundReduction_holds : ArtinGalois.MeanValueTheory.CutoffMomentBoundReduction :=
  fun ⟨⟨hM, _, hP, _⟩, h31, hcut, _, _, h61, _⟩ h71 h72 =>
    ArtinGaloisProofs.CutoffMomentBound.main hM hP h31 hcut h61 h71 h72
