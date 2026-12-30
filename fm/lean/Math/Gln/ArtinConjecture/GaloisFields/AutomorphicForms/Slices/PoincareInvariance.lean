import Gln.ArtinConjecture.GaloisFields.Statements.Slices.LocalSlicePieces
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Slices.Statement
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical
noncomputable section

namespace ArtinGaloisProofs.SliceMinorEstimates
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers

theorem P_right {k : Fld} [NumberField k] [IsCMField k] {r : ℕ} (Z : Fix k r) (h : RamanujanSelberg.G k r → ℂ) (x : RamanujanSelberg.G k r)
    (hx : ∀ a, h (a * x) = h a) (g : RamanujanSelberg.G k r) : Z.P h (g * x) = Z.P h g := by
  unfold Fix.P
  simp only [← mul_assoc, hx]

theorem P_lev {k : Fld} [NumberField k] [IsCMField k] {r L : ℕ} (Z : Fix k r) (h : RamanujanSelberg.G k r → ℂ) (hh : Lev L h) :
    Lev L (Z.P h) := fun u h1 h2 g => P_right Z h u (fun a => hh u h1 h2 a) g

theorem P_left {k : Fld} [NumberField k] [IsCMField k] {r : ℕ} (Z : Fix k r) (h : RamanujanSelberg.G k r → ℂ) (a : RationalGeneralLinear k r)
    (g : RamanujanSelberg.G k r) : Z.P h (a.1 * g) = Z.P h g := by
  unfold Fix.P
  congr 1
  funext u
  congr 1
  rw [← (Equiv.mulRight a).tsum_eq (fun b : RationalGeneralLinear k r => h (u.1⁻¹ * b.1 * g))]
  simp only [Equiv.coe_mulRight, Subgroup.coe_mul, mul_assoc]

theorem assembleN (hA : ArtinGalois.AutomorphicHeckeAnalysis.LocalSlicePieces.SlMin) (hU : ArtinGalois.AutomorphicHeckeAnalysis.LocalSlicePieces.SlUnr) (hL : ArtinGalois.AutomorphicHeckeAnalysis.LocalSlicePieces.SlLvl) (hI : ArtinGalois.AutomorphicHeckeAnalysis.LocalSlicePieces.SliceInL2Closure)
    (hD : ArtinGalois.AutomorphicHeckeAnalysis.LocalSlicePieces.SlDer) (hS : ArtinGalois.AutomorphicHeckeAnalysis.LocalSlicePieces.SliceDerivativeL2Bound) (hC : ArtinGalois.AutomorphicHeckeAnalysis.LocalSlicePieces.SlCnt) (hSm : ArtinGalois.AutomorphicHeckeAnalysis.LocalSlicePieces.SlSum) : ArtinGalois.BaseChangeLemmaOfInputs.KSlice := by
  unfold ArtinGalois.BaseChangeLemmaOfInputs.KSlice SliceN'
  intro k _ _ g n hk
  obtain ⟨MA, hA⟩ := hA k g n 0 hk
  obtain ⟨Sg0, hU⟩ := hU k g
  obtain ⟨OL, ML, hL⟩ := hL k g n hk
  obtain ⟨MI, hI⟩ := hI k g n hk
  obtain ⟨MD, hD⟩ := hD k g n hk
  obtain ⟨OS, MS, hS⟩ := hS k g n hk
  obtain ⟨OC, MC, hC⟩ := hC k g n 0 hk
  obtain ⟨MSm, hSm⟩ := hSm k g n 0 hk
  refine ⟨max (max OL OS) OC, max (max (max MA ML) (max MI MD)) (max (max MS MC) MSm), fun M₀ hM₀ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hM₀
  obtain ⟨κA, hA⟩ := hA M₀ hM₀.1.1.1
  obtain ⟨κL, hL⟩ := hL M₀ hM₀.1.1.2
  obtain ⟨κI, hI⟩ := hI M₀ hM₀.1.2.1
  obtain ⟨κD, hD⟩ := hD M₀ hM₀.1.2.2
  obtain ⟨κS, hS⟩ := hS M₀ hM₀.2.1.1
  obtain ⟨κC, hC⟩ := hC M₀ hM₀.2.1.2
  obtain ⟨κSm, hSm⟩ := hSm M₀ hM₀.2.2
  refine ⟨max (max (max κA κL) (max κI κD)) (max (max κS κC) κSm), fun κ hκ l Φa ha M h1 h2 j hj => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hκ
  have hA := hA κ hκ.1.1.1 l Φa ha M h1 h2
  obtain ⟨CL, hL⟩ := hL κ hκ.1.1.2 l Φa ha M h1 h2 j hj
  obtain ⟨CI, hI⟩ := hI κ hκ.1.2.1 l Φa ha M h1 h2 j hj
  obtain ⟨CD, hD⟩ := hD κ hκ.1.2.2 l Φa ha M h1 h2 j hj
  obtain ⟨CS, hS⟩ := hS κ hκ.2.1.1 l Φa ha M h1 h2 j hj
  obtain ⟨CC, hC⟩ := hC κ hκ.2.1.2 l Φa ha M h1 h2
  have hSm := hSm κ hκ.2.2 l Φa ha M h1 h2
  refine ⟨max (max (max CL CS) CC) 0, fun Φf B Lv y hB1 hdep hsz r hr => ?_⟩
  have hA := hA Φf B Lv y hB1 hdep hsz r hr
  have hL := hL Φf B Lv y hB1 hdep hsz r hr
  have hI := hI Φf B Lv y hB1 hdep hsz r hr
  have hD := hD Φf B Lv y hB1 hdep hsz r hr
  have hS := hS Φf B Lv y hB1 hdep hsz r hr
  have hC := hC Φf B Lv y hB1 hdep hsz r hr
  have hSm := hSm Φf B Lv y hB1 hdep hsz r hr
  have hLv : (1 : ℝ) ≤ Lv := by exact_mod_cast hsz.pos
  have hC0 : (0 : ℝ) ≤ max (max (max CL CS) CC) 0 := le_max_right _ _
  have hCL : CL ≤ max (max (max CL CS) CC) 0 := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hCS : CS ≤ max (max (max CL CS) CC) 0 := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hCC : CC ≤ max (max (max CL CS) CC) 0 := (le_max_right _ _).trans (le_max_left _ _)
  have hOL : OL ≤ max (max OL OS) OC := (le_max_left _ _).trans (le_max_left _ _)
  have hOS : OS ≤ max (max OL OS) OC := (le_max_right _ _).trans (le_max_left _ _)
  have hOC : OC ≤ max (max OL OS) OC := le_max_right _ _
  refine ⟨fun t ht => ⟨hA t ht, ?_⟩, fun x hx => ?_, hSm⟩
  · obtain ⟨L', Sg2, hL0, hLb, hLev, hsph⟩ := hL t ht
    obtain ⟨Sg3, hcont, hmem, happ⟩ := hI t ht
    have hX : (1 : ℝ) ≤ Lv * max 1 t.Q := one_le_mul_of_one_le_of_one_le hLv (le_max_left _ _)
    refine ⟨L', Sg0 ∪ Sg2 ∪ Sg3, hL0, hLb.trans (bound_mono hX hCL hC0 hOL), ?_, ⟨hcont, ?_, ?_, hmem, ?_⟩,
      P_lev _ _ hLev, ?_⟩
    · exact fun v hv => hU r v (fun h => hv (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
    · exact fun a x => P_left _ _ a x
    · exact fun v hv x hx a => P_right _ _ _ (hsph v (fun h => hv (Finset.mem_union_left _ (Finset.mem_union_right _ h))) x hx) a
    · intro e he
      obtain ⟨h, h1, h2, h3, h4⟩ := happ e he
      exact ⟨h, h1, h2, fun v hv => h3 v (fun h => hv (Finset.mem_union_right _ h)), h4⟩
    · intro d hd
      obtain ⟨heq, hc, hdiff⟩ := hD t ht d hd
      refine ⟨hc, ?_, hdiff⟩
      rw [heq]
      refine (hS t ht d hd).trans (ENNReal.ofReal_le_ofReal ?_)
      have hq : 0 ≤ t.Q ^ (-M) := Real.rpow_nonneg (Q_nonneg t) _
      have := bound_mono hX hCS hC0 hOS
      have hB0 : (0 : ℝ) ≤ B := by linarith
      calc CS * B * (↑Lv * max 1 t.Q) ^ OS * t.Q ^ (-M) = (CS * (↑Lv * max 1 t.Q) ^ OS) * B * t.Q ^ (-M) := by ring
        _ ≤ (max (max (max CL CS) CC) 0 * (↑Lv * max 1 t.Q) ^ max (max OL OS) OC) * B * t.Q ^ (-M) := by gcongr
        _ = _ := by ring
  · obtain ⟨hf, hn⟩ := hC x hx
    exact ⟨hf, hn.trans (bound_mono (one_le_mul_of_one_le_of_one_le hLv hx) hCC hC0 hOC)⟩

theorem slUnr_of (hψ : ArtinGalois.AdelicMeasuresSpectralDensities.PsiLoc) : ArtinGalois.AutomorphicHeckeAnalysis.LocalSlicePieces.SlUnr := by
  intro k _ _ g
  obtain ⟨-, S₀, hS₀⟩ := hψ k 0 (g.Z 0)
  refine ⟨S₀, fun r => ?_⟩
  have h0 := hS₀ S₀ le_rfl
  unfold Fix.Unr at h0 ⊢
  rw [g.hψ.1 r]
  rw [g.hψ.1 0] at h0
  exact h0

end ArtinGaloisProofs.SliceMinorEstimates
