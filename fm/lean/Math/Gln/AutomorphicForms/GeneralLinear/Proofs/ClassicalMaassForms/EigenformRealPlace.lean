import Gln.AutomorphicForms.GeneralLinear.ClassicalMaassForms.EigenformInfinitePlace

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.EigenformRealPlace
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ClassicalMaassForms

theorem fixedByCompact_iff_rotationInvariant₂ {H : Type} [Group H] {n : ℕ} (j : GL (Fin n) ℝ →* H) (φ : H → ℂ) : SphericalVectors.FxK j φ ↔ IsSpecialOrthogonalInvariant j φ := by
  constructor
  · intro h o h1 h2 g
    exact h o (by rw [IsUnitaryGL, Matrix.conjTranspose_eq_transpose_of_trivial]; exact h1) (fun _ => h2) g
  · intro h o h1 h2 g
    refine h o ?_ (h2 (by simp [dd])) g
    rw [IsUnitaryGL, Matrix.conjTranspose_eq_transpose_of_trivial] at h1; exact h1

theorem main : AdelicAnalysis.AdelesLocallyCompact → ArchimedeanParameters.St_sd → ArchimedeanParameters.TotallyRealArchimedeanIdentification → InfinitesimalCharacterAtRealPlace → St_Ewk → EigenformOfArchimedeanKernels → EigenformClassAtRealPlace → SmoothingAtRealPlace → TotallyRealSphericalEigenform := by
  intro adl sd arR einfR wk ee1 ecR esmR F _ _ _ f T a τ l hT hI hR
  haveI := adl F
  obtain ⟨⟨μ, hμ⟩, -⟩ := sd
  obtain ⟨A, hA⟩ := arR F
  have hj := (hA f.n τ).2
  obtain ⟨⟨e, he⟩, hinf⟩ := einfR F f.n τ (jA A τ) hj
  obtain ⟨𝓕, hK, h1, h2⟩ := wk F ℝ μ _ A f.n τ l hμ.1
  have hIA := (hinf f.φ l).1 hI
  obtain ⟨w₁, h, S, b, M, u, hE, hk⟩ := ee1 F ℝ μ _ A f τ 𝓕 T a hμ.1 (fun F hF => (hK F hF).1) (h1 _ hIA) hT
  have fx : SphericalVectors.FxK (jA A τ) f.φ := (fixedByCompact_iff_rotationInvariant₂ _ _).2 (by rw [he]; exact hR e)
  obtain ⟨v, hc, hf, hs⟩ := ecR F _ A τ f T a w₁ h S b M u hE fx
  obtain ⟨v', hc', hr', hsm', hs'⟩ := esmR F τ e ⟨f.n, f.pos, w₁, h⟩ v hc (by rw [← he]; exact (fixedByCompact_iff_rotationInvariant₂ _ _).1 hf)
  obtain ⟨hd, -, hb, -⟩ := hE
  have hcc := hc'
  obtain ⟨hcusp, -, -⟩ := hcc
  refine ⟨⟨f.n, f.pos, v', hcusp⟩, rfl, ?_, fun x hx => ?_, (hinf _ _).2 (h2 v' hIA.1 (by rw [he]; exact hsm') (hk v' hc')), fun e' => ?_⟩
  · filter_upwards [S.finite_toSet.compl_mem_cofinite] with x hx
    exact ⟨_, hs' _ _ (hs x (by simpa using hx))⟩
  · rw [← hb x hx]
    exact hs' _ _ (hs x (Finset.disjoint_right.1 hd hx))
  · rw [← hj e', he]; exact hr'

end GeneralLinearForms.Proofs₂.EigenformRealPlace
