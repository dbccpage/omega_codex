import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerGauge.DiagonalReduction
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerGauge.CasselmanShalikaBound
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace ArtinGaloisProofs.UnramifiedWhittakerGauge
open SymplecticTransfer AdelicSymplecticBasics ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AutomorphicHeckeAnalysis.Sx ArtinGalois.EllipticWhittakerLocal

theorem gauge {k : Type} [Field k] [NumberField k] (w : RamanujanSelberg.Pl k) (D : LocalCorrespondence.Ms (LocalCorrespondence.lf w)) (N : ℕ)
    (ψ : AddChar (LocalCorrespondence.lf w).K Circle) (t : GL (Fin N) (LocalCorrespondence.lf w).K) (hT : IsDiagonalNormalizingAddChar w ψ t)
    (Ω : Type) (e : Ω → Fin N → ℂ) (he : ∀ o i, ‖e o i‖ = 1) (W : Ω → (LocalCorrespondence.lf w).G N → ℂ)
    (hW : ∀ o, IsTranslatedSphericalWhittaker w ψ t (e o) (W o) ∧ ∀ μ : Fin N → ℤ, W o (cocharacterDiagonal D μ) = casselmanShalikaValue₂ w μ (e o)) :
    GaugeW D W := by
  obtain ⟨d, rfl⟩ := exists_eq_diagonal_of_isDiag hT.1
  obtain ⟨r, hr⟩ := exp_bd (v := w) d
  set B : ℝ := RamanujanSelberg.q w ^ N * (4 : ℝ) ^ (N * N) with hBdef
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le (one_le_pow₀ q_ge) (one_le_pow₀ (by norm_num))
  refine ⟨2 * r, B ^ (N * r), B, hB, fun o μ kk => ?_⟩
  obtain ⟨u1, hu1, e1⟩ := LocalCorrespondence.LocalFunctionalEquation.exists_unit_diagonal_uniformizer_pow D μ
  have hkk' : kk.1 ∈ IntegralGLSubgroup w (Fin N) := by
    have := kk.2
    show kk.1 ∈ IntegralGLSubgroup (LocalCorrespondence.lf w).v (Fin N)
    rw [← LocalCorrespondence.LocalFunctionalEquation.KO_eq_integralGL]; exact this
  have hkk : dg u1 * kk.1 ∈ IntegralGLSubgroup w (Fin N) := mul_mem (LocalLanglandsCorrespondence.psi.dg_mem_integralGL_of_norm_eq_one u1 hu1) hkk'
  have hev : LocalCorrespondence.ev (W o) (diagonal (fun i => (D.ϖ ^ μ i).val) * kk.1.val) =
      W o (tμ N w μ * (dg u1 * kk.1)) := by
    rw [e1, ← Units.val_mul, LocalCorrespondence.LocalFunctionalEquation.ev_val, mul_assoc]
  obtain ⟨u, b, c, k', hk', hu, hc, eg, hn⟩ := red D (hW o).1 (tμ N w μ * (dg u1 * kk.1))
  have hbd := hr μ b u _ k' c hkk hk' hu hc eg
  have hcs : W o (cocharacterDiagonal D b) = casselmanShalikaValue₂ w b (e o) := (hW o).2 b
  rw [hev]
  refine ⟨fun hne i j hij => ?_, ?_⟩
  · have h0 : casselmanShalikaValue₂ w b (e o) ≠ 0 := by
      intro h0; apply hne; rw [← norm_eq_zero, hn, hcs, h0, norm_zero]
    have hji : b j ≤ b i := antitone_of_casselmanShalika_ne_zero h0 (Fin.le_def.2 (by omega))
    have h1 := hbd i; have h2 := hbd j
    push_cast; omega
  · rw [hn, hcs]
    refine (norm_casselmanShalika_le b (e o) (he o)).trans ?_
    rw [← pow_add]
    apply pow_le_pow_right₀ hB
    have h3 : ∀ i, (b i).natAbs ≤ (μ i).natAbs + r := fun i => by have := hbd i; omega
    calc ∑ i, (b i).natAbs ≤ ∑ i, ((μ i).natAbs + r) := Finset.sum_le_sum fun i _ => h3 i
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring

end ArtinGaloisProofs.UnramifiedWhittakerGauge

theorem ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace.uGaugeSt_holds : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace.UGaugeSt := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace.UGaugeSt
  intro k _ _ w D N _ ψ t hT Ω e he W hW
  exact ArtinGaloisProofs.UnramifiedWhittakerGauge.gauge w D N ψ t hT Ω e he W hW
