import Gln.ArtinConjecture.GaloisFields.LFunctions.GodementJacquetLocal.DualZetaIntegral
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalZetaFourier

theorem locT : ArtinGalois.HeckeEigenStandardLevel.LocalSeriesFunctionalEquation := by
  unfold ArtinGalois.HeckeEigenStandardLevel.LocalSeriesFunctionalEquation
  intro hStd hGJ hSph hLLC hWell π' w J J₀ κ f σ τ B a b hTC hJJ hJK hJo hκm hκ1 hflc hfcs hfJ hhat hgen hpar
    hB hinv hab
  obtain ⟨D, hD⟩ := hStd π'.K w
  obtain ⟨V0, V', Φ, hPar, hDual, hΦ, hE0, -, hEul, hGam, c0, m0, hc0, hEps⟩ := hWell.1 π' w hTC
  obtain ⟨a0, ε0, r0, hL0⟩ := hLLC.2.2.1
  let L : ArtinGalois.AutZ.LL := ⟨a0, ε0, r0, hL0⟩
  have hσV : (L.r (LocalCorrespondence.lf w) π'.f.n σ).Iso V0 := hpar a0 ε0 r0 V0 hL0 hPar
  obtain ⟨μ, hμ, hμJ⟩ := exists_haar (x := LocalCorrespondence.lf w) (n := π'.f.n) J hJo (hJJ.trans hJK)
  have npos : 0 < π'.f.n := π'.odd.pos
  have H : ArtinGaloisProofs.LaurentPolynomialValue.Hyp L (LocalCorrespondence.lf w) π'.f.n σ τ B μ Φ := ⟨hLLC, hGJ, npos, hgen, hμ, hB, hinv, hΦ⟩
  have hφ : ArtinGalois.Z.IsSchwartzVanishingIf (x := LocalCorrespondence.lf w) (n := π'.f.n) false f := ⟨⟨hflc, hfcs⟩, by simp⟩
  obtain ⟨E, E', ⟨c1, hc1⟩, ⟨c', hc'⟩, hFE⟩ := H.fe D hφ a b
  have hb : ∀ g ∈ J₀, τ.π g b = (κ g : ℂ) • b := fun g hg => (hab g hg).2
  have hZh : ∀ t, godementJacquetZeta₂ μ (godementJacquetFourier D f) (fun g => B (σ.π g⁻¹ a) b) t = (J.relIndex J₀ : ℂ) * B a b := fun t =>
    hat_int (x := LocalCorrespondence.lf w) (n := π'.f.n) μ D J J₀ hJo hJJ hJK hμJ κ f B a b (hhat D hD) hinv hb t
  have hE'far : ∀ u : ℂ, c' < u.re → ArtinGaloisProofs.LaurentPolynomialValue.ev (LocalCorrespondence.lf w) E' u =
      (J.relIndex J₀ : ℂ) * B a b * (L.r (LocalCorrespondence.lf w) π'.f.n τ).WeilDeligneLFactorInv Φ u := by
    intro u hu
    rw [← hZh u, ← H.flip_eq a b]
    exact (hc' u hu).symm
  have hE' := eq_of_far (ev_diff _ E') ((ArtinGaloisProofs.LEpsilonFactorComparison₂.differentiable_Linv _ Φ).const_mul _) c' hE'far
  have hV'τ : V'.Iso (L.r (LocalCorrespondence.lf w) π'.f.n τ) :=
    ArtinGaloisProofs.WeilDeligneLocalComparison.dual_iso (ArtinGaloisProofs.ParameterFamilyRepresentations.dual_iso (ArtinGaloisProofs.CriticalFormFunctionalEquation₂.iso_symm hσV) (ArtinGaloisProofs.CriticalFormFunctionalEquation₂.iso_refl V') hDual) H.dual
  have hLinvV0 : ∀ t, V0.WeilDeligneLFactorInv Φ t = (L.r (LocalCorrespondence.lf w) π'.f.n σ).WeilDeligneLFactorInv Φ t := fun t =>
    ArtinGaloisProofs.CriticalFormFunctionalEquation₂.inverse_LFactor_eq_of_iso_of_deg (ArtinGaloisProofs.CriticalFormFunctionalEquation₂.iso_symm hσV) hΦ hΦ t
  have hLinvV' : ∀ t, V'.WeilDeligneLFactorInv Φ t = (L.r (LocalCorrespondence.lf w) π'.f.n τ).WeilDeligneLFactorInv Φ t := fun t =>
    ArtinGaloisProofs.CriticalFormFunctionalEquation₂.inverse_LFactor_eq_of_iso_of_deg hV'τ hΦ hΦ t
  have hepsF : ∀ s, ArtinGalois.ZZ.epsF π' w s = (L.r (LocalCorrespondence.lf w) π'.f.n σ).eps L.ε Φ D.ψ (s + π'.x) := by
    have hex : ∃ e : ℂ → ℂ, ∃ a ε r V Φ ψ, LocalCorrespondence.IsLocalLanglandsData a ε r ∧ π'.IsPar w V ∧ LocalCorrespondence.LF.deg Φ = -1 ∧
        ArtinSoluble.Z.IsStdPsi w ψ ∧ ∀ s : ℂ, e s = V.eps ε Φ ψ (s + π'.x) :=
      ⟨_, a0, ε0, r0, V0, Φ, D.ψ, hL0, hPar, hΦ, hD, fun s => rfl⟩
    obtain ⟨a1, ε1, r1, V1, Φ1, ψ1, hL1, hP1, hΦ1, hψ1, he1⟩ := Classical.epsilon_spec hex
    intro s
    have he1' : ArtinGalois.ZZ.epsF π' w s = V1.eps ε1 Φ1 ψ1 (s + π'.x) := he1 s
    rw [he1']
    have hi : V1.Iso (L.r (LocalCorrespondence.lf w) π'.f.n σ) := ArtinGaloisProofs.CriticalFormFunctionalEquation₂.iso_symm (hpar a0 ε0 r0 V1 hL0 hP1)
    exact ArtinGaloisProofs.CriticalFormFunctionalEquation₂.eps_std hLLC hL0 hL1 hi hΦ1 hΦ hψ1 hD _
  have hεne : ∀ s, (L.r (LocalCorrespondence.lf w) π'.f.n σ).eps L.ε Φ D.ψ (s + π'.x) ≠ 0 := fun s => by
    rw [← hepsF, hEps s]
    refine mul_ne_zero hc0 ?_
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h => ArtinGaloisProofs.LaurentPolynomialValue.q_ne _ h.1
  obtain ⟨c3, hc3⟩ := poly_ne (π'.euler w) hE0 _ (ArtinGaloisProofs.LaurentPolynomialValue.q_gt' (LocalCorrespondence.lf w))
  have hPne : ∀ s : ℂ, c3 < s.re → (L.r (LocalCorrespondence.lf w) π'.f.n σ).WeilDeligneLFactorInv Φ (s + π'.x) ≠ 0 := fun s hs => by
    rw [← hLinvV0, ← hEul s]; exact hc3 s hs
  obtain ⟨-, c2, hc2⟩ := ArtinGalois.Z.conv_holds (LocalCorrespondence.lf w) π'.f.n μ D (fun g => B (σ.π g a) b) f npos hμ
    (ArtinGaloisProofs.z6fact2.mc_cont B a b) (ArtinGalois.Z.matrixCoefficientModerateGrowth_holds (LocalCorrespondence.lf w) π'.f.n σ τ B a b npos hinv) hφ
  refine ⟨max (max (c1 - π'.x) (c2 - π'.x)) c3, fun s hs => ?_⟩
  have hs1 : c1 < (s + (π'.x : ℂ)).re := by
    rw [Complex.add_re, Complex.ofReal_re]
    linarith [le_max_left (c1 - π'.x) (c2 - π'.x), le_max_left (max (c1 - π'.x) (c2 - π'.x)) c3]
  have hs2 : c2 < (s + (π'.x : ℂ)).re := by
    rw [Complex.add_re, Complex.ofReal_re]
    linarith [le_max_right (c1 - π'.x) (c2 - π'.x), le_max_left (max (c1 - π'.x) (c2 - π'.x)) c3]
  have hs3 : c3 < s.re := lt_of_le_of_lt (le_max_right _ _) hs
  let F : (LocalCorrespondence.lf w).G π'.f.n → ℂ := fun g =>
    f g.val * B (σ.π g a) b * ((‖g.val.det‖ : ℝ) : ℂ) ^ ((s + π'.x) + ((π'.f.n : ℂ) - 1) / 2)
  have hFi : Integrable F μ := hc2 _ hs2
  have hFJ : ∀ g, ∀ j ∈ J, F (g * j) = F g := by
    intro g j hj
    have hσj : σ.π j a = a := by
      have := (hab j (hJJ hj)).1
      rwa [hκ1 j hj, Units.val_one, one_smul] at this
    have e1 : f (g * j).val = f g.val := by
      rw [Units.val_mul]; exact (hfJ j hj g.val).1
    have e2 : σ.π (g * j) a = σ.π g a := by rw [map_mul, Module.End.mul_apply, hσj]
    have e3 : ‖(g * j).val.det‖ = ‖g.val.det‖ := by
      rw [Units.val_mul, Matrix.det_mul, norm_mul, ArtinGaloisProofs.z6fact2.norm_det_eq_one_of_mem_KO (x := LocalCorrespondence.lf w) (n := π'.f.n) (hJK (hJJ hj)), mul_one]
    simp only [F, e1, e2, e3]
  have hser : ArtinGalois.HeckeEigenStandardLevel.ser w J f (((π'.N : ℝ) - 1) / 2 + π'.x) (fun g => B (σ.π g a) b) s = fun c => F c.out :=
    funext fun c => trm_eq_mul_norm_det_cpow w f π'.x _ s c.out
  have hsum := coset_hasSum (x := LocalCorrespondence.lf w) (n := π'.f.n) μ J hJo hμJ F hFJ hFi
  have hnorm := coset_hasSum (x := LocalCorrespondence.lf w) (n := π'.f.n) (E := ℝ) μ J hJo hμJ (fun g => ‖F g‖)
    (fun g j hj => by show ‖F (g * j)‖ = ‖F g‖; rw [hFJ g j hj]) hFi.norm
  refine ⟨?_, ?_⟩
  · rw [hser]; exact hnorm.summable
  · rw [hser]
    suffices hv : (J.relIndex J₀ : ℂ) * B a b * (π'.gamma w s)⁻¹ = ∫ g, F g ∂μ by rw [hv]; exact hsum
    have hZ : ∫ g, F g ∂μ = godementJacquetZeta₂ μ f (fun g => B (σ.π g a) b) (s + π'.x) := rfl
    have k1 := hc1 _ hs1
    have k2 := hFE (s + π'.x)
    rw [hE' (1 - (s + π'.x))] at k2
    rw [hZ, hGam s, hepsF s, hLinvV0, hLinvV', inv_div, mul_div_assoc',
      div_eq_iff (mul_ne_zero (hεne s) (hPne s hs3))]
    unfold ArtinGaloisProofs.LaurentPolynomialValue.ev at k2
    linear_combination k2 - (L.r (LocalCorrespondence.lf w) π'.f.n σ).eps L.ε Φ D.ψ (s + π'.x) * k1

end ArtinGaloisProofs.LocalZetaFourier
