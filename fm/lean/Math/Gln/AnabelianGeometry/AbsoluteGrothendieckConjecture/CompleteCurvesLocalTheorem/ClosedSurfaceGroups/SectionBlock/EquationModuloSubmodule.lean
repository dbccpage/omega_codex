import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.SectionBlock.FibreFormCommutes

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.SectionBlock
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.W71.Sn AbsoluteGrothendieck.W71.Ch
  AbsoluteGrothendieck.W71.Js PowerSeries Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_eq_X_pow_mul_unit₂ {CC : Type} [Field CC] {g : PowerSeries CC} (hg : g ≠ 0) :
    ∃ (m : ℕ) (u : (PowerSeries CC)ˣ), g = X ^ m * (u : PowerSeries CC) := by
  obtain ⟨m, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible hg (X_irreducible (R := CC))
  exact ⟨m, u⁻¹, by rw [← hu, Units.mul_inv_cancel_right]⟩

theorem semilinear_matrix_action_smul {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {R : ℕ}
    (U : Matrix (Fin R) (Fin R) (PowerSeries CC)) (σ : CC →+* CC) (χ : CC) (f : PowerSeries CC)
    (v : Fin R → PowerSeries CC) : semilinearMatrixAction₃ U σ χ (f • v) = rescaleMapHom σ χ f • semilinearMatrixAction₃ U σ χ v := by
  funext r
  simp only [semilinearMatrixAction₃, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

def sectionGaloisAction₂ {g h R : ℕ} (G : GaussField₂ p g) (β : (Fin h → ℤ_[p]) → G.CC) (U : Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h))
    (σ : RingAut G.CC) (u : padicAbsGaloisGroup p) (v : Fin R → PowerSeries G.CC) : Fin R → PowerSeries G.CC :=
  semilinearMatrixAction₃ (fun r l => onZ G.io β (U r l)) σ (G.io (chi p u)) v

theorem sectionGaloisAction_smul {g h R : ℕ} (G : GaussField₂ p g) (β : (Fin h → ℤ_[p]) → G.CC) (U : Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h))
    (σ : RingAut G.CC) (u : padicAbsGaloisGroup p) (f : PowerSeries G.CC) (v : Fin R → PowerSeries G.CC) :
    sectionGaloisAction₂ G β U σ u (f • v) = rescaleMapHom σ (G.io (chi p u)) f • sectionGaloisAction₂ G β U σ u v := semilinear_matrix_action_smul _ _ _ f v

theorem sectionGaloisAction_sub {g h R : ℕ} (G : GaussField₂ p g) (β : (Fin h → ℤ_[p]) → G.CC) (U : Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h))
    (σ : RingAut G.CC) (u : padicAbsGaloisGroup p) (v w : Fin R → PowerSeries G.CC) :
    sectionGaloisAction₂ G β U σ u (v - w) = sectionGaloisAction₂ G β U σ u v - sectionGaloisAction₂ G β U σ u w :=
  funext fun r => (semilinearMatrixAction_sub _ _ _ v w r).symm

theorem theta_equation_mod_span_of_action (hp3 : 3 ≤ p) {d e R q : ℕ} {act c up U T δ S lam} (hB : ClosedSurfaceClasses.IsFreeSenModuleWithJetCondition p d e R act c up U T δ S lam)
    (G : GaussField₂ p (d + 1)) {L : Subfield G.CC} {x0 : G.CC} {F : Polynomial G.CC} (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F)
    (A : GaussFieldAbelConverse.GaussFieldArithmeticForm (G.ext hL)) (res : isometricAutFixing A.H →* A.U) (hio : A.io = G.io) (hres : GaussFieldAbelConverse.IsRes A res)
    (V : Subgroup (padicInertiaSubgroup p)) (hV : IsOpen (V : Set (padicInertiaSubgroup p))) {β} (hβ : beta p G.io G.θ c = β)
    (hth : ∀ a, onZ G.io β (th p a) = es (β a))
    (Φ : isometricAutFixing A.H → (Fin R → PowerSeries G.CC) → Fin R → PowerSeries G.CC)
    (hΦ : ∀ σ, Φ σ = sectionGaloisAction₂ G β (U (res σ)) σ.1 (res σ : padicInertiaSubgroup p))
    {W : Matrix (Fin R) (Fin q) (PowerSeries G.CC)} {La : Matrix (Fin q) (Fin R) (PowerSeries G.CC)}
    {g : PowerSeries G.CC} {y : Fin q → G.CC} (hW : ∀ j, IsEig β (T.map (onS G.io β)) (y j) fun r => W r j)
    (hLa : La * W = g • (1 : Matrix (Fin q) (Fin q) _)) (hg : g ≠ 0)
    (hS : ∀ m ∈ S, saturationKernelMatrix W La g *ᵥ (fun r => onZ G.io β (m r)) = 0) (hWd : ∀ j, dd β δ (fun r => W r j) = 0)
    (hΦW : ∀ σ, (res σ : padicInertiaSubgroup p) ∈ V → ∀ k, saturationKernelMatrix W La g *ᵥ Φ σ (W *ᵥ k) = 0)
    (N : Fin R → PowerSeries G.CC) (hQN : saturationKernelMatrix W La g *ᵥ N = g • N) (hd : dd β δ N = 0)
    (hN : ∀ σ, (res σ : padicInertiaSubgroup p) ∈ V → saturationKernelMatrix W La g *ᵥ Φ σ N =
      (C (G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p))) : PowerSeries G.CC) •
        rescaleMapHom (σ.1 : G.CC →+* G.CC) (G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p))) g • N) (x : G.CC) :
    saturationKernelMatrix W La g *ᵥ (g • ThetaConnection (T.map (onS G.io β)) (es x • N) - (X * derivative (R := G.CC) g) • (es x • N) -
      ((1 + C x * X) * g) • (es x • N)) = 0 := by
  subst hβ
  obtain ⟨m, u, hu⟩ := exists_eq_X_pow_mul_unit₂ hg
  obtain ⟨n, rfl⟩ : ∃ n, N = (u : PowerSeries G.CC) • n :=
    ⟨((u⁻¹ : (PowerSeries G.CC)ˣ) : PowerSeries G.CC) • N, by rw [smul_smul, Units.mul_inv, one_smul]⟩
  set Q := saturationKernelMatrix W La g with hQ
  have hQn : Q *ᵥ n = g • n := by
    rw [mulVec_smul, smul_comm g] at hQN
    exact smul_right_injective _ u.ne_zero hQN
  have χ0 : ∀ v, G.io (chi p v) ≠ 0 := fun v => by
    rw [← norm_ne_zero_iff, G.io_norm, norm_chi_eq_one]; exact one_ne_zero
  have hA : ∀ (σ : G.CC →+* G.CC) χ, rescaleMapHom σ χ g = C (χ ^ m) * X ^ m * rescaleMapHom σ χ u := fun σ χ => by
    rw [hu, map_mul, map_pow, A_X, mul_pow, map_pow]
  have hC : ∀ (a : G.CC) (v : Fin R → PowerSeries G.CC), a • v = (C a : PowerSeries G.CC) • v := fun a v =>
    funext fun r => smul_eq_C_mul _ _
  have key := theta_eq_weight_smul_mod_stable_submodule hp3 hB G hL A res hio hres V hV rfl hth (LinearMap.ker Q.mulVecLin) hS Φ hΦ
    (fun f hf => by
      have h1 := congrArg (dd (beta p G.io G.θ c) δ) (smul_eq_of_saturationKernelMatrix_mulVec_eq_zero (show saturationKernelMatrix W La g *ᵥ f = 0 from hf))
      rw [dd_series_smul, EigensectionsModuloSubmodule.sc_mv, dd_finset_sum] at h1
      simpa [dd_series_smul, hWd, hg] using h1)
    (fun f hf => saturationKernelMatrix_mulVec_theta_eq_zero hW hLa hg hf) (fun σ hσ f hf => by
      have h1 := hΦW σ hσ (La *ᵥ f)
      rw [← smul_eq_of_saturationKernelMatrix_mulVec_eq_zero (show saturationKernelMatrix W La g *ᵥ f = 0 from hf), hΦ, sectionGaloisAction_smul, mulVec_smul, ← hΦ] at h1
      refine (smul_eq_zero.1 h1).resolve_left ?_
      rw [hA]
      exact mul_ne_zero (mul_ne_zero ((map_ne_zero_iff _ C_injective).2 (pow_ne_zero _ (χ0 _)))
        (pow_ne_zero _ X_ne_zero)) (u.isUnit.map _).ne_zero) n
    ((mul_eq_zero.1 ((dd_series_smul _ _).symm.trans hd)).resolve_left u.ne_zero) (m + 1) (fun σ hσ => by
      have h1 := hN σ hσ
      rw [hΦ, sectionGaloisAction_smul, mulVec_smul, ← hΦ, hA] at h1
      change Q *ᵥ _ = 0
      rw [hC, mulVec_sub, mulVec_smul, hQn, sub_eq_zero]
      refine smul_right_injective _ (u.isUnit.map (rescaleMapHom (σ.1 : G.CC →+* G.CC)
        (G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p))))).ne_zero (h1.trans ?_)
      simp only [smul_smul, hu, map_pow]
      congr 1
      ring)
  have h2 : Q *ᵥ (ThetaConnection (T.map (onS G.io (beta p G.io G.θ c))) n - ((m + 1 : ℕ) : G.CC) • n) = 0 := by
    funext r
    ext k
    obtain ⟨z, hz, e⟩ := mem_supJetKernel_iff.1 (key k)
    have h3 : seriesVanishesToOrder k ((Q *ᵥ (ThetaConnection (T.map (onS G.io (beta p G.io G.θ c))) n - ((m + 1 : ℕ) : G.CC) • n - z)) r) :=
      vanishingCoeffs_sum k Finset.univ _ fun l => vanishingCoeffs_mul_left (Q r l) (e l)
    rw [mulVec_sub _ _ z, show Q *ᵥ z = 0 from hz, sub_zero] at h3
    simpa using h3 k le_rfl
  have h3 : X * derivative (R := G.CC) g = 
      X ^ m * ((m : PowerSeries G.CC) * (u : PowerSeries G.CC) + X * derivative (R := G.CC) (u : PowerSeries G.CC)) := by
    rw [hu, Derivation.leibniz, Derivation.leibniz_pow, derivative_X]
    rcases m with _ | m <;> simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel] <;> push_cast <;> ring
  rw [show g • ThetaConnection (T.map (onS G.io (beta p G.io G.θ c))) (es x • (u : PowerSeries G.CC) • n) -
      (X * derivative (R := G.CC) g) • (es x • (u : PowerSeries G.CC) • n) -
      ((1 + C x * X) * g) • (es x • (u : PowerSeries G.CC) • n) = (es x * g * u) •
        (ThetaConnection (T.map (onS G.io (beta p G.io G.θ c))) n - ((m + 1 : ℕ) : G.CC) • n) from funext fun r => by
    simp only [hC, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, thetaOperator_smul₂, eigensection_derivative_es, h3, map_natCast]
    rw [hu]
    push_cast
    ring, mulVec_smul, h2, smul_zero]

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.SectionBlock
