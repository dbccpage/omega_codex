import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.ConstantClasses.SpectralNorm
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.ConstantClasses.GaussNormComparison

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.ConstantClassPlane.Norm
open AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.ConstantClassPlane.Rho

noncomputable section

theorem spectral_norm_on_plane_atEveryPrime (p : ℕ) [Fact p.Prime] : Norm_Cut_atEveryPrime p := by
  intro X M z s H bp
  obtain ⟨C, hC, hB⟩ := gaussNorm_polynomialToPlaneHom_bounds_atEveryPrime s H bp
  obtain ⟨n0, hn0⟩ := s.hN.T_sub
  refine ⟨C, n0, fun n hn => ?_⟩
  have hT : s.S.T ⊆ (s.S.lat n : Set (padicRationalSpace p s.S.h)) := fun a ha => s.S.lat_mono hn (hn0 ha)
  replace hB := hB n hT
  have hr := (s.pb H bp).r_pos n
  have hρ := (s.pb H bp).ρ_pos n
  have hinj : Function.Injective (polynomialToPlaneHomAtEveryPrime s n) := by
    rw [injective_iff_map_eq_zero]
    intro P hP
    have h1 := (hB P).2.1
    have h2 := ((s.pb H bp).componentNorm_eq_zero_iff (hB P).1).2 hP
    exact (Polynomial.gaussNorm_eq_zero_iff (supNormAbsoluteValueAtEveryPrime s n hT) P (fun x hx => (supNormAbsoluteValueAtEveryPrime s n hT).eq_zero.1 hx) hρ).1
      (le_antisymm (h1.trans h2.le) (P.gaussNorm_nonneg _ hρ.le))
  let nu : IteratedPowerSeries s.G.CC → ℝ := fun f =>
    (Function.invFun (polynomialToPlaneHomAtEveryPrime s n) f).gaussNorm (supNormAbsoluteValueAtEveryPrime s n hT) ((s.pb H bp).ρ n)
  have hnu : ∀ P, nu (polynomialToPlaneHomAtEveryPrime s n P) = P.gaussNorm (supNormAbsoluteValueAtEveryPrime s n hT) ((s.pb H bp).ρ n) := fun P => by
    simp only [nu, Function.leftInverse_invFun hinj P]
  have hmul : ∀ f ∈ (polynomialToPlaneHomAtEveryPrime s n).range, ∀ g ∈ (polynomialToPlaneHomAtEveryPrime s n).range, nu (f * g) = nu f * nu g := by
    rintro _ ⟨P, rfl⟩ _ ⟨Q, rfl⟩
    rw [← map_mul, hnu, hnu, hnu]
    exact Polynomial.gaussNorm_mul (v := supNormAbsoluteValueAtEveryPrime s n hT) (fun x y => supNorm_add_le_max_thetaBaseField₂_atEveryPrime s n x y) hρ P Q
  have hlo : ∀ f ∈ (polynomialToPlaneHomAtEveryPrime s n).range, (s.pb H bp).gn n f ≤ C * nu f := by
    rintro _ ⟨P, rfl⟩
    rw [hnu]; exact (hB P).2.2
  have hsp := spectralNorm_eq_of_multiplicative_bounds_atEveryPrime (s.pb H bp) (S := (polynomialToPlaneHomAtEveryPrime s n).range) (nu := nu) (zero_lt_one.trans_le hC)
    (fun f _ => Polynomial.gaussNorm_nonneg _ _ hρ.le) hmul hlo (by
      rintro _ ⟨P, rfl⟩
      rw [hnu]; exact (hB P).2.1)
  have hSA : ∀ f ∈ (polynomialToPlaneHomAtEveryPrime s n).range, (s.pb H bp).A n ⊤ f := by
    rintro _ ⟨P, rfl⟩
    exact (hB P).1
  have hmono : ∀ b, ∀ f ∈ s.S.PolydiscTateAlgebra (thetaBaseField₂AtEveryPrime s), ex (s.β b) (s.γ b) * seriesToPlaneHomAtEveryPrime s n f ∈ (polynomialToPlaneHomAtEveryPrime s n).range := by
    intro b f hf
    refine ⟨Polynomial.C ⟨s.S.mono (scaledLatticeVector₃AtEveryPrime s n b) f,
      Subring.subset_closure ⟨_, scaledLatticeVector_mem_lattice₂_atEveryPrime s n b, f, hf, rfl⟩⟩, ?_⟩
    rw [polynomialToPlaneHomAtEveryPrime, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    exact restriction_monomial_scaledLatticeVector_atEveryPrime s n b f
  have hbr : ∀ a, (s.pb H bp).br a ∈ (polynomialToPlaneHomAtEveryPrime s n).range := fun a => by
    have := hmono a 1 (one_mem _)
    rwa [map_one, mul_one] at this
  obtain ⟨TR, hTR⟩ := T2_ring (K := s.G.CC) hr hρ
  let R : Subring (IteratedPowerSeries s.G.CC) := (polynomialToPlaneHomAtEveryPrime s n).range ⊓ TR
  have hy : planeY _ ∈ R := ⟨⟨Polynomial.X, by rw [polynomialToPlaneHomAtEveryPrime, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]⟩,
    (hTR _).2 (by have := (convergent_planeY_pow_and_levelGaussNorm_atEveryPrime (s.pb H bp) n 1).1; rw [pow_one] at this; exact this)⟩
  have hR : ∀ f ∈ s.S.PolydiscTateAlgebra (thetaBaseField₂AtEveryPrime s), seriesToPlaneHomAtEveryPrime s n f ∈ R := by
    intro f hf
    refine ⟨?_, (hTR _).2 (seriesToPlaneHom_convergent_contractive_atEveryPrime s H bp n ⟨hf.1, fun _ => Subfield.mem_top _⟩).1⟩
    have h1 := hmono 0 f hf
    have h2 : ex (s.β 0) (s.γ 0) = 1 := (s.pb H bp).bracket_zero₂
    rwa [h2, one_mul] at h1
  obtain ⟨hX, hK⟩ := X_and_theta_closure_mem_fractions_atEveryPrime s n R hy hR
  have hden : ∀ g : IteratedPowerSeries s.G.CC, (s.pb H bp).IsConvergentOverSubfield n g → ∀ ε : ℝ, 0 < ε → ∃ Q g' : IteratedPowerSeries s.G.CC, Q ∈ R ∧ Q ≠ 0 ∧ g' ∈ R ∧
      (s.pb H bp).ga n (Q * g - g') ≤ ε * (s.pb H bp).ga n Q := by
    intro g hg ε hε
    obtain ⟨u, ⟨Q, hQ, hQ0, hQu⟩, hu, he⟩ := poly_app_atEveryPrime (s.pb H bp) (planeFractionSubring R) _ s.G.FF_eq.le hK hX
      (le_Fr hy) hg hε
    refine ⟨Q, Q * u, hQ, hQ0, hQu, ?_⟩
    refine (congrArg ((s.pb H bp).ga n) (mul_sub (α := IteratedPowerSeries s.G.CC) Q g u).symm).le.trans
      ((ga_mul_eq_atEveryPrime (s.pb H bp) ((hTR _).1 hQ.2) (T2_sub_atEveryPrime _ hg.1 hu)).le.trans ?_)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right he (ga_nonneg_atEveryPrime _ _ _)
  refine ⟨levelSpectralNorm_mul_of_dense_atEveryPrime (s.pb H bp) (S := (polynomialToPlaneHomAtEveryPrime s n).range) (P := (· ∈ R)) hSA (fun f hf g hg => ?_)
      (fun g hg => hg.1) (fun g hg => (hTR _).1 hg.2) (one_mem R) (fun _ _ => mul_mem) hden hbr,
    levelGaussNorm_component_le_of_dense_atEveryPrime (s.pb H bp) (S := (polynomialToPlaneHomAtEveryPrime s n).range) (P := (· ∈ R)) hC hSA (fun f hf => ?_)
      (fun g hg => hg.1) (fun g hg => (hTR _).1 hg.2) (one_mem R) (fun _ _ => mul_mem) hden hbr⟩
  · rw [hsp _ (mul_mem hf hg), hsp _ hf, hsp _ hg]
    exact hmul f hf g hg
  · rw [hsp _ hf]
    exact hlo f hf

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.ConstantClassPlane.Norm

end
