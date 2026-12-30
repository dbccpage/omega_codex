import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegrals.Section
import Gln.ArtinConjecture.GaloisFields.PadicGroups.OrbitalIntegralUnfolding.SeriesComparison
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix
open scoped Classical
noncomputable section

theorem ArtinGalois.EllipticWhittakerLocal.inertZetaUnfoldingOfGauge_holds : ArtinGalois.EllipticWhittakerLocal.InertZetaUnfoldingOfGauge := by
  unfold ArtinGalois.EllipticWhittakerLocal.InertZetaUnfoldingOfGauge
  intros F k _ _ _ _ _ hgauge G m r' hodd hlt Q a εf rr lam hL hlam hNx hNy
  set r : ℕ := r' + 1 with hr
  set M : ℕ := m + 1 - 2 * r with hMdef
  have h : m + 1 = r + (M + r) := by omega
  have hM : 0 < M := by omega
  obtain ⟨V, hV, E, hvol⟩ := ArtinGaloisProofs.InertUnfolding₂.box_vol Q (m + 1) r
  have hδ : -(2 * G.δ) ≠ 0 := fun h0 => ArtinGaloisProofs.InertUnramifiedVector.two_δ_ne Q (by
    have := congrArg (algebraMap k Q.x.K) h0
    rw [map_neg, map_mul, map_zero, map_ofNat, neg_eq_zero] at this
    exact this)
  set t : kˣ := Units.mk0 _ hδ with ht
  refine ⟨![t ^ (r * (m + 1 - r - 1)), t ^ r, t], 0, ((r + 2 * r + (M + 2) * E + (m + 1) + 1 : ℕ) : ℝ), ?_⟩
  intro ω Φ hΦ σ' ωP hgen hexp hcc W' hW' s hs
  have hψ : Continuous (Q.Dx.ψ⁻¹ : AddChar Q.x.K Circle) := Q.Dx.cont.comp continuous_neg
  have hψ1 : (Q.Dx.ψ⁻¹ : AddChar Q.x.K Circle) ≠ 1 := inv_ne_one.2 Q.Dx.ne
  have hg := hgauge Q.x Q.Dx r σ' _ hψ hψ1 hgen hexp W' hW'
  set l : Q.x.Kˣ := Units.map (algebraMap k Q.x.K).toMonoidHom t with hl'
  have hl : (l : Q.x.K) = -(2 * Q.δv) := by
    show algebraMap k Q.x.K (-(2 * G.δ)) = _
    rw [map_neg, map_mul, map_ofNat]
    rfl
  obtain ⟨h1, h2⟩ := ArtinGaloisProofs.InertUnfolding₂.main Q h hM (by omega) hΦ hcc hW' hg hV hvol s hs l hl
  refine ⟨_, h2, h1, ?_⟩
  congr 1
  have hn : (0 : ℝ) ≤ ‖(l : Q.x.K)‖ := norm_nonneg _
  have hne : ((‖(l : Q.x.K)‖ ^ r : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (pow_ne_zero r (norm_ne_zero_iff.2 l.ne_zero))
  have e0 : ((‖(l : Q.x.K)‖ ^ (r * (m + 1 - r - 1)) : ℝ) : ℂ) ^ (1 / 2 : ℂ) =
      ((‖(l : Q.x.K)‖ ^ r : ℝ) : ℂ) ^ ((((m + 1 : ℕ) : ℂ) - r - 1) / 2) := by
    rw [pow_mul]
    generalize hx : ‖(l : Q.x.K)‖ ^ r = x at hne ⊢
    have hx0 : 0 ≤ x := hx ▸ pow_nonneg hn r
    rw [← Real.rpow_natCast x, Complex.ofReal_cpow hx0, ← Complex.cpow_mul]
    · congr 1
      push_cast [Nat.cast_sub (show r ≤ m + 1 by omega), Nat.cast_sub (show 1 ≤ m + 1 - r by omega)]
      ring
    · rw [← Complex.ofReal_log hx0]; simp [Real.pi_pos]
    · rw [← Complex.ofReal_log hx0]; simp [Real.pi_pos.le]
  simp only [ArtinGalois.EllipticWhittakerLocal.QL.inertProportionalityFactor, ArtinGaloisProofs.InertUnfolding₂.IwasawaComparisonConstant, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    zpow_zero, mul_one, Units.val_pow_eq_pow_val, map_pow, norm_pow]
  rw [Complex.cpow_add _ _ hne, ← e0]
  rfl
