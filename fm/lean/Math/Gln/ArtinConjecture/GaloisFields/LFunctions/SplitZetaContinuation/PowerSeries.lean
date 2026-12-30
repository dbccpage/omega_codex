import Gln.ArtinConjecture.GaloisFields.LFunctions.SplitZetaContinuation.CellBounds
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.EntryBoundsBallVolumes
open ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.GaugeRightTranslation

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QS G)
variable {n r : ℕ}

theorem zpow_neg_cpow_eq (x : LocalCorrespondence.LF) (z : ℤ) (s : ℂ) :
    ((((x.q : ℝ) ^ (-z)) : ℝ) : ℂ) ^ s = ((x.q : ℂ) ^ (-s)) ^ z := by
  have h : (0 : ℝ) < x.q := zero_lt_one.trans (one_lt_q x)
  have hc : (x.q : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  rw [Complex.cpow_def_of_ne_zero hc, ← Complex.exp_int_mul, Complex.cpow_def_of_ne_zero
    (Complex.ofReal_ne_zero.2 (zpow_pos h _).ne'), ← Complex.ofReal_log (zpow_pos h _).le, Real.log_zpow,
    ← Complex.natCast_log]
  push_cast
  ring_nf

theorem psi_cell (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (W₁ W₂ : Q.x.G r → ℂ) (s : ℂ) :
    Q.SplitUnfoldedZetaIntegral n r Φ W₁ W₂ s = ∑' μ₁ : Fin r → ℤ, ArtinGaloisProofs.IntegralExchange.qf Q.x μ₁ * ∫ k₁, (∑' μ₂ : Fin r → ℤ,
      ArtinGaloisProofs.IntegralExchange.qf Q.x μ₂ * (((Q.x.q : ℂ) ^ (-s)) ^ (∑ i, μ₁ i + ∑ i, μ₂ i) *
        CellInnerIntegral Q n r Φ W₁ W₂ μ₁ μ₂ k₁)) ∂Q.D.dk r := by
  unfold QS.SplitUnfoldedZetaIntegral LocalCorrespondence.iwasawaIntegral₂
  refine tsum_congr fun μ₁ => ?_
  refine congrArg (ArtinGaloisProofs.IntegralExchange.qf Q.x μ₁ * ·) (integral_congr_ae (Eventually.of_forall fun k₁ => ?_))
  beta_reduce
  rw [← diagonalUniformiserPower_val Q.D μ₁, ← Units.val_mul, ev_val]
  refine tsum_congr fun μ₂ => ?_
  refine congrArg (ArtinGaloisProofs.IntegralExchange.qf Q.x μ₂ * ·) ?_
  rw [CellInnerIntegral, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun k₂ => ?_)
  beta_reduce
  rw [← diagonalUniformiserPower_val Q.D μ₂, ← Units.val_mul, ev_val, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun b => ?_)
  beta_reduce
  rw [show Q.uT b * (DiagonalUniformiserPower Q.D μ₁ * k₁.1).val = (uU Q b * (DiagonalUniformiserPower Q.D μ₁ * k₁.1)).val by simp only [Units.val_mul, val_eq_unitriangular], ev_val]
  have e₂ : DiagonalUniformiserPower Q.D μ₂ = ArtinGaloisProofs.IntegralExchange.tD Q.D μ₂ := Units.ext rfl
  have hd2 : ‖(DiagonalUniformiserPower Q.D μ₂ * k₂.1).val.det‖ = (Q.x.q : ℝ) ^ (-(∑ i, μ₂ i)) := by
    rw [e₂]; exact ArtinGaloisProofs.IntegralExchange.norm_det_torus_mul_compact Q.D μ₂ k₂.2
  rw [norm_det_cell Q b μ₁ k₁.2, hd2, ← zpow_add₀ (zero_lt_one.trans (one_lt_q Q.x)).ne', ← neg_add, zpow_neg_cpow_eq]
  unfold CellIntegrand₂ eL
  ring

theorem sum_fib {ι : Type} (f : ι → ℂ) (e : ι → ℕ) (X : ℂ) (h : Summable fun p => f p * X ^ e p) :
    HasSum (fun m : ℕ => (∑' p : {p // e p = m}, f p.val) * X ^ m) (∑' p, f p * X ^ e p) := by
  refine ((Equiv.sigmaFiberEquiv e).hasSum_iff.2 h.hasSum).sigma fun m => ?_
  have h' : Summable fun p : {p // e p = m} => f p.val * X ^ e p.val := h.subtype {p | e p = m}
  have e' : (∑' p : {p // e p = m}, f p.val * X ^ e p.val) = (∑' p : {p // e p = m}, f p.val) * X ^ m := by
    rw [← tsum_mul_right]
    exact tsum_congr fun p => by rw [show e p.val = m from p.2]
  exact e' ▸ h'.hasSum

theorem series_of_gauge (hrn : r < n) (l : Fin r) (hl : l.val + 1 = r) (A : ℝ) (hA : 1 ≤ A) :
    ∃ C' : ℝ, ∀ (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ), Q.Test ω Φ →
    ∀ W₁ W₂ : Q.x.G r → ℂ, GaugeA Q.D W₁ A → GaugeA Q.D W₂ A → LevelW (fun _ : Unit => W₁) →
    (∀ u g : Q.x.G r, u.val.BlockTriangular id → (∀ i, u.val i i = 1) → ‖W₁ (u * g)‖ = ‖W₁ g‖) →
    ∃ (d : ℕ) (cf : ℕ → ℂ), ∀ s : ℂ, C' < s.re →
      HasSum (fun m : ℕ => cf m * ((Q.x.q : ℂ) ^ (-s)) ^ m) (Q.SplitUnfoldedZetaIntegral n r Φ W₁ W₂ s * ((Q.x.q : ℂ) ^ (-s)) ^ d) := by
  obtain ⟨B, hB, hbd⟩ := cell_bound Q hrn l hl A hA
  set q : ℝ := (Q.x.q : ℝ) with hq'
  have hq : 1 < q := one_lt_q Q.x
  have hq0 : 0 < q := zero_lt_one.trans hq
  obtain ⟨N₀, hN₀⟩ := exists_pow Q.x (q ^ r * B)
  refine ⟨N₀, fun ω Φ hΦ W₁ W₂ h₁ h₂ hL hu => ?_⟩
  obtain ⟨C, M, N, hC, hT⟩ := hbd ω Φ hΦ W₁ W₂ h₁ h₂ hu
  have := ArtinGaloisProofs.IntegralExchange.isFiniteMeasure_maximalCompact Q.D r
  set T : (Fin r → ℤ) × (Fin r → ℤ) → ℂ := fun p => CellTerm₂ Q n r Φ W₁ W₂ p.1 p.2 with hTd
  let d : ℕ := 2 * r * M
  let e : (Fin r → ℤ) × (Fin r → ℤ) → ℕ := fun p => (∑ i, p.1 i + ∑ i, p.2 i + d).toNat
  refine ⟨d, fun m => ∑' p : {p // e p = m}, T p.val, fun s hs => ?_⟩
  set X : ℂ := (Q.x.q : ℂ) ^ (-s)
  set t : ℝ := ‖X‖ with ht
  have htv : t = q ^ (-s.re) := by
    rw [ht, show X = ((q : ℝ) : ℂ) ^ (-s) by simp [X, hq'], Complex.norm_cpow_eq_rpow_re_of_pos hq0, Complex.neg_re]
  have ht0 : 0 < t := htv ▸ Real.rpow_pos_of_pos hq0 _
  have hX : X ≠ 0 := norm_pos_iff.1 ht0
  have hs0 : 0 ≤ s.re := (Nat.cast_nonneg N₀).trans hs.le
  have ht1 : t ≤ 1 := htv ▸ Real.rpow_le_one_of_one_le_of_nonpos hq.le (by linarith)
  have hρ : q ^ r * B * t < 1 := by
    rw [htv, Real.rpow_neg hq0.le, mul_inv_lt_iff₀ (Real.rpow_pos_of_pos hq0 _), one_mul]
    refine hN₀.trans_lt ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_lt_rpow_of_exponent_lt hq hs
  have hz : ∀ p : (Fin r → ℤ) × (Fin r → ℤ), T p ≠ 0 →
      (∀ i, (p.2 i - p.1 i).natAbs ≤ N) ∧ ∀ i, -(M : ℤ) ≤ p.1 i ∧ -(M : ℤ) ≤ p.2 i := by
    intro p hp
    by_contra hh
    refine hp ?_
    have := (hT p.1 p.2).2 (by
      by_contra h'
      push Not at h'
      exact hh ⟨h'.1, fun i => h'.2 i⟩)
    simp only [hTd, CellTerm₂, this, integral_zero, mul_zero]
  have he : ∀ p, T p ≠ 0 → (e p : ℤ) = ∑ i, p.1 i + ∑ i, p.2 i + d ∧ S p.1 + S p.2 ≤ e p + d := by
    intro p hp
    obtain ⟨-, h2⟩ := hz p hp
    have a : ∀ μ : Fin r → ℤ, (∀ i, -(M : ℤ) ≤ μ i) → -((r : ℤ) * M) ≤ ∑ i, μ i ∧ (S μ : ℤ) ≤ ∑ i, μ i + 2 * (r * M) := by
      intro μ hμ
      constructor
      · calc -((r : ℤ) * M) = ∑ _i : Fin r, -(M : ℤ) := by simp
          _ ≤ _ := Finset.sum_le_sum fun i _ => hμ i
      · have : ∑ i, ((μ i).natAbs : ℤ) ≤ ∑ i, (μ i + 2 * (M : ℤ)) :=
          Finset.sum_le_sum fun i _ => by have := hμ i; omega
        rw [Finset.sum_add_distrib] at this
        simp only [S, Nat.cast_sum]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
        linarith
    obtain ⟨a1, b1⟩ := a p.1 fun i => (h2 i).1
    obtain ⟨a2, b2⟩ := a p.2 fun i => (h2 i).2
    have hd : (d : ℤ) = 2 * ((r : ℤ) * M) := by simp only [d]; push_cast; ring
    have h1 : (e p : ℤ) = ∑ i, p.1 i + ∑ i, p.2 i + d := Int.toNat_of_nonneg (by omega)
    exact ⟨h1, by omega⟩
  have hbT : ∀ p : (Fin r → ℤ) × (Fin r → ℤ),
      ‖T p * X ^ e p‖ ≤ (C * (Q.D.dk r).real Set.univ / t ^ d) * ((q ^ r * B * t) ^ S p.1 * (q ^ r * B * t) ^ S p.2) := by
    intro p
    by_cases hp : T p = 0
    · rw [hp, zero_mul, norm_zero]; positivity
    have h1 : ‖T p‖ ≤ (q ^ r) ^ S p.1 * (q ^ r) ^ S p.2 * (C * B ^ (S p.1 + S p.2) * (Q.D.dk r).real Set.univ) := by
      simp only [hTd, CellTerm₂, norm_mul]
      refine mul_le_mul (mul_le_mul (ArtinGaloisProofs.IntegralExchange.norm_modulusFactor_le_pow _) (ArtinGaloisProofs.IntegralExchange.norm_modulusFactor_le_pow _) (norm_nonneg _) (by positivity)) ?_
        (norm_nonneg _) (by positivity)
      exact norm_integral_le_of_norm_le_const (Eventually.of_forall fun k₁ => (hT p.1 p.2).1 k₁)
    have h2 : t ^ e p ≤ t ^ (S p.1 + S p.2) / t ^ d := by
      rw [le_div_iff₀ (pow_pos ht0 _), ← pow_add]
      exact pow_le_pow_of_le_one ht0.le ht1 (he p hp).2
    rw [norm_mul, norm_pow, ← ht]
    refine (mul_le_mul h1 h2 (by positivity) (by positivity)).trans (le_of_eq ?_)
    rw [mul_pow (q ^ r * B), mul_pow (q ^ r * B), mul_pow, mul_pow, pow_add, pow_add]
    ring
  have hsum : Summable fun p => T p * X ^ e p := by
    have h0 : 0 ≤ q ^ r * B * t := by positivity
    have hg := ArtinGaloisProofs.IntegralExchange.sum_geo r h0 hρ
    exact Summable.of_norm_bounded ((hg.mul_of_nonneg hg (fun _ => pow_nonneg h0 _) fun _ => pow_nonneg h0 _).mul_left _) hbT
  convert sum_fib T e X hsum using 1
  rw [hsum.tsum_prod, psi_cell, ← tsum_mul_right]
  refine tsum_congr fun μ₁ => ?_
  let box : Finset (Fin r → ℤ) := Fintype.piFinset fun i => Finset.Icc (μ₁ i - N) (μ₁ i + N)
  have hbox : ∀ μ₂ ∉ box, ∀ k₁, CellInnerIntegral Q n r Φ W₁ W₂ μ₁ μ₂ k₁ = 0 := by
    intro μ₂ hμ₂
    refine (hT μ₁ μ₂).2 (Or.inl ?_)
    by_contra h
    push Not at h
    exact hμ₂ (Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (by have := h i; omega))
  have hTbox : ∀ μ₂ ∉ box, T (μ₁, μ₂) = 0 := fun μ₂ h => by simp [hTd, CellTerm₂, hbox μ₂ h]
  rw [tsum_eq_sum (s := box) (fun μ₂ h => by rw [hTbox μ₂ h, zero_mul])]
  rw [integral_congr_ae (Eventually.of_forall fun k₁ => tsum_eq_sum (s := box) (fun μ₂ h => by rw [hbox μ₂ h k₁]; simp))]
  rw [integral_finsetSum _ (fun μ₂ _ => ((integrable_Jc Q hΦ hrn.le W₁ W₂ hL μ₁ μ₂).const_mul _).const_mul _),
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ₂ _ => ?_
  rw [integral_const_mul, integral_const_mul]
  by_cases hp : T (μ₁, μ₂) = 0
  · rw [hp, zero_mul]
    simp only [hTd, CellTerm₂] at hp
    linear_combination (X ^ (∑ i, μ₁ i + ∑ i, μ₂ i) * X ^ d) * hp
  · rw [← zpow_natCast X (e (μ₁, μ₂)), (he _ hp).1]
    simp only [zpow_add₀ hX, zpow_natCast]
    simp only [hTd, CellTerm₂, X, zpow_add₀ (show (Q.x.q : ℂ) ^ (-s) ≠ 0 from hX)]
    ring

theorem norm_whittaker_unitriangular_mul {x : LocalCorrespondence.LF} {r : ℕ} {σ : LocalCorrespondence.Irr x r} {ψ : AddChar x.K Circle} {W : x.G r → ℂ} (hW : W ∈ σ.Wh ψ)
    (u g : x.G r) (h1 : u.val.BlockTriangular id) (h2 : ∀ i, u.val i i = 1) : ‖W (u * g)‖ = ‖W g‖ := by
  obtain ⟨Λ, a, hΛ, rfl⟩ := hW
  show ‖Λ (σ.π (u * g) a)‖ = ‖Λ (σ.π g a)‖
  rw [map_mul, Module.End.mul_apply, hΛ u h1 h2, norm_mul, Circle.norm_coe, one_mul]

end ArtinGaloisProofs.EntryBoundsBallVolumes
