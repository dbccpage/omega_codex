import Gln.ArtinConjecture.GaloisFields.LFunctions.NonsplitZetaConvergence.DeterminantBound
set_option autoImplicit false
set_option linter.all false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.a5y_conv
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G) {n r : ℕ}
local instance : BorelSpace Q.y.K := ⟨rfl⟩

theorem norm_absD_upG_mul (a : Fin r → ℤ) (κ : RamanujanSelberg.KO Q.y.v r) (g : Q.x.G r) (s : ℂ) :
    ‖Q.absDetPow (upG Q (ArtinGaloisProofs.a5x_one.tA Q.Dy a * κ.1) * g) s‖ =
      ‖g.val.det‖ ^ s.re * ((((Q.y.q : ℝ) ^ 2)⁻¹) ^ s.re) ^ (∑ i, a i) := by
  have hq := q1 Q.y
  show ‖((‖(upG Q (ArtinGaloisProofs.a5x_one.tA Q.Dy a * κ.1) * g).val.det‖ : ℝ) : ℂ) ^ s‖ = _
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (norm_pos_iff.2 (GeneralLinearGroup.det_ne_zero _))]
  rw [Units.val_mul, det_mul, norm_mul,
    show (upG Q (ArtinGaloisProofs.a5x_one.tA Q.Dy a * κ.1)).val.det = Q.e.f (ArtinGaloisProofs.a5x_one.tA Q.Dy a * κ.1).val.det from
      (RingHom.map_det _ _).symm, ArtinGaloisProofs.InertUnramifiedVector.norm_e, det_eq,
    Real.mul_rpow (by positivity) (norm_nonneg _), mul_comm]
  congr 1
  have e : ((Q.y.q : ℝ)⁻¹ ^ ∑ i, a i) ^ 2 = (((Q.y.q : ℝ) ^ 2)⁻¹) ^ ∑ i, a i := by
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, inv_pow]
  rw [e, ← Real.rpow_intCast, ← Real.rpow_mul (by positivity), mul_comm, Real.rpow_mul (by positivity),
    Real.rpow_intCast]

theorem gauge_up {σ' : LocalCorrespondence.Irr Q.x r} {ψ : AddChar Q.x.K Circle} {W' : Q.x.G r → ℂ} (hW : W' ∈ σ'.Wh ψ)
    {A : ℝ} (hA : 1 ≤ A) (hg : GaugeA Q.Dx W' A) (g : Q.x.G r) :
    ∃ (c : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (μ : Fin r → ℤ) (κ : RamanujanSelberg.KO Q.y.v r),
      ‖W' (upG Q (ArtinGaloisProofs.a5x_one.tA Q.Dy μ * κ.1) * g)‖ ≤ C * A ^ AbsExponentSum μ ∧
      (W' (upG Q (ArtinGaloisProofs.a5x_one.tA Q.Dy μ * κ.1) * g) ≠ 0 → ∀ i j : Fin r, j.val = i.val + 1 → μ j - c ≤ μ i) := by
  have : CompactSpace (RamanujanSelberg.KO Q.y.v r) := ArtinGaloisProofs.a5x_one.compactSpace_maximalCompact₂ Q.y r
  let θ : Q.x.Kˣ := Units.map Q.e.f.toMonoidHom Q.Dy.ϖ
  have hθ : ‖θ.val‖ = (Q.x.q : ℝ)⁻¹ := by
    show ‖Q.e.f Q.Dy.ϖ.val‖ = _
    rw [ArtinGaloisProofs.InertUnramifiedVector.norm_e, LocalCorrespondence.LocalFunctionalEquation.norm_pi, inv_pow, ← ArtinGaloisProofs.InertUnramifiedVector.residueCard_eq_sq Q]
    rfl
  obtain ⟨c, C, hC, h⟩ := gauge_tr Q.Dx hW hA hg θ hθ (fun κ : RamanujanSelberg.KO Q.y.v r => upG Q κ.1 * g)
    (((Units.continuous_val.comp continuous_subtype_val).matrix_map Q.e.cont).matrix_mul continuous_const)
  refine ⟨c, C, hC, fun μ κ => ?_⟩
  have e : LocalCorrespondence.ev W' (diagonal (fun i => (θ ^ μ i).val) * (upG Q κ.1 * g).val) =
      W' (upG Q (ArtinGaloisProofs.a5x_one.tA Q.Dy μ * κ.1) * g) := by
    have : diagonal (fun i => (θ ^ μ i).val) = (upG Q (ArtinGaloisProofs.a5x_one.tA Q.Dy μ)).val := by
      show _ = (diagonal fun i => (Q.Dy.ϖ ^ μ i).val).map Q.e.f
      rw [Matrix.diagonal_map (map_zero _)]
      congr 1
      funext i
      simp only [Units.val_zpow_eq_zpow_val, Function.comp, map_zpow₀]
      rfl
    rw [this, ← Units.val_mul, LocalCorrespondence.LocalFunctionalEquation.ev_val, ← mul_assoc, upG, upG, ← map_mul]
  have := h μ κ
  rwa [e] at this

theorem hat_bound {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ} (hΦ : Q.Test ω Φ) (hr : r < n)
    (g : Q.x.G r) : ∃ (C : ℝ), 0 ≤ C ∧ ∀ (a : Fin r → ℤ) (κ : RamanujanSelberg.KO Q.y.v r) (b : Fin r → Q.y.K),
      ‖LocalCorrespondence.hat Q.Dy (Q.InertPartialOrbitalIntegral n r Φ (upG Q (ArtinGaloisProofs.a5x_one.tA Q.Dy a * κ.1) * g).val) b‖ ≤
        C * ((Q.y.q : ℝ) ^ (2 * n + (n - r - 1) * r + r)) ^ AbsExponentSum a := by
  have : Q.Dy.dx.IsAddHaarMeasure := Q.Dy.haar
  obtain ⟨R, C, hC, h⟩ := Fa_support_and_norm_le Q hΦ hr g
  obtain ⟨C1, hC1, hvol⟩ := box_le Q.Dy (Fin r) R
  refine ⟨C * C1, mul_nonneg hC hC1, fun a κ b => ?_⟩
  have hb := fun x => h (ArtinGaloisProofs.a5x_one.tA Q.Dy a * κ.1) x (AbsExponentSum a) (hT_le Q.Dy a κ) (det_le Q.Dy a κ)
  let S : Set (Fin r → Q.y.K) := {x | ∀ i, ‖x i‖ ≤ (Q.y.q : ℝ) ^ (R + AbsExponentSum a)}
  have hS : IsCompact S := by
    have : S = Set.univ.pi fun _ => Metric.closedBall (0 : Q.y.K) ((Q.y.q : ℝ) ^ (R + AbsExponentSum a)) := by
      ext p; simp [S, Metric.mem_closedBall]
    rw [this]; exact isCompact_univ_pi fun _ => isCompact_closedBall _ _
  let B : ℝ := C * ((Q.y.q : ℝ) ^ (2 * n + (n - r - 1) * r)) ^ AbsExponentSum a
  have hi : Integrable (S.indicator fun _ => B) (Measure.pi fun _ : Fin r => Q.Dy.dx) :=
    (integrable_indicator_iff hS.isClosed.measurableSet).2 (integrableOn_const hS.measure_lt_top.ne)
  refine (norm_integral_le_of_norm_le hi (Filter.Eventually.of_forall fun x => ?_)).trans ?_
  · rw [norm_mul, Circle.norm_coe, mul_one]
    by_cases hx : Q.InertPartialOrbitalIntegral n r Φ (upG Q (ArtinGaloisProofs.a5x_one.tA Q.Dy a * κ.1) * g).val x = 0
    · rw [hx, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => by positivity) _
    · rw [Set.indicator_of_mem]
      · exact (hb x).2
      · intro i
        refine (norm_le_pi_norm x i).trans ((hT_le Q.Dy a κ x).trans ?_)
        rw [pow_add, mul_comm ((Q.y.q : ℝ) ^ R)]
        exact mul_le_mul_of_nonneg_left ((hb x).1 hx) (by positivity)
  · rw [integral_indicator_const _ hS.isClosed.measurableSet, smul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (hvol (AbsExponentSum a)) (by positivity)).trans (le_of_eq ?_)
    rw [Fintype.card_fin, pow_add _ (2 * n + (n - r - 1) * r) r, mul_pow]
    simp only [B]
    ring

theorem hat_zero {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ} (hΦ : Q.Test ω Φ) (hr : r < n)
    (g : Q.x.G r) (hr0 : 0 < r) : ∃ d : ℕ, ∀ (a : Fin r → ℤ) (κ : RamanujanSelberg.KO Q.y.v r),
      LocalCorrespondence.hat Q.Dy (Q.InertPartialOrbitalIntegral n r Φ (upG Q (ArtinGaloisProofs.a5x_one.tA Q.Dy a * κ.1) * g).val) (Q.eFirst r) ≠ 0 →
        a ⟨0, hr0⟩ ≤ d := by
  have : Q.Dy.dx.IsAddHaarMeasure := Q.Dy.haar
  obtain ⟨ε, hε, hinv⟩ := Fa_add_eq_of_norm_vecMul_le Q hΦ hr g
  obtain ⟨t, ht⟩ : ∃ t, Q.Dy.ψ t ≠ 1 := by
    by_contra h
    push Not at h
    exact Q.Dy.ne (DFunLike.ext _ _ fun t => (h t).trans (AddChar.one_apply _).symm)
  have hq := q1 Q.y
  obtain ⟨d, hd⟩ := pow_unbounded_of_one_lt (‖t‖ / ε) hq
  refine ⟨d, fun a κ hne => by_contra fun hlt => hne ?_⟩
  let z : Fin r → Q.y.K := Pi.single ⟨0, hr0⟩ t
  have hz : ‖z ᵥ* (ArtinGaloisProofs.a5x_one.tA Q.Dy a * κ.1).val‖ ≤ ε := by
    rw [Units.val_mul, ← vecMul_vecMul, norm_vecMul_integral_unit]
    refine (pi_norm_le_iff_of_nonneg hε.le).2 fun i => ?_
    show ‖(z ᵥ* diagonal fun i => (Q.Dy.ϖ ^ a i).val) i‖ ≤ ε
    rw [vecMul_diagonal, norm_mul, ArtinGaloisProofs.a5x_one.norm_uniformizer_zpow_eq_inv_zpow, ArtinGaloisProofs.a5x_one.residueCard_real_eq_natCast, _root_.inv_zpow']
    by_cases hi : i = ⟨0, hr0⟩
    · subst hi
      rw [show z ⟨0, hr0⟩ = t from Pi.single_eq_same _ _]
      calc ‖t‖ * (Q.y.q : ℝ) ^ (-a ⟨0, hr0⟩) ≤ ‖t‖ * (Q.y.q : ℝ) ^ (-(d : ℤ)) :=
            mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hq.le (by omega)) (norm_nonneg _)
        _ ≤ ε := by
            rw [_root_.zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
            rw [div_lt_iff₀ hε] at hd
            linarith
    · rw [show z i = 0 from Pi.single_eq_of_ne hi _, norm_zero, zero_mul]
      exact hε.le
  set φ := Q.InertPartialOrbitalIntegral n r Φ (upG Q (ArtinGaloisProofs.a5x_one.tA Q.Dy a * κ.1) * g).val with hφ
  have hdot : z ⬝ᵥ Q.eFirst r = t := by
    simp only [z, single_dotProduct, QL.eFirst]
    simp
  have key := integral_add_right_eq_self (μ := Measure.pi fun _ : Fin r => Q.Dy.dx)
    (fun x => φ x * (Q.Dy.ψ (x ⬝ᵥ Q.eFirst r) : ℂ)) z
  have e : ∀ x, φ (x + z) * (Q.Dy.ψ ((x + z) ⬝ᵥ Q.eFirst r) : ℂ) =
      (Q.Dy.ψ t : ℂ) * (φ x * (Q.Dy.ψ (x ⬝ᵥ Q.eFirst r) : ℂ)) := fun x => by
    rw [hφ, hinv _ x z hz, add_dotProduct, hdot, AddChar.map_add_eq_mul, Circle.coe_mul]
    ring
  simp only [e, integral_const_mul] at key
  by_contra h0
  refine ht (Circle.ext ?_)
  exact (mul_left_eq_self₀.1 key).resolve_right h0

theorem main : ArtinGalois.EllipticWhittakerLocal.YConv := by
  intro F k _ _ _ _ _ G m r' hmr Q _ _ A hA
  have hr : r' + 1 < m + 1 := by omega
  have hq := q1 Q.y
  set E := 2 * (m + 1) + (m + 1 - (r' + 1) - 1) * (r' + 1) + (r' + 1) with hE
  have hB : 1 ≤ A * (Q.y.q : ℝ) ^ E := one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ hq.le)
  have hη0 : 0 < ((Q.y.q : ℝ) ^ 2)⁻¹ := by positivity
  obtain ⟨C0, hser⟩ := series (B := A * (Q.y.q : ℝ) ^ E * (Q.y.q : ℝ) ^ (r' + 1))
    (one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ hq.le)) hη0
    (inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq two_ne_zero))
  refine ⟨C0, fun ω Φ hΦ σ' W' hW hG s g => ?_⟩
  obtain ⟨c, CW, hCW, hW'⟩ := gauge_up Q hW hA hG g
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  · obtain ⟨R, C, hC, hFa⟩ := Fa_support_and_norm_le Q hΦ hr g
    refine intNAbs_of_support_bound Q.Dy _ hB hη0 hser (C * CW * ‖g.val.det‖ ^ s.re) (R + (r' + 1) * c) (σ := s.re) (fun a κ => ?_)
      (Or.inl ⟨hs, fun a κ hne i => ?_⟩)
    · rw [norm_mul, norm_mul, norm_absD_upG_mul]
      have h1 := ((hFa (ArtinGaloisProofs.a5x_one.tA Q.Dy a * κ.1) (Q.eLast _) (AbsExponentSum a) (hT_le Q.Dy a κ) (det_le Q.Dy a κ)).2).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (pow_le_pow_right₀ hq.le (show _ ≤ E from Nat.le_add_right _ _)) _) hC)
      refine (mul_le_mul_of_nonneg_right (mul_le_mul h1 (hW' a κ).1 (norm_nonneg _) (by positivity))
        (by positivity)).trans (le_of_eq ?_)
      rw [mul_pow A]; ring
    · have h1 := (hFa (ArtinGaloisProofs.a5x_one.tA Q.Dy a * κ.1) (Q.eLast _) (AbsExponentSum a) (hT_le Q.Dy a κ) (det_le Q.Dy a κ)).1
        (left_ne_zero_of_mul (left_ne_zero_of_mul hne))
      have h2 := (comp_le Q.Dy a κ (Q.eLast (r' + 1)) (Fin.last r')).trans h1
      rw [show Q.eLast (r' + 1) (Fin.last r') = 1 by simp [QL.eLast], norm_one, one_mul, ← zpow_natCast,
        zpow_le_zpow_iff_right₀ hq] at h2
      have h3 := chain ((hW' a κ).2 (right_ne_zero_of_mul (left_ne_zero_of_mul hne))) i (Fin.last r') (Fin.le_last _)
      push_cast at h3 ⊢
      omega
  · obtain ⟨C, hC, hhat⟩ := hat_bound Q hΦ hr g
    obtain ⟨d, hd⟩ := hat_zero Q hΦ hr g (Nat.succ_pos r')
    refine intNAbs_of_support_bound Q.Dy _ hB hη0 hser (C * CW * ‖g.val.det‖ ^ s.re) (d + (r' + 1) * c) (σ := s.re) (fun a κ => ?_)
      (Or.inr ⟨hs, fun a κ hne i => ?_⟩)
    · rw [norm_mul, norm_mul, norm_absD_upG_mul]
      refine (mul_le_mul_of_nonneg_right (mul_le_mul (hhat a κ _) (hW' a κ).1 (norm_nonneg _) (by positivity))
        (by positivity)).trans (le_of_eq ?_)
      rw [← hE, mul_pow A]; ring
    · have h1 := hd a κ (left_ne_zero_of_mul (left_ne_zero_of_mul hne))
      have h3 := chain ((hW' a κ).2 (right_ne_zero_of_mul (left_ne_zero_of_mul hne))) ⟨0, Nat.succ_pos r'⟩ i
        (Fin.mk_le_of_le_val (Nat.zero_le _))
      push_cast at h3 ⊢
      omega

end ArtinGaloisProofs.a5y_conv
