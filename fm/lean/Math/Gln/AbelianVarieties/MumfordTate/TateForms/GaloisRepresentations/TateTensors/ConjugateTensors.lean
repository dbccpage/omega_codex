import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSections.AverageConjugate
import Gln.AbelianVarieties.MumfordTate.TateForms.Lattices.IntegralFrames.ConjugateLatticeForm
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSeries.Holomorphy

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

variable {J : Type} [Fintype J] [DecidableEq J] {d : ℕ}

theorem siegel_period_of_isSp {s : Mat ℝ (g + g)} (hs : IsSymplecticMatrix s) : Sieg (per (cx s)) :=
  InU.sieg ⟨s, hs, Sim.refl _⟩

theorem isSp_ratCast_real {γ : Mat ℚ (g + g)} (h : IsSymplecticMatrix γ) : IsSymplecticMatrix (qr γ) := h.map (Rat.castHom ℝ)

theorem isSec_smul₂ {Ω : Mat ℂ g} {F : (Fin (g + g) → ℝ) → ℂ} (h : IsSec Ω F) (c : ℂ) :
    IsSec Ω (c • F) := by
  obtain ⟨f, hf, hx⟩ := h
  refine ⟨c • f, hf.const_smul c, fun x => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, hx x]
  ring

theorem entry_mul_denominator_eq_intCast {γ : Mat ℚ n} {M : Mat ℤ n} (hM : zq M = (d : ℚ) • γ) (a b : Fin n) :
    ((γ a b : ℚ) : ℝ) * d = (M a b : ℝ) := by
  have h := congrFun (congrFun hM a) b
  simp only [zq, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at h
  have h2 : ((M a b : ℚ) : ℝ) = (((d : ℚ) * γ a b : ℚ) : ℝ) := by rw [h]
  push_cast at h2
  linarith

theorem ratMatrix_mulVec_ratVector {γ : Mat ℚ n} {M : Mat ℤ n} (hM : zq M = (d : ℚ) • γ) (hd : d ≠ 0)
    {K : ℕ} (hK : K ≠ 0) (v : Fin n → ℤ) : qr γ *ᵥ rr K v = rr (d * K) (M *ᵥ v) := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK
  funext i
  simp only [qr, rr, mulVec, dotProduct, Matrix.map_apply]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← entry_mul_denominator_eq_intCast hM i j]
  field_simp

theorem ratVector_add_ratVector {K K' : ℕ} (hK : K ≠ 0) (hK' : K' ≠ 0) (u u' : Fin n → ℤ) :
    rr K u + rr K' u' = rr (K * K') (K' • u + K • u') := by
  have h1 : (K : ℝ) ≠ 0 := by exact_mod_cast hK
  have h2 : (K' : ℝ) ≠ 0 := by exact_mod_cast hK'
  funext i
  simp only [rr, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
  push_cast
  field_simp

theorem natCast_vector_eq_ratVector_one {m : ℕ} (l : Fin n → Fin m) :
    (fun i => ((l i : ℕ) : ℝ)) = rr 1 fun i => ((l i : ℕ) : ℤ) := by
  funext i
  simp [rr]

theorem symplecticForm_mulVec_of_isSp {A : Mat ℝ (g + g)} (hA : IsSymplecticMatrix A) (a b : Fin (g + g) → ℝ) :
    RealAlternatingForm (A *ᵥ a) (A *ᵥ b) = RealAlternatingForm a b := by
  unfold RealAlternatingForm
  rw [← vecMul_transpose A a, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
    show Aᵀ * StandardAlternatingMatrix₂ ℝ g * A = StandardAlternatingMatrix₂ ℝ g from hA]

theorem exists_rat_half_symplecticForm_ratVector {K K' : ℕ} (u v : Fin (g + g) → ℤ) :
    ∃ q : ℚ, RealAlternatingForm (rr K u) (rr K' v) / 2 = q := by
  refine ⟨((fun i => (u i : ℚ) / K) ⬝ᵥ StandardAlternatingMatrix₂ ℚ g *ᵥ fun i => (v i : ℚ) / K') / 2, ?_⟩
  rw [RealAlternatingForm, ← symplecticForm_map (g := g) (Rat.castHom ℝ)]
  simp only [rr, dotProduct, mulVec, Matrix.map_apply, Rat.coe_castHom]
  push_cast
  rfl

theorem small_neg_one_zpow (k : ℤ) : IsSmallAlgebraicInteger 1 ((-1 : ℂ) ^ k) := by
  rcases Int.even_or_odd k with h | h
  · rw [h.neg_one_zpow]
    exact ⟨isIntegral_one, fun σ => by simp⟩
  · rw [h.neg_one_zpow]
    exact ⟨isIntegral_one.neg, fun σ => by simp⟩

theorem norm_mul_theta_le (P : Pt g) (x : Fin (g + g) → ℝ) :
    ‖P.c * thetaConstantWithChar (per (cx P.k)) x‖ ≤ P.H := by
  obtain ⟨H0, hH0, hreg⟩ := Sieg.exists_reg (siegel_period_of_isSp P.sp)
  have hc : Continuous fun x => P.c * thetaConstantWithChar (per (cx P.k)) x := by
    refine continuous_const.mul (continuous_iff_continuousAt.2 fun x => ?_)
    exact (thetaSeries_continuousAt (by linarith) hreg x).comp
      (Continuous.prodMk continuous_const continuous_id).continuousAt
  have hcl : IsClosed {x | ‖P.c * thetaConstantWithChar (per (cx P.k)) x‖ ≤ P.H} :=
    isClosed_le (continuous_norm.comp hc) continuous_const
  have hmem : ∀ (K : ℕ) m, K ≠ 0 → ‖P.c * thetaConstantWithChar (per (cx P.k)) (rr K m)‖ ≤ P.H :=
    fun K m hK => by simpa using (P.size K m hK).2 (RingEquiv.refl ℂ)
  have ht : Filter.Tendsto (fun k : ℕ => rr (k + 1) fun i => ⌊((k + 1 : ℕ) : ℝ) * x i⌋)
      Filter.atTop (nhds x) := by
    rw [tendsto_pi_nhds]
    intro i
    have h0 : Filter.Tendsto (fun k : ℕ => x i - 1 / ((k : ℝ) + 1)) Filter.atTop (nhds (x i)) := by
      simpa using (tendsto_const_nhds (x := x i)).sub tendsto_one_div_add_atTop_nhds_zero_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h0 tendsto_const_nhds (fun k => ?_)
      (fun k => ?_)
    · have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have h1 := Int.sub_one_lt_floor (((k + 1 : ℕ) : ℝ) * x i)
      simp only [rr]
      push_cast at h1 ⊢
      rw [le_div_iff₀ hk]
      have e : (x i - 1 / ((k : ℝ) + 1)) * ((k : ℝ) + 1) = ((k : ℝ) + 1) * x i - 1 := by
        field_simp
      linarith
    · have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have h1 := Int.floor_le (((k + 1 : ℕ) : ℝ) * x i)
      simp only [rr]
      push_cast at h1 ⊢
      rw [div_le_iff₀ hk]
      linarith
  exact hcl.mem_of_tendsto ht (Filter.Eventually.of_forall fun k => hmem _ _ (Nat.succ_ne_zero k))

theorem theta_comp_ratSymplectic_ne_zero (hF : Facts g) (P : Pt g) {γ : Mat ℚ (g + g)} (hγ : IsSymplecticMatrix γ) :
    (fun x => (P.c • thetaConstantWithChar (per (cx P.k))) (qr γ *ᵥ x)) ≠ 0 := by
  obtain ⟨x0, hx0⟩ := hF.big _ (siegel_period_of_isSp P.sp)
  intro h
  have hu : IsUnit (qr γ).det := (Matrix.isUnit_iff_isUnit_det _).mp (isSp_ratCast_real hγ).isUnit
  have h2 := congrFun h ((qr γ)⁻¹ *ᵥ x0)
  simp only [mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, one_mulVec, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply] at h2
  rcases mul_eq_zero.mp h2 with h1 | h1
  · exact P.c_ne h1
  · rw [h1, norm_zero] at hx0
    linarith

theorem theta_comp_ratSymplectic_periodic (hF : Facts g) (P : Pt g) {γ : Mat ℚ (g + g)} (hγ : IsSymplecticMatrix γ) (hd : Den d γ)
    (l : Fin (g + g) → ℤ) :
    tr (zr ((2 * d) • l)) (fun x => (P.c • thetaConstantWithChar (per (cx P.k))) (qr γ *ᵥ x)) =
      fun x => (P.c • thetaConstantWithChar (per (cx P.k))) (qr γ *ᵥ x) := by
  obtain ⟨hd0, M, hM⟩ := hd
  set u : Fin (g + g) → ℤ := M *ᵥ l with hu
  set L : Fin (g + g) → ℤ := 2 • u with hL
  have hL' : qr γ *ᵥ zr ((2 * d) • l) = zr L := by
    funext i
    have e : zr L i = 2 * ((M *ᵥ l) i : ℝ) := by
      simp only [zr, hL, hu, Pi.smul_apply]
      rw [nsmul_eq_mul]
      push_cast
      ring
    rw [e]
    simp only [mulVec, dotProduct, qr, zr, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
      nsmul_eq_mul]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← entry_mul_denominator_eq_intCast hM i j]
    ring
  have hsign : (-1 : ℂ) ^ (fs L ⬝ᵥ sn L) = 1 := by
    apply Even.neg_one_zpow
    have e : fs L ⬝ᵥ sn L = 4 * (fs u ⬝ᵥ sn u) := by
      simp only [hL, fs, sn, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [e]
    exact even_iff_two_dvd.mpr ⟨2 * (fs u ⬝ᵥ sn u), by ring⟩
  have hper := hF.per _ (siegel_period_of_isSp P.sp) L
  rw [hsign, one_smul] at hper
  funext x
  have h3 := congrFun hper (qr γ *ᵥ x)
  simp only [tr] at h3 ⊢
  rw [← hL', symplecticForm_mulVec_of_isSp (isSp_ratCast_real hγ)] at h3
  rw [mulVec_add]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← h3]
  ring

theorem small_theta_mulVec_ratVector (P : Pt g) {γ : Mat ℚ (g + g)} (hd : Den d γ) {K : ℕ} (hK : K ≠ 0) (v) :
    IsSmallAlgebraicInteger P.H ((P.c • thetaConstantWithChar (per (cx P.k))) (qr γ *ᵥ rr K v)) := by
  obtain ⟨hd0, M, hM⟩ := hd
  rw [ratMatrix_mulVec_ratVector hM hd0 hK v]
  exact P.size _ _ (mul_ne_zero hd0 hK)

theorem small_average_theta_ratVector (P : Pt g) {γ : Mat ℚ (g + g)} (hd : Den d γ) {m : ℕ} (hm : m ≠ 0)
    (s : Fin (g + g) → ℤ) {N : ℕ} (hN : N ≠ 0) (v : Fin (g + g) → ℤ) :
    IsSmallAlgebraicInteger (m ^ (g + g) * P.H)
      (avg m (rr m s) (fun x => (P.c • thetaConstantWithChar (per (cx P.k))) (qr γ *ᵥ x)) (rr N v)) := by
  unfold avg
  rw [Finset.sum_apply]
  have hs := IsSmallAlgebraicInteger.sum (Finset.univ : Finset (Fin (g + g) → Fin m)) (H := fun _ => 1 * (1 * (1 * P.H)))
    (x := fun l => ((-1 : ℂ) ^ (fs (fun i => ((l i : ℕ) : ℤ)) ⬝ᵥ sn fun i => ((l i : ℕ) : ℤ)) •
      tr (fun i => ((l i : ℕ) : ℝ)) (tr (rr m s)
        (fun x => (P.c • thetaConstantWithChar (per (cx P.k))) (qr γ *ᵥ x)))) (rr N v)) (fun l _ => by
      simp only [Pi.smul_apply, smul_eq_mul, tr]
      refine (small_neg_one_zpow _).mul ?_
      rw [natCast_vector_eq_ratVector_one l, ratVector_add_ratVector hN one_ne_zero, ratVector_add_ratVector (mul_ne_zero hN one_ne_zero) hm]
      obtain ⟨q1, e1⟩ := exists_rat_half_symplecticForm_ratVector (K := 1) (K' := N) (fun i => ((l i : ℕ) : ℤ)) v
      obtain ⟨q2, e2⟩ := exists_rat_half_symplecticForm_ratVector (K := m) (K' := N * 1) s
        (1 • v + N • fun i => ((l i : ℕ) : ℤ))
      rw [e1, e2]
      exact (sm_ee q1).mul ((sm_ee q2).mul (small_theta_mulVec_ratVector P hd (mul_ne_zero (mul_ne_zero hN
        one_ne_zero) hm) _)))
  refine hs.mono (le_of_eq ?_)
  simp [Finset.card_univ]

theorem conj_theta_comp_ratMatrix_pair (P : Pt g) {σ : ℂ ≃ₐ[P.K] ℂ} {γ γ' : Mat ℚ (g + g)} (hd : Den d γ)
    (hd' : Den d γ') {K : ℕ} (hK : K ≠ 0) {U0 U' : Mat ℤ (g + g)} {χ : ℤ}
    (hc : Conj σ.toRingEquiv (d * K) (P.c • thetaConstantWithChar (per (cx P.k))) (P.c • thetaConstantWithChar (per (cx P.k))) U0 χ)
    (h : γ' * zq U' = zq U0 * γ)
    (hU' : ∀ i j, 2 * (K : ℤ) ^ 2 ∣ (U'ᵀ * StandardAlternatingMatrix₂ ℤ g * U' - χ • StandardAlternatingMatrix₂ ℤ g) i j) :
    Conj σ.toRingEquiv K (fun x => (P.c • thetaConstantWithChar (per (cx P.k))) (qr γ *ᵥ x))
      (fun x => (P.c • thetaConstantWithChar (per (cx P.k))) (qr γ' *ᵥ x)) U' χ := by
  obtain ⟨hd0, M, hM⟩ := hd
  obtain ⟨-, M', hM'⟩ := hd'
  have ez : ∀ T : Mat ℤ (g + g), zq T = T.map (Int.castRingHom ℚ) := fun T => rfl
  have hMM : M' * U' = U0 * M := by
    apply Matrix.map_injective (f := (Int.castRingHom ℚ)) Int.cast_injective
    have e : zq M' * zq U' = zq U0 * zq M := by
      rw [hM', hM, smul_mul_assoc, h, mul_smul_comm]
    simpa only [ez, Matrix.map_mul] using e
  refine ⟨fun v => ?_, (hc.of_dvd (mul_ne_zero hd0 hK) (dvd_mul_left K d)).2.1, fun i j => ?_⟩
  · simp only []
    rw [ratMatrix_mulVec_ratVector hM hd0 hK, ratMatrix_mulVec_ratVector hM' hd0 hK, mulVec_mulVec, hMM, ← mulVec_mulVec]
    exact hc.1 _
  · exact_mod_cast hU' i j

theorem Pt.exists_conj (hF : Facts g) (P : Pt g) {j : ℕ} {W : Submodule ℚ (Ten ℚ J (g + g))}
    (hW : AllFix P.X j W) {γ : Mat ℚ (g + g)} (hγ : IsSymplecticMatrix γ) (hd : Den d γ) : ∃ a : ℂ, a ≠ 0 ∧
    (∀ (N : ℕ) m, N ≠ 0 → IsSmallAlgebraicInteger ((2 * d) ^ (g + g) * P.H) (a * thetaConstantWithChar (per (cx (P.k * qr γ))) (rr N m))) ∧
    ∀ (σ : ℂ ≃ₐ[P.K] ℂ) (N : ℕ), N ≠ 0 → ∃ (γ' : Mat ℚ (g + g)) (U : Mat ℤ (g + g)) (χ : ℤ) (G : _),
      IsSymplecticMatrix γ' ∧ SignSec (per (cx (P.k * qr γ'))) G ∧ (∀ x, ‖G x‖ ≤ (2 * d) ^ (g + g) * P.H) ∧
      Conj σ.toRingEquiv N (a • thetaConstantWithChar (per (cx (P.k * qr γ)))) G U χ ∧
      ∀ w ∈ W, ∀ ψ : Ten ℤ J (g + g), (ev w γ = fun i => (ψ i : ℚ)) → ∃ ψ' : Ten ℤ J (g + g),
        (ev w γ' = fun i => (ψ' i : ℚ)) ∧ ∀ i, (N : ℤ) ∣ ev ψ' U i - χ ^ j * ψ i := by
  classical
  have hd0 : d ≠ 0 := hd.1
  have hΩ := siegel_period_of_isSp P.sp
  have hsy : IsSec (per (cx P.k)) (P.c • thetaConstantWithChar (per (cx P.k))) := isSec_smul₂ (hF.sec _ hΩ) P.c
  have hsp := isSp_ratCast_real hγ
  have hsec : IsSec (per (cx (P.k * qr γ))) fun x => (P.c • thetaConstantWithChar (per (cx P.k))) (qr γ *ᵥ x) :=
    hF.act P.k (qr γ) _ P.sp hsp hsy
  have hm : Even (2 * d) := even_two_mul d
  have hm0 : 2 * d ≠ 0 := by omega
  obtain ⟨s, a, ha0, ha⟩ := exists_avg_eq hF (siegel_period_of_isSp (P.sp.mul hsp)) hm hm0 hsec
    (theta_comp_ratSymplectic_periodic hF P hγ hd) (theta_comp_ratSymplectic_ne_zero hF P hγ)
  refine ⟨a, ha0, fun N m hN => ?_, fun σ N hN => ?_⟩
  · have h1 := small_average_theta_ratVector P hd hm0 s hN m
    rw [ha] at h1
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    push_cast at h1
    exact h1
  · set N' := N * d ^ (2 * Fintype.card J + 1) with hN'
    have hN'0 : N' ≠ 0 := mul_ne_zero hN (pow_ne_zero _ hd0)
    set K := 2 * d * N' with hK
    have hK0 : K ≠ 0 := mul_ne_zero hm0 hN'0
    have hL0 : d * K ≠ 0 := mul_ne_zero hd0 hK0
    obtain ⟨U0, χ, hc, -, hU0r, hχ⟩ := P.law σ (d * K) hL0
    have hcop : IsCoprime U0.det (d : ℤ) :=
      (hc.coprime hL0).2.of_isCoprime_of_dvd_right ⟨2 * K, by push_cast; ring⟩
    obtain ⟨γ', U', hγ', hd', hγγ, hU'⟩ := exists_conj_basis (M := 2 * (K : ℤ) ^ 2) hγ hd hcop
      (fun i j => by
        have e : ((d : ℤ) ^ 2 * (2 * (K : ℤ) ^ 2)) = 2 * ((d * K : ℕ) : ℤ) ^ 2 := by
          push_cast
          ring
        rw [e]
        exact hc.2.2 i j)
    have hcK := conj_theta_comp_ratMatrix_pair P hd hd' hK0 hc hγγ hU'
    have hsp' := isSp_ratCast_real hγ'
    have hsec' : IsSec (per (cx (P.k * qr γ'))) fun x => (P.c • thetaConstantWithChar (per (cx P.k))) (qr γ' *ᵥ x) :=
      hF.act P.k (qr γ') _ P.sp hsp' hsy
    obtain ⟨G, hG, hGb, hGc⟩ := avg_conj hF (siegel_period_of_isSp (P.sp.mul hsp')) hm hm0 hN'0 hsec'
      (theta_comp_ratSymplectic_periodic hF P hγ' hd') (M := P.H) (fun x => by
        simpa only [Pi.smul_apply, smul_eq_mul] using norm_mul_theta_le P (qr γ' *ᵥ x))
      hcK s
    rw [ha] at hGc
    refine ⟨γ', U', χ, G, hγ', hG, fun x => ?_, hGc.of_dvd hN'0 (dvd_mul_right N _),
      fun w hw ψ hψ => ?_⟩
    · have h1 := hGb x
      push_cast at h1
      exact h1
    obtain ⟨-, Mi, hMi⟩ := Den.inv hd hγ
    have hu : IsUnit γ.det := (Matrix.isUnit_iff_isUnit_det _).mp hγ.isUnit
    have hw' : ∀ i, ((ev ψ Mi i : ℤ) : ℚ) = (d : ℚ) ^ Fintype.card J * w i := by
      intro i
      have e1 := congrFun (ev_map (Int.castRingHom ℚ) ψ Mi) i
      have e2 : Mi.map (Int.castRingHom ℚ) = (d : ℚ) • γ⁻¹ := hMi
      simp only [e2, eq_intCast] at e1
      rw [e1, ← hψ, ev_mul, mul_smul_comm, Matrix.mul_nonsing_inv _ hu, ev_smul_right, ev_one]
      simp
    have hcop' : IsCoprime U'.det (d : ℤ) :=
      (hcK.coprime hK0).2.of_isCoprime_of_dvd_right ⟨2 * (2 * N'), by push_cast [hK]; ring⟩
    refine exists_conj_form hd hd' hcop' hγγ hw' hψ (u := χ ^ j) (N := N) (fun i => ?_)
    have hmem : (fun i => ((ev ψ Mi i : ℤ) : ℚ)) ∈ W := by
      have e : (fun i => ((ev ψ Mi i : ℤ) : ℚ)) = ((d : ℚ) ^ Fintype.card J) • w :=
        funext fun i => by simp [hw']
      rw [e]
      exact W.smul_mem _ hw
    have hfix := hW σ (ev ψ Mi) hmem (d * K) hL0
    unfold FixMod at hfix
    rw [← hU0r, ← hχ] at hfix
    have e3 := congrFun (ev_map (Int.castRingHom (ZMod (d * K))) (ev ψ Mi) U0) i
    have e4 := congrFun hfix i
    simp only [eq_intCast, Int.coe_castRingHom] at e3
    have hz : (((ev (ev ψ Mi) U0 i - χ ^ j * ev ψ Mi i : ℤ)) : ZMod (d * K)) = 0 := by
      push_cast
      rw [e3, e4]
      simp
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
    refine Dvd.dvd.trans ⟨2 * (d : ℤ) ^ 3, ?_⟩ hz
    push_cast [hK, hN']
    ring

end MumfordTateTateForms
