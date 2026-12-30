import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.LowFiltrations.DescentStep


open Filter Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open PeriodBoundJetGap.Gap (WOn)
set_option maxHeartbeats 1600000 in
theorem lowPointNearlyNearest_of_oneLevelLaws (hK : OneLevelLawsStatement) : LowPointNearlyNearest := fun {A} dg => by
  obtain ⟨C, kt⟩ := hK dg
  refine ⟨25 * C + 400, fun 𝒬 I H R B δ N k _ _ z P B1 BN N3 H1 δ0 δB hQ hz lP nP => ?_⟩
  generalize hD : 25 * C + 400 = D at *
  have D4 : (400 : ℝ) ≤ D := by exact_mod_cast (show 400 ≤ D by omega)
  have n3 : (3 : ℝ) ≤ N := by exact_mod_cast N3
  have NR : (N : ℝ) ≤ R := by nlinarith
  have R3 : 3 ≤ R := by linarith
  have R1 : 1 ≤ R := by linarith
  have up : ∀ i j, i ≤ j → R ^ i * H ≤ R ^ j * H := fun i j l => by gcongr
  have ge : ∀ i, H ≤ R ^ i * H := fun i => le_mul_of_one_le_left (by linarith) (one_le_pow₀ R1)
  have h0 : (0 : ℝ) < 𝒬.card := by linarith [ge (D * N)]
  obtain ⟨q₀, ne⟩ := Finset.card_pos.1 (Nat.cast_pos.1 h0)
  have S2 : 2 ≤ R ^ 5 := by linarith [le_self_pow₀ R1 (show 5 ≠ 0 by norm_num)]
  set Ψ := fun u => MeanOverPrimesAndTests 𝒬 fun q i => dist (A.reduceFiltration q u) (z q i) ^ 2
  obtain ⟨β, hβ⟩ : ∃ β, B ^ 2 = β * N := ⟨B ^ 2 / N, by field_simp⟩
  have β0 : 0 < β := by by_contra! x; nlinarith
  have p : ∀ u, 0 ≤ Ψ u := fun u => (ex_const (k := k) h0 0).ge.trans (ex_mono fun _ _ _ => sq_nonneg _)
  have P4 : Ψ P ≤ 4 * B ^ 2 := (ex_mono fun q a i => by
    have := dist_triangle_right (A.reduceFiltration q P) (z q i) 0
    have e : dist (A.reduceFiltration q P) 0 = _ := (mean_reduction_and_norm_reduction q P).2
    have : dist (z q i) 0 ≤ B := hz q a i
    nlinarith [dist_nonneg (x := A.reduceFiltration q P) (y := z q i)]).trans_eq (ex_const h0 _)
  have tiny : (1 + 1 / (1 / N)) * R⁻¹ ^ 2 ≤ 2 * β ∧ R⁻¹ ^ 2 ≤ β := by
    have : N * R⁻¹ ^ 2 ≤ β := by
      rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul NR NR (by linarith) (by linarith), one_le_pow₀ (n := 2) B1]
    rw [one_div_one_div]; constructor <;> nlinarith [sq_nonneg R⁻¹]
  have pert : ∀ (a d e : Nat.Primes → k → ℝ) (c : ℝ), (∀ q ∈ 𝒬, ∀ i, 0 ≤ a q i ∧ a q i ≤ d q i + e q i) → MeanOverPrimesAndTests 𝒬 (fun q i => e q i ^ 2) ≤ 4 * R⁻¹ ^ 2 →
      MeanOverPrimesAndTests 𝒬 (fun q i => d q i ^ 2) ≤ c → c ≤ 30 * B ^ 2 → MeanOverPrimesAndTests 𝒬 (fun q i => a q i ^ 2) ≤ c + 38 * β := fun a d e c h₁ h₂ h₃ h₄ => by
    refine (ex_mono fun q x i => sq_tri (l := 1 / N) (by positivity) (h₁ q x i).1 (h₁ q x i).2).trans ?_
    rw [ex_add, ex_mul, ex_mul]
    have a₁ := mul_le_mul_of_nonneg_left h₂ (show (0 : ℝ) ≤ 1 + 1 / (1 / N) by positivity)
    have a₂ := mul_le_mul_of_nonneg_left h₃ (show (0 : ℝ) ≤ 1 + 1 / N by positivity)
    have : 1 / N * c ≤ 30 * β := by rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]; linarith
    linarith [tiny.1]
  obtain ⟨n, nN, u, ⟨lo, w⟩, uP, mn⟩ := near_min (fun n u => Lo dg I (R ^ (D * n) * H) (R ^ 5) u ∧ u.Within (R + n)) Ψ p
    ⟨kt.lo_mono _ _ _ _ _ _ _ le_rfl (ge _) (le_self_pow₀ R1 (by norm_num)) lP, by simpa using lP.2.1⟩ (N := N) (e := 5 * β) (by positivity) (by nlinarith)
  have Dn : D * (n + 1) ≤ D * N := Nat.mul_le_mul_left D nN
  have Dn' := mul_add_one D n
  have B2 := sq_nonneg B
  have nR : (n : ℝ) ≤ R := le_trans (by exact_mod_cast nN.le) NR
  have fin : ∀ y h S c, Lo dg I h S y → h ≤ R ^ (D * (n + 1)) * H → y.Within (R + n) → Ψ y ≤ c → c ≤ 30 * B ^ 2 → Ψ u ≤ c + 43 * β := by
    intro y h S c a b wy e e'
    let r : ℝ≥0 := ⟨R + n, by positivity⟩
    have hr : (r : ℝ) = R + n := rfl
    obtain ⟨y', c₁, c₂, c₃, -⟩ := kt.lo_norm _ _ _ r _ (by rw [← NNReal.coe_le_coe, hr]; push_cast; linarith [n.cast_nonneg (α := ℝ)]) a
    rw [clip_eq_self_of_within (R := r) wy] at c₃
    rw [hr] at c₁ c₂ c₃
    have := mn y' ⟨kt.lo_mono _ _ _ _ _ _ _ le_rfl b ((pow_le_pow_left₀ (by positivity) (show R + n ≤ 2 * R by linarith) 3).trans (by
      linarith only [mul_le_mul_of_nonneg_left (show 8 ≤ R ^ 2 by nlinarith only [R3]) (show 0 ≤ R ^ 3 by positivity)])) c₁, by simpa [add_assoc] using c₂⟩
    have := pert (fun q i => dist (A.reduceFiltration q y') (z q i)) _ (fun _ _ => R⁻¹) c (fun q _ i => ⟨dist_nonneg, (dist_triangle _ (A.reduceFiltration q y) _).trans
      ((add_comm _ _).trans_le (add_le_add le_rfl ((lipschitz_dist_reduction_le _ _ _).trans (c₃.trans (inv_anti₀ (by linarith) (by simp))))))⟩) ((ex_const h0 _).trans_le (by linarith [sq_nonneg R⁻¹])) e e'
    linarith
  have mk : ∀ f : Nat.Primes → ℝ, HasTotalWeightAtMost ((R ^ 5) ^ (5 * C) * (R ^ (D * n) * H)) f → (∀ q, 0 ≤ f q) → MeanOverPrimesAndTests 𝒬 (fun q (_ : k) => f q) ≤ R⁻¹ ^ 2 := fun f a b => by
    refine ex_mk h0 a b ?_
    rw [inv_pow, le_inv_mul_iff₀ (by positivity)]
    refine le_trans ?_ ((up (25 * C + D * n + 3) _ (by omega)).trans hQ)
    rw [show R ^ (25 * C + D * n + 3) * H = R ^ 2 * (R * ((R ^ 5) ^ (5 * C) * (R ^ (D * n) * H))) by ring]
    gcongr; linarith
  have nu : nrm u ≤ 3 * B := by
    by_contra! l
    have := (ex_const (k := k) h0 ((nrm u - B) ^ 2)).ge.trans (ex_mono (g := fun q i => dist (A.reduceFiltration q u) (z q i) ^ 2) fun q a i => by
      have := dist_triangle (A.reduceFiltration q u) (z q i) 0
      have e : dist (A.reduceFiltration q u) 0 = _ := (mean_reduction_and_norm_reduction q u).2
      have : dist (z q i) 0 ≤ B := hz q a i
      exact pow_le_pow_left₀ (by linarith) (by linarith) 2)
    nlinarith only [this.trans (uP.trans P4), l, B1]
  have βB : 3 * β ≤ B ^ 2 := by nlinarith only [hβ, β0, n3]
  refine ⟨u, kt.lo_mono _ _ _ _ _ _ _ le_rfl (up _ _ (by omega)) (pow_le_pow_right₀ R1 (by omega)) lo, nu, ?_, fun m hm => ?_⟩
  · have s1 : 1 ≤ √(N : ℝ) := Real.one_le_sqrt.2 (by linarith)
    obtain ⟨τ, hτ⟩ : ∃ τ, τ = (√(N : ℝ))⁻¹ := ⟨_, rfl⟩
    have τ0 : 0 < τ := by rw [hτ]; positivity
    have τ1 : τ ≤ 1 := hτ ▸ inv_le_one_of_one_le₀ s1
    have τβ : β = B ^ 2 * τ ^ 2 := by rw [hτ, inv_pow, Real.sq_sqrt (by linarith), hβ]; field_simp
    have lP' := kt.lo_mono _ _ _ _ _ _ _ le_rfl (ge (D * n)) (le_self_pow₀ R1 (show 5 ≠ 0 by norm_num)) lP
    have le : (R ^ 5) ^ C * (R ^ (D * n) * H) ≤ (R ^ 5) ^ (5 * C) * (R ^ (D * n) * H) := by gcongr; exacts [by linarith, by omega]
    obtain ⟨b₁, b₂, -⟩ := kt.lo_box _ _ _ _ _ S2 (H1.trans (ge _)) (kt.lo_smul _ _ _ (1 - τ).toNNReal _ S2 (by simp [τ0.le]) lo)
      (kt.lo_smul _ _ _ τ.toNNReal _ S2 (by simp [τ1]) lP')
    have b₃ := mk _ (fun Q => ((kt.lo_box _ _ _ _ _ S2 (H1.trans (ge _)) lo lP').2.2 Q).trans le) fun q =>
      sub_nonneg.2 (pow_le_pow_left₀ dist_nonneg (lipschitz_dist_reduction_le _ _ _) 2)
    have dP : dist u P ^ 2 ≤ 16 * B ^ 2 := by
      have := dist_triangle_right u P 0
      change _ ≤ nrm u + nrm P at this
      exact (pow_le_pow_left₀ dist_nonneg (show _ ≤ 4 * B by linarith) 2).trans_eq (by ring)
    have g : MeanOverPrimesAndTests 𝒬 (fun q i => dist (z q i) (Hadamard.geo (A.reduceFiltration q u) (A.reduceFiltration q P) τ) ^ 2) ≤
        (1 - τ) * Ψ u + τ * Ψ P + τ * (1 - τ) * (R⁻¹ ^ 2 - dist u P ^ 2) := by
      refine (ex_mono (g := fun q i => (1 - τ) * dist (A.reduceFiltration q u) (z q i) ^ 2 + τ * dist (A.reduceFiltration q P) (z q i) ^ 2 +
        τ * (1 - τ) * (dist u P ^ 2 - dist (A.reduceFiltration q u) (A.reduceFiltration q P) ^ 2 + -dist u P ^ 2)) fun q _ i => ?_).trans ?_
      · have := Hadamard.dist_geodesic_sq_le (A.reduceFiltration q u) (A.reduceFiltration q P) (z q i) ⟨τ0.le, τ1⟩
        rw [dist_comm _ (A.reduceFiltration q u), dist_comm _ (A.reduceFiltration q P)] at this
        linarith only [this]
      · rw [ex_add, ex_add, ex_mul, ex_mul, ex_mul, ex_add, ex_const h0]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg τ0.le (by linarith)))
    have sm : ∀ q (c : ℝ≥0) x, A.reduceFiltration q (c • x) = c • A.reduceFiltration q x := fun q c x => Fil.mapVal_smul _ _ _ c x
    have t01 : 0 ≤ τ * (1 - τ) ∧ τ * (1 - τ) ≤ 1 := ⟨mul_nonneg τ0.le (by linarith), by nlinarith only [τ1, sq_nonneg τ]⟩
    have g' : (1 - τ) * Ψ u + τ * Ψ P + τ * (1 - τ) * (R⁻¹ ^ 2 - dist u P ^ 2) ≤ 5 * B ^ 2 := by
      linarith only [mul_le_mul t01.2 tiny.2 (sq_nonneg _) zero_le_one, mul_nonneg t01.1 (sq_nonneg (dist u P)), βB, β0, P4,
        mul_le_mul_of_nonneg_left uP (sub_nonneg.2 τ1)]
    have := fin _ _ _ _ b₁ (by rw [← pow_mul, ← mul_assoc, ← pow_add]; exact up _ _ (by omega))
      (within_geo (by simp [τ0.le, τ1]) w (lP.2.1.mono (by simp))) (pert _ _ _ _ (fun q _ i => ⟨dist_nonneg, by
        rw [geo_eq_box _ _ ⟨τ0.le, τ1⟩, sm, sm, add_comm]; exact dist_triangle_right _ _ _⟩)
        ((mk _ (fun Q => (b₂ Q).trans le) fun _ => sq_nonneg _).trans (by linarith [sq_nonneg R⁻¹])) g (by linarith)) (by linarith)
    rw [div_eq_mul_inv, ← hτ]
    refine le_of_mul_le_mul_left ?_ τ0
    change τ * (_ + Ψ u) ≤ τ * (Ψ P + _)
    have a₁ := mul_le_mul t01.2 tiny.2 (sq_nonneg _) zero_le_one
    have a₂ := mul_le_mul_of_nonneg_left dP (sq_nonneg τ)
    have a₃ := congrArg ((D : ℝ) * ·) τβ
    linarith only [mul_le_mul_of_nonneg_left D4 β0.le, a₁, a₂, a₃, this, τβ, β0]
  obtain ⟨y, η, f₁, f₂, f₃, c₁, c₂, c₃, c₄, c₅, c₆, c₇⟩ := move kt m ne S2 H1 (ge _) lo w
  choose! a d a0 ea ad dd using c₇
  obtain ⟨l, hl⟩ : ∃ l, l * B = δ + B / N := ⟨(δ + B / N) / B, by field_simp⟩
  have BN0 : 0 < B / N := by positivity
  have l0 : 0 < l := by by_contra! x; nlinarith only [x, hl, BN0, δ0, B1]
  have lB : l * B ^ 2 = B * δ + β := by rw [pow_two, ← mul_assoc, hl]; field_simp; linarith
  have lδ : 1 / l * δ ^ 2 ≤ B * δ := by rw [one_div_mul_eq_div, div_le_iff₀ l0, mul_right_comm, mul_comm B, hl]; nlinarith only [BN0, δ0]
  have Bδ : 0 ≤ B * δ ∧ B * δ ≤ B ^ 2 ∧ δ ^ 2 ≤ B * δ := ⟨by positivity, by nlinarith only [δB, B1], by nlinarith only [δB, δ0]⟩
  have g : MeanOverPrimesAndTests 𝒬 (fun q i => d q (z q i) ^ 2) ≤ Ψ u + 3 * (B * δ) + 3 * β - m.d u ^ 2 / 4 := by
    refine (ex_mono (g := fun q i => (1 + l / 2) * dist (A.reduceFiltration q u) (z q i) ^ 2 + (1 + 1 / l) / 2 * m.d (z q i) ^ 2 + (f₃ q + -(m.d u ^ 2 / 4)))
      fun q x i => ?_).trans ?_
    · linarith [dd q x (z q i), sq_tri l0 (add_nonneg (dist_nonneg (x := A.reduceFiltration q u) (y := z q i)) (show 0 ≤ m.d (z q i) from dist_nonneg)) le_rfl]
    · rw [ex_add, ex_add, ex_mul, ex_mul, ex_add, ex_const h0]
      have := mul_le_mul_of_nonneg_left hm (show 0 ≤ (1 + 1 / l) / 2 by positivity)
      change _ * Ψ u + _ + _ ≤ _
      linarith only [mk _ c₅ c₆, tiny.2, mul_le_mul_of_nonneg_left (uP.trans P4) l0.le, this, lB, lδ, Bδ.2.2]
  have m0 := sq_nonneg (m.d u)
  have g₁ := pert (fun q i => a q (z q i)) _ (fun q _ => f₁ q + f₂ q) _ (fun q x i => ⟨a0 q x _, (ad q x _).trans_eq (add_assoc _ _ _)⟩)
    ((ex_mono (g := fun q _ => 2 * f₁ q ^ 2 + 2 * f₂ q ^ 2) fun q _ _ => by linarith only [sq_nonneg (f₁ q - f₂ q), add_sq (f₁ q) (f₂ q), sub_sq (f₁ q) (f₂ q)]).trans (by
      rw [ex_add, ex_mul, ex_mul]; linarith [mk _ c₃ fun _ => sq_nonneg _, mk _ c₄ fun _ => sq_nonneg _])) g (by linarith)
  set M := (R ^ 5) ^ (5 * C) * (R ^ (D * n) * H) with hM
  have M0 : 0 < M := by positivity
  obtain ⟨s, -, hs⟩ := Finset.exists_le_of_sum_le (f := fun s => Ψ (y s) + β / M * η s) (g := fun _ => Ψ u + 3 * (B * δ) + 42 * β - m.d u ^ 2 / 4)
    Finset.univ_nonempty (by
      have e : ∑ s, Ψ (y s) ≤ (m.n + 1) * MeanOverPrimesAndTests 𝒬 fun q i => a q (z q i) ^ 2 :=
        (ex_sum _).ge.trans ((ex_mono fun q x i => ((ea q x _).trans (mul_comm _ _)).le).trans_eq (ex_mul _))
      have e' := mul_le_mul_of_nonneg_left c₁ (show 0 ≤ β / M by positivity)
      rw [← mul_assoc, div_mul_cancel₀ _ M0.ne'] at e'
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      linarith only [e, e', mul_le_mul_of_nonneg_left g₁ (show (0 : ℝ) ≤ m.n + 1 by positivity)])
  have η0 := mul_nonneg (show 0 ≤ β / M by positivity) (c₂ s).1
  have := fin _ _ _ _ (c₂ s).2.1 ?_ (c₂ s).2.2 ((le_add_of_nonneg_right η0).trans hs) (by linarith)
  · rw [hβ, mul_div_cancel_right₀ _ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left D4 β0.le, mul_le_mul_of_nonneg_left D4 Bδ.1, this, β0, Bδ.1]
  have : β / M * η s ≤ β * R ^ 4 := by
    have : 27 * N ≤ R ^ 4 := by linarith only [mul_le_mul (pow_le_pow_left₀ (by norm_num) R3 3) NR (by linarith) (by positivity)]
    linarith [p (y s), mul_le_mul_of_nonneg_left this β0.le, Bδ.2.1]
  rw [div_mul_eq_mul_div, mul_div_assoc, mul_le_mul_iff_right₀ β0, div_le_iff₀ M0] at this
  refine this.trans (le_trans (le_of_eq ?_) (up (25 * C + D * n + 4) _ (by omega)))
  rw [hM]; ring

end JetModuleSystems.U
