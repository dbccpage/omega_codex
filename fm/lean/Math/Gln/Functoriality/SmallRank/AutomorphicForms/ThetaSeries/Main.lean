import Gln.Functoriality.SmallRank.AutomorphicForms.ThetaSeries.LocalBounds
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.AdelicThetaCover
open AdelicSymplecticBasics GlobalWeilRepresentation
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {C : SemilocalMetaplecticCovers ψ n} {M : Mps ψ n}
variable (ΦR : C.S) {Φ : ∀ v : Pf F S0, SchwartzBruhatSpace n v.1}
variable (F S0 n) in
theorem exists_adelicHeight_le_htA_pow [NeZero n] : ∃ c, 0 ≤ c ∧ ∀ g : GA F S0 n, AdelicIwasawaHeight g ≤ c * htA g ^ n := by
  obtain ⟨c, h0, hc⟩ := exists_realHeight_le_mnorm_pow n
  refine ⟨∏ _w : InfinitePlace F, c, Finset.prod_nonneg fun _ _ => h0, fun g => ?_⟩
  obtain ⟨T, hT⟩ := ae_T ((eventually_localHeight_eq_one g.2).and (eventually_norm_symplectic_eq_one g.2))
  rw [adelicHeight_eq_prod_local, htA, fp_eqR T fun v hv => (hT v hv).1, fp_eqR T fun v hv => (hT v hv).2, mul_pow, mul_pow,
    ← mul_assoc, ← mul_assoc, ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  have h1 : ∀ w, 0 ≤ c * matrixEntrySupNorm (g.1.1 w).val ^ n := fun w => mul_nonneg h0 (pow_nonneg (mnorm_nonneg' _) _)
  exact mul_le_mul (mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => (realHeight_pos _).le) fun _ _ => hc _)
    (Finset.prod_le_prod₀ (fun _ _ => (localHeight_pos₂ _).le) fun _ _ => localHeight_le_mnorm_pow _)
    (Finset.prod_nonneg fun _ _ => (localHeight_pos₂ _).le) (Finset.prod_nonneg fun w _ => h1 w))
    (Finset.prod_le_prod₀ (fun _ _ => (localHeight_pos₂ _).le) fun _ _ => localHeight_le_mnorm_pow _)
    (Finset.prod_nonneg fun _ _ => (localHeight_pos₂ _).le) (mul_nonneg (Finset.prod_nonneg fun w _ => h1 w)
      (Finset.prod_nonneg fun _ _ => pow_nonneg (mnorm_nonneg' _) _))
theorem symplecticRealHeight_nonneg (g : GA F S0 n) : 0 ≤ hR g := Finset.prod_nonneg fun _ _ => mnorm_nonneg' _
theorem sum_bd [NeZero n] (hΦ : IsPureSchwartzTensor Φ) : ∃ B : ℝ, ∃ r : ℕ, 0 ≤ B ∧ ∀ x, ∀ s : Finset (Fin n → F),
    ∑ y ∈ s, ‖ωH C M ΦR Φ x y‖ ≤ B * (1 + htA (prH C M x)) ^ r := by
  obtain ⟨k, c, c0, hc⟩ := exists_summable_uD F n
  obtain ⟨B, B0, hB⟩ := term_bd (M := M) ΦR hΦ k
  obtain ⟨e, e0, he⟩ := exists_adelicHeight_le_htA_pow F S0 n
  refine ⟨B * (1 + e) * B ^ k * c, n + k, by positivity, fun x s => ?_⟩
  obtain ⟨D, d0, d1, d2⟩ := hB (prH C M x)
  refine (Finset.sum_le_sum fun r _ => d2 x r rfl rfl).trans ?_
  set g := prH C M x
  have h1 := adelicHeight_pos g
  have h2 := symplecticRealHeight_nonneg g
  have h3 := htA_pos g
  have h4 : AdelicIwasawaHeight g ^ (1 / 2 : ℝ) ≤ (1 + e) * (1 + htA g) ^ n := by
    have a1 : 1 ≤ (1 + htA g) ^ n := one_le_pow₀ (by linarith)
    have a2 : htA g ^ n ≤ (1 + htA g) ^ n := by gcongr; linarith
    have a3 : AdelicIwasawaHeight g ^ (1 / 2 : ℝ) ≤ 1 + AdelicIwasawaHeight g := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by linarith)]; nlinarith
    nlinarith [he g, mul_le_mul_of_nonneg_left a2 e0]
  have h5 : hR g ^ k * (D : ℝ) ^ k ≤ B ^ k * (1 + htA g) ^ k := by
    rw [← mul_pow, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ k
    calc _ ≤ hR g * (B * hF g) := by gcongr
      _ = B * htA g := by rw [ht_eq]; ring
      _ ≤ _ := by gcongr; linarith
  rw [← Finset.mul_sum, mul_assoc (B * _)]
  calc _ ≤ B * ((1 + e) * (1 + htA g) ^ n) * (B ^ k * (1 + htA g) ^ k) * c := by
        gcongr
        · exact Finset.sum_nonneg fun r _ => zero_le_uD _ _ _
        · exact ((hc D d0).1.sum_le_tsum s fun r _ => zero_le_uD _ _ _).trans (hc D d0).2
    _ = _ := by ring
theorem ωH_cont (x : AdelicMetaplecticGroup C M) (r) : Continuous fun y => ωH C M ΦR Φ (x * ((y, 1), 1)) r := by
  simp only [ωH, ωR, Prod.fst_mul, Prod.snd_mul, mul_one]
  refine ((continuous_finsetProd _ fun w _ => ?_).mul continuous_const).mul continuous_const
  have h : Continuous fun y : ∀ w, (C.re w).G => (x.1.1 w * y w, ΦR.1 w) :=
    (continuous_const.mul (continuous_apply w)).prodMk continuous_const
  exact (ev_cont _).comp ((C.re w).ω_cont.comp h)
theorem ωH_level (hΦ : IsPureSchwartzTensor Φ) : ∃ (J0 : ∀ v : S0, Subgroup (C.fin v).K') (J : ∀ v, Subgroup (M v).K'),
    (∀ v, IsOpen (J0 v : Set (C.fin v).K')) ∧ (∀ v, IsOpen (J v : Set (M v).K')) ∧ (∀ᶠ v in cofinite, J v = ⊤) ∧
    ∀ k : AdelicMetaplecticGroup C M, k.1.1 = 1 → (∀ v, ∃ j ∈ J0 v, k.1.2 v = (C.fin v).s j) →
      (∀ v, ∃ j ∈ J v, k.2.1.2 v = (M v).s j) → ∀ x r, ωH C M ΦR Φ (x * k) r = ωH C M ΦR Φ x r := by
  refine ⟨fun v => weilStabilizer _ (ΦR.2 v), fun v => weilStabilizer _ (Φ v), fun v => isOpen_weilStabilizer _ _, fun v => isOpen_weilStabilizer _ _,
    ((ae_good ψ).and hΦ).mono fun v h => weilStabilizer_eq_top _ h.1 h.2, fun k h1 h2 h3 x r => ?_⟩
  have e1 : (x * k).1.1 = x.1.1 := by rw [Prod.fst_mul, Prod.fst_mul, h1, mul_one]
  have e2 : ∀ v, (C.fin v).ω ((x * k).1.2 v) (ΦR.2 v) = (C.fin v).ω (x.1.2 v) (ΦR.2 v) := fun v => by
    obtain ⟨j, hj, e⟩ := h2 v
    rw [show (x * k).1.2 v = x.1.2 v * k.1.2 v from rfl, e, map_mul, Module.End.mul_apply,
      show (C.fin v).ω ((C.fin v).s j) _ = _ from hj]
  have e3 : ∀ v, (M v).ω ((x * k).2.1.2 v) (Φ v) = (M v).ω (x.2.1.2 v) (Φ v) := fun v => by
    obtain ⟨j, hj, e⟩ := h3 v
    rw [show (x * k).2.1.2 v = x.2.1.2 v * k.2.1.2 v from rfl, e, map_mul, Module.End.mul_apply,
      show (M v).ω ((M v).s j) _ = _ from hj]
  simp only [ωH, ωR, e1, e2, e3]
theorem continuous_metaplecticProjection_mul_real (x : AdelicMetaplecticGroup C M) : Continuous fun y => prH C M (x * ((y, 1), 1)) := by
  simp only [prH, SemilocalMetaplecticCovers.pr, Prod.fst_mul, Prod.snd_mul, mul_one]
  exact ((continuous_pi fun w => (C.re w).cov.continuous.comp
    (continuous_const.mul (continuous_apply w))).prodMk continuous_const).prodMk continuous_const
theorem theta_cont [NeZero n] (hΦ : IsPureSchwartzTensor Φ) (x : AdelicMetaplecticGroup C M) :
    Continuous fun y => theta C M ΦR Φ (x * ((y, 1), 1)) := by
  obtain ⟨k, c, c0, hc⟩ := exists_summable_uD F n
  obtain ⟨B, B0, hB⟩ := term_bd (M := M) ΦR hΦ k
  obtain ⟨D, d0, -, d2⟩ := hB (prH C M x)
  let q : (∀ w, (C.re w).G) → ℝ := fun y => B * AdelicIwasawaHeight (prH C M (x * ((y, 1), 1))) ^ (1 / 2 : ℝ) *
    hR (prH C M (x * ((y, 1), 1))) ^ k * D ^ k
  have hR' : Continuous (hR : GA F S0 n → ℝ) :=
    continuous_finsetProd _ fun w _ => mnorm_cont.comp (by fun_prop)
  have hq : Continuous q := ((continuous_const.mul ((continuous_adelicHeight.comp (continuous_metaplecticProjection_mul_real x)).rpow_const
    fun _ => .inr (by norm_num))).mul ((hR'.comp (continuous_metaplecticProjection_mul_real x)).pow k)).mul continuous_const
  refine continuous_iff_continuousAt.2 fun y0 => ?_
  have hU : IsOpen {y | q y < q y0 + 1} := isOpen_lt hq continuous_const
  refine (continuousOn_tsum (fun r => (ωH_cont ΦR x r).continuousOn) ((hc D d0).1.mul_left (q y0 + 1))
    fun r y hy => ?_).continuousAt (hU.mem_nhds (lt_add_one (q y0)))
  refine (d2 _ r ?_ ?_).trans (mul_le_mul_of_nonneg_right (le_of_lt hy) (zero_le_uD _ _ _))
  · simp only [prH, SemilocalMetaplecticCovers.pr, Prod.fst_mul, Prod.snd_mul, mul_one]
  · simp only [prH, Prod.snd_mul, mul_one]
theorem stTheta (hn : 1 ≤ n) : StTheta ψ M C := fun ΦR Φ hΦ => by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨J0, J, h1, h2, h3, h4⟩ := ωH_level (M := M) ΦR hΦ
  refine ⟨?_, fun y => ⟨fun z e x h => ωH_Z hΦ h x y, fun x => ωH_cont ΦR x y, J0, J, h1, h2, h3,
    fun k a b c => funext fun x => h4 k a b c x y⟩, fun z e x h => theta_Z hΦ h x, theta_cont ΦR hΦ,
    J0, J, h1, h2, h3, fun k a b c => funext fun x => tsum_congr (h4 k a b c x)⟩
  obtain ⟨B, r, B0, hB⟩ := sum_bd (M := M) ΦR hΦ
  obtain ⟨B', B0', hB', -⟩ := glob_bd (M := M) ΦR hΦ 0
  refine ⟨B + B', r, fun x => ⟨fun s => (hB x s).trans ?_, ?_⟩⟩
  · have := htA_pos (prH C M x)
    rw [Real.rpow_natCast]; gcongr; linarith
  · have := hB' x 0
    have h := (adelicHeight_pos (prH C M x)).le
    rw [pow_zero, pow_zero, one_mul, mul_one] at this
    refine this.trans ?_
    gcongr; linarith
end SymplecticTransfer.AdelicThetaCover
namespace SymplecticTransfer
theorem tCov : CoverThetaObligation := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hn _ I => ⟨AdelicThetaCover.stCov hn I.eps, AdelicThetaCover.stTheta hn⟩
end SymplecticTransfer
