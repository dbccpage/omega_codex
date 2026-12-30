import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Runge.Cauchy
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.PrincipalUnitsSite
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace ArtinAllFields.EF.An.Runge
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.P (padicLogarithm)
variable {p : ℕ} [hp : Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {G C : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [IsMulTorsionFree G]
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C] [IndComplete p C] {π : Kˣ →ₜ* G}
attribute [local instance] Vec.CoefficientExtension₂.ultra
local notation "ι" => algebraMap (PadicAlgCl p) C

theorem plog_char_unit_eq_sum_wt (χ : Chars G C) (π : Kˣ →ₜ* G) {u : Kˣ} (h : ‖(u : K)‖ = 1) :
    padicLogarithm (χ (π u) : C) = ∑ σ : Emb p K, σ (padicLogarithm (u : K)) • wt (χ.comp π) σ := by rw [← algebraLog_eq_padicLog (C := C)]; exact alog_eq_sum_padicLog_smul_wt p (χ.comp π) h

theorem wt_eq_of_plog_eq_sum (χ : Chars G C) (π : Kˣ →ₜ* G) (w : Emb p K → C)
    (h : ∀ u : Kˣ, ‖(u : K)‖ = 1 → padicLogarithm (χ (π u) : C) = ∑ σ : Emb p K, σ (padicLogarithm (u : K)) • w σ) {σ : Emb p K} : wt (χ.comp π) σ = w σ :=
  wt_eq_of_units (χ.comp π) w (by rw [algebraLog_eq_padicLog]; exact h)

variable (C π) in
structure Frame where
  n : ℕ
  la : G → K
  t : G → Fin n → ℚ_[p]
  b : Fin n → G
  cl : Continuous la
  ct : Continuous t
  al : ∀ a b, la (a * b) = la a + la b
  ad : ∀ a b, t (a * b) = t a + t b
  unit : ∀ u : Kˣ, ‖(u : K)‖ = 1 → la (π u) = padicLogarithm (u : K) ∧ t (π u) = 0
  inj : ∀ a b, la a = la b → t a = t b → a = b
  log : ∀ (χ : Chars G C) g, padicLogarithm (χ g : C) = ∑ i, t g i • padicLogarithm (χ (b i) : C) + ∑ σ : Emb p K, σ (la g) • wt (χ.comp π) σ

variable (C) in
theorem nonempty_frame (hπ : Faithful π) : Nonempty (Frame C π) := by
  obtain ⟨n, c, b, cc, ac, inj, log⟩ : ∃ (n : ℕ) (c : G → Fin n → ℚ_[p]) (b : Fin n → G), Continuous c ∧ (∀ a b, c (a * b) = c a + c b) ∧ c.Injective ∧
      ∀ (χ : Chars G C) g, padicLogarithm (χ g : C) = ∑ i, c g i • padicLogarithm (χ (b i) : C) := by
    obtain ⟨n, ⟨e⟩⟩ := IsFiniteZpModule.exists_basis (p := p) G
    refine ⟨n, fun g i => (e g).toAdd i, fun i => e.symm (.ofAdd (Pi.single i 1)),
      continuous_pi fun i => PadicInt.isOpenEmbedding_coe.continuous.comp ((continuous_apply i).comp (continuous_toAdd.comp (map_continuous e))),
      fun a b => by ext; simp, fun a b h => e.injective (Multiplicative.toAdd.injective (funext fun i => PadicInt.ext (congrFun h i))), fun χ g => ?_⟩
    simpa [Algebra.smul_def] using Chars.additive_pi ((Chars.continuous_padicLog_char p χ).comp' (map_continuous e.symm))
      (fun a b => by rw [map_mul e.symm, Chars.padicLog_char_apply_mul p]) (e g).toAdd
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : K →ₗ[ℚ_[p]] Fin n → ℚ_[p], ∀ u : Kˣ, ‖(u : K)‖ = 1 → c (π u) = Λ (padicLogarithm (u : K)) := by
    choose χ h using fun i => Chars.exists_char_padicLog_eq ((continuous_algebraMap ℚ_[p] (PadicAlgCl p)).comp' ((continuous_apply i).comp' cc)) (by simp [ac])
    choose L hL using fun i => LocalCharacterWeights.exists_linear p ((χ i).comp π)
    rw [algebraLog_eq_padicLog] at hL
    obtain ⟨r, e⟩ := Module.Projective.exists_dual_eq_one ℚ_[p] (one_ne_zero' (PadicAlgCl p))
    refine ⟨.pi fun i => r ∘ₗ L i, fun u m => funext fun i => .trans ?_ (congrArg r ((h i (π u)).1.symm.trans (hL i u m)))⟩
    rw [Algebra.algebraMap_eq_smul_one, map_smul, e, smul_eq_mul, mul_one]
  have sp (x : K) : ∃ (a : ℚ_[p]) (u : Kˣ), ‖(u : K)‖ = 1 ∧ x = a • padicLogarithm (u : K) := by
    obtain ⟨n, n0, u, m, e⟩ := LocalCharacterWeights.exists_padicLog_eq_nat_mul p (LocalCharacterWeights.eventually_norm p K) x
    exact ⟨(n : ℚ_[p])⁻¹, u, m, by rw [e, eq_inv_smul_iff₀ (Nat.cast_ne_zero.2 n0), Algebra.smul_def, map_natCast]⟩
  obtain ⟨r, hr⟩ := Λ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun x z => by
    obtain ⟨a, u, m, rfl⟩ := sp x
    rw [map_smul, smul_eq_zero, ← hΛ u m] at z
    exact smul_eq_zero.2 (z.imp_right fun z => padicLog_eq_zero_of_isOfFinOrder (Units.isOfFinOrder_val.2 (hπ u m (inj (z.trans (.symm (by simpa using ac 1 1))))))))
  replace hr (x) : r (Λ x) = x := LinearMap.congr_fun hr x
  have cr := r.continuous_on_pi.comp' cc
  refine ⟨⟨n, fun g => r (c g), fun g => c g - Λ (r (c g)), b, cr, cc.sub (Λ.continuous_of_finiteDimensional.comp cr), by simp [ac],
    by simp [ac, add_sub_add_comm], fun u m => by simp [hΛ u m, hr], fun a b h k => inj (by simpa [h] using k), fun χ g => ?_⟩⟩
  obtain ⟨a, u, m, e⟩ := sp (r (c g))
  have li (σ : Emb p K) (x : K) : σ (a • x) = a • σ x := σ.toLinearMap.map_smul a x
  simp only [e, li, Λ.map_smul, ← hΛ u m, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, Pi.smul_apply, (LocalCharacterWeights.tower p C).smul_assoc, smul_assoc, ← Finset.smul_sum, ← log,
    ← plog_char_unit_eq_sum_wt χ π m]
  exact (sub_add_cancel _ _).symm

variable (K C) in
theorem exists_exponent : ∃ N : ℕ, N ≠ 0 ∧ ∀ (S : Finset (Emb p K)) (k : Emb p K → ℕ) (u : K) (z : C), ‖u‖ = 1 → ‖z - 1‖ < (p : ℝ)⁻¹ →
    padicLogarithm z = ∑ σ ∈ S, N * k σ * ι (σ (padicLogarithm u)) → z = ∏ σ ∈ S, embIn C σ u ^ (N * k σ) := by
  obtain ⟨ε, e0, e1⟩ := exists_between (Pow.inv_p_pos p)
  have e2 := (e1.trans (Pow.inv_p_lt p)).le
  have c (σ : Emb p K) : Continuous (embIn C σ) := (continuous_algebraMap (PadicAlgCl p) C).comp σ.toLinearMap.continuous_of_finiteDimensional
  have lg (σ : Emb p K) {u : K} (h : ‖u‖ = 1) : HasLog p (embIn C σ u) := (LocalCharacterWeights.hasLog_emb_and_emb_padicLog σ h).1.map ι (continuous_algebraMap _ _)
  have := FiniteDimensional.proper ℚ_[p] K
  obtain ⟨F, hF⟩ := (isCompact_sphere (0 : K) 1).elim_finite_subcover (fun n : ℕ => ⋂ σ : Emb p K, (embIn C σ · ^ n.factorial) ⁻¹' Metric.ball 1 ε)
    (fun n => isOpen_iInter_of_finite fun σ => Metric.isOpen_ball.preimage ((c σ).pow _)) fun u m => by
      simpa only [Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage] using
        (eventually_all.2 fun σ => (lg σ (mem_sphere_zero_iff_norm.1 m)).tendsto_pow.eventually_mem (Metric.ball_mem_nhds 1 e0)).exists
  refine ⟨(F.sup id).factorial, Nat.factorial_ne_zero _, fun S k u z h lt e => HasLog.eq_of_padicLog_eq lt (e1.trans_le' ?_) ?_⟩
  · refine Finset.prod_induction _ (fun x : C => ‖x - 1‖ ≤ ε) (fun _ _ => Pow.mul_sub_one_le e2) (by simpa using e0.le) fun σ _ => ?_
    obtain ⟨n, m, h⟩ := Set.mem_iUnion₂.1 (hF (mem_sphere_zero_iff_norm.2 h))
    obtain ⟨j, e⟩ := Nat.factorial_dvd_factorial (Finset.le_sup (f := id) m)
    rw [e, mul_assoc, pow_mul]
    exact Pow.pow_sub_one_le e2 (mem_ball_iff_norm.1 (Set.mem_preimage.1 (Set.mem_iInter.1 h σ))).le _
  rw [e, HasLog.padicLog_prod₂ fun σ _ => (lg σ h).pow _]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [(lg σ h).padicLog_pow, Nat.cast_mul, (LocalCharacterWeights.hasLog_emb_and_emb_padicLog σ h).2, ← (LocalCharacterWeights.hasLog_emb_and_emb_padicLog σ h).1.padicLog_map ι (continuous_algebraMap _ _)]; rfl

theorem exists_circle [IsAlgClosed C] {d : G → C} (hc : Continuous d) (hd : ∀ a b, d (a * b) = d a + d b) (_ : IsFiniteZpModule p G) :
    ∃ r < 1, ∀ x : C, ‖x‖ = 1 → ∃ χ ∈ Chars.ball C .univ r, ∀ g, padicLogarithm (χ g : C) = x * d g := by
  obtain ⟨k, H⟩ := exists_disc p (ev_exp hc hd one_half_pos)
  obtain ⟨r, -, lt, h⟩ := Chars.exists_extend_ball C (⟨powMonoidHom (p ^ k), continuous_pow (p ^ k)⟩ : G →ₜ* G) one_half_lt_one
  refine ⟨r, lt, fun x e => ?_⟩
  obtain ⟨χ, m, eq⟩ := h _ (H x e.le).1 fun g (e : g ^ p ^ k = 1) => by rw [(pow_eq_one_iff_left (NeZero.ne _)).1 e, map_one]
  refine ⟨χ, m, fun g => mul_left_cancel₀ (pow_ne_zero k (p_ne p C)) ?_⟩
  have : padicLogarithm (χ (g ^ p ^ k) : C) = _ := (congrArg (fun χ : Chars G C => padicLogarithm (χ g : C)) eq).trans ((H x e.le).2 g).2
  rw [map_pow, Units.val_pow_eq_pow_val, (HasLog.of_compact p χ g).padicLog_pow, Nat.cast_pow] at this
  linear_combination this

variable {T : Finset (Emb p K)} {m m' : Emb p K → ℤ} {χ ψ : Chars G C}

theorem hyp_mul (h : χ ∈ hyp C π T m) (k : ψ ∈ hyp C π T m') : χ * ψ ∈ hyp C π T (m + m') := fun σ s =>
  (wt_mul (χ.comp π) (ψ.comp π) σ).trans (by rw [h σ s, k σ s]; simp)

theorem hyp_div (h : χ ∈ hyp C π T m) (k : ψ ∈ hyp C π T m) : χ / ψ ∈ hyp C π T 0 := fun σ s =>
  (wt_div (χ.comp π) (ψ.comp π) σ).trans (by rw [h σ s, k σ s]; simp)

theorem hyp_shift (h : χ ∈ hyp C π T m) (k : ψ ∈ hyp C π T 0) : χ * ψ ∈ hyp C π T m := by simpa using hyp_mul h k

theorem hyp_fin (χ) (h : IsOfFinOrder χ) : χ ∈ hyp C π T 0 := fun σ _ => (wt_of_finOrder _ ((Chars.pull π).isOfFinOrder h) σ).trans (by simp)

theorem hyp_of_log (h : ∀ u : Kˣ, ‖(u : K)‖ = 1 → padicLogarithm (χ (π u) : C) = ι (∑ σ ∈ T, m σ * σ (padicLogarithm (u : K)))) :
    χ ∈ hyp C π .univ fun σ => if σ ∈ T then m σ else 0 := fun σ _ =>
  wt_eq_of_plog_eq_sum χ π (fun σ => (if σ ∈ T then m σ else 0 : ℤ)) fun u e => (h u e).trans (by simp [Algebra.smul_def, mul_comm])

theorem hyp_of_pow {k : Emb p K → ℕ} (h : ∀ u : Kˣ, ‖(u : K)‖ = 1 → (χ (π u) : C) = ∏ σ ∈ T, embIn C σ u ^ k σ) :
    χ ∈ hyp C π .univ fun σ => if σ ∈ T then k σ else 0 := hyp_of_log fun u e => by
  have lg (σ : Emb p K) := LocalCharacterWeights.hasLog_emb_and_emb_padicLog σ e
  have pw (σ) (_ : σ ∈ T) := (lg σ).1.pow (k σ)
  rw [show (χ (π u) : C) = ι (∏ σ ∈ T, σ u ^ k σ) by simp [h u e, embIn], (HasLog.prod pw).padicLog_map ι (continuous_algebraMap _ _), HasLog.padicLog_prod₂ pw]
  simp only [(lg _).1.padicLog_pow, (lg _).2, Int.cast_natCast]

theorem hyp_compl {_ : DecidableEq (Emb p K)} {_ : ∀ σ, Decidable (σ ∈ Tᶜ)} (h : χ ∈ hyp C π .univ fun σ => if σ ∈ Tᶜ then m σ else 0) : χ ∈ hyp C π T 0 :=
  fun σ s => (h σ (Finset.mem_univ _)).trans (by simp [s])

end ArtinAllFields.EF.An.Runge
