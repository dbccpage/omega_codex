import Gln.GaussianModel.FiniteCovers.GenericPrime.GenericPrime.FermatLittle
import Gln.GaussianModel.FiniteCovers.CostFunction.Boxes.LowCostFlag

noncomputable section
namespace FiniteCoverTheory.Generic.Prime
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules GaussianFoundations.Motives MeasureTheory Set Filter Real Cost
open Integers (placesOver PrimePlace)
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} (T : Target P)

theorem excess_redAt_smul (v : L.Place) (a : ℝ) (τ : Aut L) (X Y : L.Sub Unit) :
    exc (redAt v a (τ • X)) (redAt v a (τ • Y)) = exc (redAt v a X) (redAt v a Y) := by
  simp only [← Aut.smul_redAt, exc, ← Aut.loc_smul_sup, Aut.rk_loc_smul]

theorem excess_spec_le_add_dist {L' : Lin} [Ranked L'] (φ : Spec L L') (X X' Y Y' : L.Sub Unit) : exc (φ X) (φ Y) ≤ dist X X' + exc (φ X') (φ Y') + dist Y Y' := by
  linarith [excess_triangle₄ (φ X) (φ X') (φ Y), excess_triangle₄ (φ X') (φ Y') (φ Y), φ.excess_spec_le X X', φ.excess_spec_le Y' Y, excess_le_dist₂ X X', excess_le_dist₂ Y' Y, dist_comm Y Y']

variable {T} in
theorem mean_beyond_le {B : P.Band} {X : B.Crossing} {δ ξ ε e : ℝ} {S f A A'} (h : T.Probes X δ ξ ε) (pδ : 0 ≤ δ) (one : ∀ z, B.ψ z ≤ 1)
    (big : 1 / 8 + ε ≤ mass B.ψ) (sub : X.S ⊆ S) (w : weight S ≤ 1) (pe : 0 ≤ e) (mean : MeanLE P S e f) (nn : Over P S (0 ≤ f ·))
    (le : Over P X.S fun ω => X.At ω.1 ω.2 → exc (X.hat ω.1 ω.2 A) (X.hat ω.1 ω.2 A') ≤ f ω) : X.mean (X.beyond · A A') ≤ 8 * e := by
  obtain ⟨g, i, a, b⟩ := mean
  have deg : exp ξ / 8 ≤ X.deg := by nlinarith [(abs_le.1 h.abs_deg_sub).1, exp_pos ξ]
  have z (q) (m : q ∈ S) : 0 ≤ ∫ v, g q v ∂placesOver P.D q := integral_nonneg_of_ae (EventuallyLE.trans (nn q m) (a q m))
  refine (div_le_iff₀ (lt_of_lt_of_le (by positivity) deg)).2 ?_
  calc _ ≤ ∑ q ∈ X.S, exp ξ * (log q / q * ∫ v, g q v ∂placesOver P.D q) := Finset.sum_le_sum fun q m => by
        have := log_div_pos q
        rw [← mul_assoc]
        refine mul_le_mul ((h.depth_le q m _ (T.real_mem (ξ - log q)) (by simpa [Z.pos_real] using pδ)).trans ?_) ?_ (X.beyond_nonneg _ _ m) (by positivity)
        · rw [mul_assoc]; exact mul_le_of_le_one_left (by positivity) (one _)
        refine (X.beyond_eq _ _ m).trans_le (integral_mono_ae (X.integrable_excess_hat _ _ m) (i q (sub m)) ?_)
        filter_upwards [le q m, a q (sub m), X.ae_at m] with v l k t using (l t).trans k
    _ ≤ exp ξ * (e * weight S) := by
        rw [← Finset.mul_sum]; gcongr
        exact (Finset.sum_le_sum_of_subset_of_nonneg sub fun q m _ => mul_nonneg (log_div_pos q).le (z q m)).trans b
    _ ≤ _ := by nlinarith [mul_nonneg (exp_pos ξ).le pe]

variable [Linear Z]

theorem eventually_congruent : ∀ᶠ K in atTop, ∀ ⦃e δ m b Box N⦄, Small K e δ m → Standard T Box N b m e → ∀ c ∈ Icc e⁻¹ (5 * b / 2), ∀ ξ ∈ Icc e⁻¹ (b / 4),
    letI S := around (ξ - 1 / 4) (31 / 100)
    ∃ A B f, IsFit P (window c) 1 (fun ω => Box (primeOf T ω)) (rk (Box 1)) (3 * e) A ∧
      IsFit P (around (c + ξ - 1 / 4) (33 / 100)) (exp ξ) (fun ω => Box (primeOf T ω)) (rk (Box 1)) (3 * e) B ∧
      MeanLE P S (10 ^ 4 * (e * (log δ⁻¹ + 3))) f ∧ Over P S fun ω => 0 ≤ f ω ∧ ∀ τ ∈ P.Gate, ∀ τ' ∈ P.Gate,
        Over P (window c) (fun ω' => dist (τ' • Box (primeOf T ω' * primeOf T ω)) (τ • Box (primeOf T ω')) ≤ e) →
          exc (red P (exp ξ) ω (τ • A)) (red P (exp ξ) ω (τ' • B)) ≤ f ω := by
  filter_upwards [eventually_exists_isFit T, eventually_fermat T, eventually_forall_ge_atTop.2 (eventually_remote T), eventually_ge_atTop 10]
    with K fit fermat remote k e δ m b Box N sm st c ⟨c₁, c₂⟩ ξ ⟨ξ₁, ξ₂⟩
  have pe := sm.e_pos
  have big := sm.le_inv
  have lg := sm.mul_log_le k
  have lg₀ := sm.log_nonneg
  have z := mul_nonneg pe.le lg₀
  have low (t) (h : t ∈ Icc 0 (log δ⁻¹ + 1)) := fit sm st c ⟨c₁, by linarith⟩ (1 / 50) (by norm_num) t ⟨h.1, by linarith [h.2]⟩ (by linarith [h.2])
  obtain ⟨A, a⟩ := low 0 ⟨le_rfl, by linarith⟩
  obtain ⟨B, hB⟩ := fit sm st (c + ξ - 1 / 4) ⟨by linarith, by linarith⟩ (33 / 100) (by norm_num) ξ ⟨by linarith, by linarith⟩ (by linarith)
  obtain ⟨f, mean, ex⟩ := fermat sm st c ⟨c₁, by linarith⟩ ξ ⟨ξ₁, ξ₂⟩
  refine ⟨A, B, fun ω => f ω + 9000 * (e * (log δ⁻¹ + 3)), exp_zero ▸ a, hB, mean_mono (mean.add (.const _)) (by linarith) fun _ => le_rfl,
    ex.mono fun ω mem ⟨A', B', a', b', le⟩ => ⟨by linarith [(exc_nonneg ..).trans le], fun τ t τ' t' near => ?_⟩⟩
  obtain ⟨p₁, p₂⟩ := abs_lt.1 (mem_around.1 mem).2
  have a' := ((a'.gate t').congr pe.le near).gate (inv_mem t)
  simp only [inv_smul_smul] at a'
  have d₁ := (a.mono (by linarith)).dist_le_scales a' (by linarith) fun t h => (low t h).imp fun _ h => h.mono (by linarith)
  rw [← _root_.dist_smul τ, smul_inv_smul] at d₁
  have d₂ := (hB.shrink (k := 100) (around_subset (by rw [← le_sub_iff_add_le, abs_le]; constructor <;> linarith)) b'.nonempty (exp_pos ξ) le_rfl (by
    nlinarith [((remote (c + ξ - 1 / 4) (by linarith)).weight (33 / 100) (by norm_num)).2,
      ((remote (c + log ω.1) (by linarith)).weight (1 / 50) (by norm_num)).1, exp_pos ξ]) (by norm_num)).dist_le_scales (b'.mono (by linarith)) (by linarith)
    fun t h => (fit sm st (c + log ω.1) ⟨by linarith, by linarith⟩ (1 / 50) (by norm_num) t ⟨by linarith [h.1], by linarith [h.2]⟩ (by linarith [h.2])).imp
      fun _ h => h.mono (by linarith)
  rw [← _root_.dist_smul τ'] at d₂
  refine (excess_spec_le_add_dist _ _ (τ' • A') _ (τ' • B')).trans ?_
  rw [excess_redAt_smul]; linarith [mul_lt_mul_of_pos_left p₂ pe]

set_option maxHeartbeats 600000 in
theorem eventually_compare : ∀ᶠ x : ℝ in atTop, ∀ ⦃S : Source⦄ ⦃N : Z → L.Sub Unit⦄ ⦃n : Stepwise N⦄ ⦃c⦄ ⦃X : (T.source S).Crossing⦄, S.h = 1 →
    T.Far X (T.marking S n c) (x⁻¹ ^ 50) (T.far x) (x⁻¹ ^ 49) → ∀ ⦃ι : Type⦄ ⦃k : Z → ι⦄ ⦃τ : ι → Aut L⦄ ⦃A B : L.Sub Unit⦄ ⦃s η : ℝ⦄,
    Fine (T.far x + 2) (51 * x) k → (∀ i, τ i ∈ P.Gate) → η ∈ Icc x⁻¹ 1 → P.IsSubspaceOfW A ∧ Bdl A ∧ ht A ≤ η → P.IsSubspaceOfW B ∧ Bdl B ∧ ht B ≤ η * exp (T.far x) →
    s - η ≤ rk A → rk B ≤ s + η → (∀ z, (T.source S).ψ z ≠ 0 → s - η ≤ rk (N z)) →
    letI A' := cellwise (P.K T.B.w) T.B.ψ fun z => τ (k z) • A
    letI B' := cellwise (P.K T.B.w) X.β fun z => τ (k z) • B
    X.mean (X.beyond · (cellwise (P.K T.B.w) (T.source S).ψ N) B') ≤ η → (T.crossing x).mean ((T.crossing x).beyond · A' B') ≤ η →
      dist (T.spread S n c) ((Flag.ind (jet T.B.K A')).shift (-1)) ≤ (48 * T.B.w + 140) * η := by
  obtain ⟨C₁, p₁, probe⟩ := exists_energy_strip T
  obtain ⟨C₂, p₂, target⟩ := exists_energy_target T
  obtain ⟨C₃, p₃, energy⟩ := T.energy_stripOn
  have bK : Bdl T.B.K := by
    have := ((target (b := 2) (m := 1) (Fine.const ()) le_rfl le_rfl).ht_le (N := fun _ => ⊥) (H := 0) (lo := 0) (fun _ => ⟨Class.bot _, Bdl.bot, by simp⟩)
      T.B.profile T.B.lt (exp_pos 1).le (fun z n => exp_le_exp.2 (by linarith [(targetProfileOn_ne_zero.1 n).2.2])) fun _ _ => rk_nonneg _).1
    rwa [T.B.fibred.cellwise_const, bot_sup_eq] at this
  filter_upwards [T.eventually_isTestProfileCrossing, eventually_ge_atTop 2, eventually_ge_atTop (51 * C₁), eventually_ge_atTop (204 * T.B.w * C₃),
    eventually_ge_atTop (4 * T.B.w * (ht T.B.K + 4 + 51 * C₂))] with x probes two x₁ x₃ x₂ S N n c X one far ι k τ A B s η f t ⟨η₀, η₁⟩ a b ra rb rn m₁ m₂
  have px : 0 < x := by linarith
  have w := T.four_le
  have xi : x⁻¹ ≤ 1 / 2 := by simpa using inv_anti₀ two_pos two
  have pη : 0 < η := lt_of_lt_of_le (by positivity) η₀
  have l49 : x⁻¹ ^ 49 ≤ x⁻¹ := pow_le_of_le_one (by positivity) (by linarith) (by norm_num)
  have far : T.Far X _ (x⁻¹ ^ 50) (T.far x) x⁻¹ := { far with
    toProbes := far.1.mono l49, small := xi, prime := far.prime.imp fun _ h => ⟨h.1, h.2.1, h.2.2.trans l49⟩ }
  have ξ₀ : 0 ≤ T.far x := one_le_exp_iff.1 ((one_le_pow₀ (by linarith)).trans (T.pow_le_exp_far (by linarith)))
  have δ₁ : x⁻¹ ^ 50 * x ^ 3 ≤ 1 := by rw [inv_pow, inv_mul_le_one₀ (by positivity)]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have δ₂ : x ^ 3 ≤ (x⁻¹ ^ 50) ^ 2 * exp (T.far x) := by
    rw [← pow_mul, inv_pow, le_inv_mul_iff₀ (by positivity), ← pow_add]
    exact (pow_le_pow_right₀ (by linarith) (by norm_num)).trans (T.pow_le_exp_far (by linarith))
  have δ₃ : 1 + log (x⁻¹ ^ 50)⁻¹ ≤ 51 * x := by rw [inv_pow, inv_inv, log_pow]; push_cast; linarith [log_le_sub_one_of_pos px]
  have probes := probes.mono l49
  clear l49
  generalize x⁻¹ ^ 50 = δ at far probes δ₁ δ₂ δ₃
  have pδ := far.pos
  have mem : δ ∈ Ioc 0 1 := ⟨pδ, by linarith [far.le_half]⟩
  have δ₄ : δ * x * x ≤ η := le_trans (by rw [← one_div, le_div_iff₀ px]; linarith) η₀
  have light {Y : L.Sub Unit} {H : ℝ} (y : P.IsSubspaceOfW Y ∧ Bdl Y ∧ ht Y ≤ H) (z) : P.IsSubspaceOfW (τ (k z) • Y) ∧ Bdl (τ (k z) • Y) ∧ ht (τ (k z) • Y) ≤ H :=
    ⟨Aut.on_smul (t _).2 y.1, (Aut.bundle_smul_iff₂ _).2 y.2.1, (Aut.ht_smul _ y.2.1).trans_le y.2.2⟩
  obtain ⟨bB, shB, price⟩ := (probe (ξ := T.far x) f pδ mem (by rw [abs_of_nonneg ξ₀]; linarith) (by linarith) (by linarith)).price T (N := (τ · • B))
    (w := T.B.w) (hi := rk B) (light b) mem (mod_cast (by linarith : (0 : ℝ) < T.B.w)) (by positivity) (rk_nonneg B) fun _ _ => by simp
  rw [← far.β_eq] at bB shB price
  obtain ⟨bA, hA⟩ := (target f (by linarith) (by linarith)).ht_le (N := (τ · • A)) (lo := 0) (t := 3) (light a) T.B.profile T.B.lt (by norm_num)
    (fun z n => (exp_le_exp.2 (by linarith [(targetProfileOn_ne_zero.1 n).2.2])).trans exp_one_lt_three.le) fun _ _ => rk_nonneg _
  obtain ⟨fin, hE⟩ := P.fin_of_energy_le (x := C₃ * δ ^ 2 * exp (T.far x) * δ * (51 * x)) (by positivity)
    ((energy δ pδ (T.far x) δ mem).trans (by gcongr))
  rw [← probes.β_eq] at fin hE
  have val : (jet T.B.K (cellwise (P.K T.B.w) T.B.ψ fun z => τ (k z) • A)).1 = _ := sup_eq_left.2 (le_cellwise ..)
  have key := far.dist_le (η := 3 * η) (N := jet T.B.K (cellwise (P.K T.B.w) T.B.ψ fun z => τ (k z) • A)) probes rfl
    (T.free_marking S n c T.B.profile (mass_targetProfileOn _).2 fun z n => (targetProfileOn_ne_zero.1 n).2.1) T.quarter_le fin bK bB (le_cellwise ..) (by positivity)
    (price.trans (mul_le_mul_of_nonneg_left (by
      linarith [mul_le_mul_of_nonneg_left x₁ (mul_pos pδ px).le, mul_le_mul_of_nonneg_left two (mul_pos pδ px).le, mul_le_mul_of_nonneg_left two pδ.le])
      (comass_nonneg X.profile.profile))) (val.symm ▸ bA) (by
    have q : 0 < δ ^ 2 * exp (T.far x) := by positivity
    have m : mass T.B.ψ ≤ 1 := (mass_targetProfileOn _).2
    have h₁ : ht T.B.K + ht (cellwise (P.K T.B.w) T.B.ψ fun z => τ (k z) • A) ≤ (ht T.B.K + 4 + 51 * C₂) * x := by
      linarith [mul_le_of_le_one_left T.B.pos.le η₁, le_mul_of_one_le_right (ht_nonneg bK) (by linarith : 1 ≤ x)]
    have p : 0 < 4 * T.B.w * x := by positivity
    rw [val]
    refine le_of_mul_le_mul_left (le_of_le_of_eq (b := 2 * (δ ^ 2 * exp (T.far x))) ?_ (by
      have := far.width_mul_corank_eq_sq_div_two pδ; field_simp; dsimp only at this; linarith)) p
    linarith [mul_le_mul_of_nonneg_left h₁ p.le, mul_le_mul_of_nonneg_left hE p.le, mul_le_mul_of_nonneg_right x₂ (sq_nonneg x),
      mul_le_mul_of_nonneg_right x₃ (by positivity : 0 ≤ x ^ 2 * δ * (δ ^ 2 * exp (T.far x))), mul_le_mul_of_nonneg_right δ₁ q.le])
  have μ : mass (T.source S).ψ = 1 / 4 := by rw [← one]; exact T.mass_source S
  have mean := le_meanOver (T.source S).profile (T.source S).pos (n.comp (rk · - 1)) (c := s - η - 1) (.of_forall fun z a => by linarith [rn z a])
  rw [meanOver, μ] at mean
  rw [μ, val, rk_jet, T.B.fibred.sh_cellwise (f.1.comp (τ · • A)) fun z => (light a z).1] at key
  simp only [Aut.rk_smul, meanOver_const T.B.pos, Marking.mean, Marking.poly] at key
  rw [Target.spread, one, show (Flag.ind (jet T.B.K (cellwise (P.K T.B.w) T.B.ψ fun z => τ (k z) • A))).shift (-1) = (1 / 4 : ℝ)⁻¹ • (1 / 4 : ℝ) •
    (Flag.ind (jet T.B.K (cellwise (P.K T.B.w) T.B.ψ fun z => τ (k z) • A))).shift (-1) by rw [Flag.smul_smul _ (by norm_num) (by norm_num)]; norm_num,
    Flag.dist_smul _ _ (by norm_num)]
  refine (mul_le_mul_of_nonneg_left key (by norm_num)).trans ?_
  linarith [shB.2, mul_le_mul_of_nonneg_left m₁ (inv_pos.2 px).le, mul_le_mul_of_nonneg_right xi pη.le]

set_option maxHeartbeats 600000 in
theorem exists_step : ∃ K ≥ 1, ∀ᶠ x : ℝ in atTop, ∀ ⦃e δ m b η Box N₀ N⦄ ⦃S : Source⦄, Small K e δ m → Standard T Box N₀ b m e → m ≤ x →
    ∀ (h : IsCopy T Box (5 * b) (e ^ 5) N) (f : Fine (5 * b) x N), S.h = 1 → S.Suits x (5 * b) → -S.s ∈ Icc e⁻¹ (5 * b / 2) → T.far x ∈ Icc e⁻¹ (b / 4) →
    η ∈ Icc (10 ^ 5 * (e * (log δ⁻¹ + 3))) 1 → ∃ Y : Z → L.Sub Unit, Stepwise Y ∧ (∀ z, P.IsSubspaceOfW (Y z)) ∧
      (∀ z, T.B.ψ z ≠ 0 → IsFit P (window (-S.s)) 1 (fun ω => N (z * (P.θ ω)⁻¹)) (rk (Box 1)) η (Y z)) ∧
        dist (T.spread S f.1 h.constW) ((Flag.ind (jet T.B.K (cellwise (P.K T.B.w) T.B.ψ Y))).shift (-1)) ≤ (48 * T.B.w + 140) * η := by
  obtain ⟨u, remote⟩ := eventually_atTop.1 (eventually_remote T)
  obtain ⟨K, congruent, k₁, k₂⟩ := ((eventually_congruent T).and ((eventually_ge_atTop (u + 1)).and (eventually_ge_atTop 8))).exists
  refine ⟨K, by linarith, ?_⟩
  filter_upwards [eventually_compare T, T.eventually_far, T.eventually_isTestProfileCrossing] with x compare far probes e δ m b η Box N₀ N S sm st mx h f one suits hc hξ ⟨η₀, η₁⟩
  obtain ⟨X, far⟩ := far suits
  have far := far f h.constW
  obtain ⟨A, B, g, fa, fb, mean, cong⟩ := congruent sm st _ hc _ hξ
  obtain ⟨c₁, c₂⟩ := hc
  obtain ⟨ξ₁, ξ₂⟩ := hξ
  have pe := sm.e_pos
  have big := sm.le_inv
  have ex := sm.le.trans mx
  have xe : x⁻¹ ≤ e := inv_le_of_inv_le₀ pe ex
  have e₁ := sm.pow_le (i := 0) (j := 1) k₂
  have e₅ := sm.pow_le (i := 1) (j := 5) k₂
  have l49 : x⁻¹ ^ 49 ≤ 1 / 8 := (pow_le_of_le_one (inv_nonneg.2 (by linarith)) (by linarith) (by norm_num)).trans (by linarith)
  have z := mul_nonneg pe.le sm.log_nonneg
  obtain ⟨ι, k, fine, gates⟩ := h.exists_gates f (by linarith)
  choose τ t near using gates 1 ⟨one_mem _, by simp; linarith⟩ ⟨1, by simpa using T.real 0⟩
  have near {z θ} {g : GaussianInt} (hz : z ∈ T.H) (pz : Z.pos z ∈ Icc (-b) b) (a : θ ∈ T.H ∧ T.χ θ = g) (p : Z.pos θ ∈ Icc 0 (4 * b)) :
      dist (τ (k z) • Box g) (N (z * θ⁻¹)) ≤ e / 2 :=
    (near _ z ⟨hz, abs_le.2 pz⟩ rfl _ (mul_mem hz (inv_mem a.1)) (by simpa [Z.pos_mul, abs_of_nonneg p.1] using p.2) g
      (by rw [mul_one, chi_div T hz a.1, a.2])).trans (by linarith)
  have high {z} (n : X.β z ≠ 0) : z ∈ T.H ∧ Z.pos z ∈ Ioo (T.far x) (T.far x + 1) :=
    (stripOn_ne_zero.1 (far.β_eq ▸ n)).1.imp id (Ioo_subset_Ioo_right (by linarith [far.le_half]) ·)
  have r₁ := remote (-S.s) (by linarith)
  have r₂ := remote (-S.s + T.far x - 1 / 4) (by linarith)
  have r₃ := remote (T.far x - 1 / 4) (by linarith)
  have inW {Y : L.Sub Unit} (y : P.IsSubspaceOfW Y) (z) : P.IsSubspaceOfW (τ (k z) • Y) := Aut.on_smul (t _).2 y
  refine ⟨_, fine.1.comp (τ · • A), inW fa.inW, fun z n => ((fa.gate (t _)).congr (half_pos pe).le ((r₁.ae (by norm_num)).mono fun ω i a => ?_)).mono (by linarith),
    compare (s := rk (Box 1)) one far (fine.mono (by linarith) (by linarith [st.le.2])) t ⟨by linarith, η₁⟩
      ⟨fa.inW, fa.bdl, fa.1.ht_le.trans ((mul_le_of_le_one_right (by positivity) (by rw [one_mul]; exact (r₁.weight _ (by norm_num)).2)).trans (by linarith))⟩
      ⟨fb.inW, fb.bdl, fb.1.ht_le.trans (mul_le_mul (by linarith) (mul_le_of_le_one_right (exp_pos _).le (r₂.weight _ (by norm_num)).2) fb.1.size_pos.le (by linarith))⟩
      (by linarith [fa.le_rk]) (by linarith [fb.1.rk_le fb.rk_family]) (fun z n => by linarith [(abs_le.1 (h.abs_rk (Target.mem_of_source suits n))).1]) ?_ ?_⟩
  · obtain ⟨hz, z₁, z₂⟩ := targetProfileOn_ne_zero.1 n
    obtain ⟨q₁, q₂⟩ := abs_lt.1 (mem_around.1 i).2
    exact near hz ⟨by linarith, by linarith⟩ a (by rw [P.pos_θ]; constructor <;> linarith)
  · refine (mean_beyond_le far.1 far.pos.le (fun z => (Cells.slab_le_thickness S.pos.le z).trans S.le_one) (by dsimp; rw [T.mass_source, one]; linarith) (fun q i => ?_)
      (r₂.weight (33 / 100) (by norm_num)).2 (by positivity) (fb.mean_dist.add (.const (e / 2))) (fun _ _ => .of_forall fun _ => by positivity)
      fun q i => ?_).trans (by linarith)
    · obtain ⟨q₁, q₂⟩ := (stripOn_ne_zero.1 (far.ne_zero i far.pos.le)).1.2
      rw [Z.pos_real] at q₁ q₂
      exact mem_around.2 ⟨far.mod q i, abs_lt.2 ⟨by linarith, by linarith⟩⟩
    obtain ⟨q₁, q₂⟩ := (stripOn_ne_zero.1 (far.ne_zero i far.pos.le)).1.2
    rw [Z.pos_real] at q₁ q₂
    filter_upwards [r₂.ae (r := 1 / 3) (by norm_num) q (mem_around.2 ⟨far.mod q i, abs_lt.2 ⟨by linarith, by linarith⟩⟩), ae_liesOver P.D q] with v a lies at'
    refine excess_hat_cellwise_le at' f.1 (fine.1.comp (τ · • B)) (fun z => (h.constW z).2) (inW fb.inW) fun z n => ?_
    obtain ⟨hz, z₁, z₂⟩ := high n
    have d := near hz ⟨by linarith, by linarith⟩ a (by rw [P.pos_θ]; constructor <;> dsimp only <;> linarith)
    have depth := far.depth_le q i _ (T.real_mem (T.far x - log q)) (by simpa [Z.pos_real] using far.pos.le)
    rw [mul_assoc] at depth
    refine (exc_redAt_mono₂ (b := order P (exp (T.far x)) (q, v)) lies.regular (mul_pos (X.pos q i) lies.pos) (mul_le_mul_of_nonneg_right (depth.trans
      (mul_le_of_le_one_left (mul_pos (exp_pos _) (log_div_pos q)).le ((Cells.slab_le_thickness S.pos.le _).trans S.le_one))) lies.pos.le) _ _).trans
      ((excess_spec_le_add_dist _ _ (τ (k z) • Box (primeOf T (q, v))) _ (τ (k z) • B)).trans ?_)
    rw [excess_redAt_smul, dist_self, add_zero, add_comm, dist_comm (N _)]
    exact add_le_add ((excess_le_dist₂ ..).trans (dist_comm ..).le) d
  have sub : (T.crossing x).S ⊆ around (T.far x - 1 / 4) (31 / 100) := fun q i => by
    obtain ⟨q₁, q₂⟩ := (targetProfileOn_ne_zero.1 (probes.ne_zero i far.pos.le)).2
    rw [Z.pos_real] at q₁ q₂
    exact mem_around.2 ⟨probes.mod q i, abs_lt.2 ⟨by linarith, by linarith⟩⟩
  rw [far.β_eq, ← probes.β_eq] at high ⊢
  refine (mean_beyond_le probes far.pos.le (targetProfileOn_le_one _) (by linarith [T.quarter_le]) sub (r₃.weight _ (by norm_num)).2 (by linarith) mean
    (cong.mono fun _ _ h => h.1) fun q i => ?_).trans (by linarith)
  obtain ⟨q₁, q₂⟩ := abs_lt.1 (mem_around.1 (sub i)).2
  filter_upwards [r₃.ae (by norm_num) q (sub i), cong q (sub i), ae_liesOver P.D q] with v a cong lies at'
  refine excess_hat_cellwise_le at' (fine.1.comp (τ · • A)) (fine.1.comp (τ · • B)) (inW fa.inW) (inW fb.inW) fun z n => ?_
  obtain ⟨hz, z₁, z₂⟩ := high n
  have depth := probes.depth_le q i _ (T.real_mem (T.far x - log q)) (by simpa [Z.pos_real] using far.pos.le)
  rw [mul_assoc] at depth
  refine (exc_redAt_mono₂ (b := order P (exp (T.far x)) (q, v)) lies.regular (mul_pos ((T.crossing x).pos q i) lies.pos) (mul_le_mul_of_nonneg_right (depth.trans
    (mul_le_of_le_one_left (mul_pos (exp_pos _) (log_div_pos q)).le (targetProfileOn_le_one _ _))) lies.pos.le) _ _).trans
    (cong.2 _ (t _) _ (t _) ((r₁.ae (by norm_num)).mono fun ω i a' => ?_))
  obtain ⟨p₁, p₂⟩ := abs_lt.1 (mem_around.1 i).2
  have d₁ := near (g := primeOf T ω * primeOf T (q, v)) hz ⟨by linarith, by linarith⟩ ⟨mul_mem a'.1 a.1, by rw [T.mul _ a'.1, a'.2, a.2, map_mul]⟩
    (by simp only [Z.pos_mul, P.pos_θ]; constructor <;> linarith)
  have d₂ := near (mul_mem hz (inv_mem a.1)) (by simp only [Z.pos_mul, Z.pos_inv, P.pos_θ]; constructor <;> linarith) a'
    (by rw [P.pos_θ]; constructor <;> linarith)
  rw [mul_inv_rev, ← mul_assoc] at d₁
  exact (dist_triangle_right ..).trans ((add_le_add d₁ d₂).trans (add_halves e).le)

end FiniteCoverTheory.Generic.Prime
