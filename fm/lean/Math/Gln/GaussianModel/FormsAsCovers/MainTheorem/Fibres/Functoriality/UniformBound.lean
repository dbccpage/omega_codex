import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Functoriality.ChartNets

namespace FormsAsCovers.Summit.Fibres
open FormsAsCovers.Tests FormsAsCovers.Tests.Global NumberField Filter
open Grand (HasField Fld frank)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Graph (Pair IsGauss)
open FormsAsCovers.Infinity.True (IsFamily)
open FormsAsCovers.Summit.Exact (Pulls)

open FormsAsCovers.Tests.Sheaves in
theorem uniform_bound (k m C : ℕ) : ∃ (d : ℕ) (E : ℝ), ∀ {P Λ ι L : Type} [PseudoMetricSpace Λ] {Y : Space P} {A : Atlas Y k Λ ι L} {N : A.Net} {H S B c f K}, N.Bounded H m →
    A.Admits S B c → Y.ConvexOn {p | 0 < B p} (-B) → f ∈ A.smooth → f.support ⊆ S → N.Decays f d K → ∀ᶠ T in Y.rich, T.C = C → ∀ (R a : ℝ) χ, 1 ≤ R → R • T.H - H ∈ T.Nef →
      T.IsTest (T.LiesOn B) a χ → (∀ M, T.LiesOn B M → Summable (N.term T f B χ · M)) ∧ T.IsTest (T.LiesOn B) (E * R ^ d * K * a) (N.test T f B χ) := by
  obtain ⟨n, price⟩ := price_exists_degreeNormBound_eq_pow C
  have sum : Summable fun l : ℕ => ((l + 1 : ℝ) ^ 2)⁻¹ := by simpa using (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)
  refine ⟨(m + 1) * (n * k) + 2, (∑' l : ℕ, ((l + 1 : ℝ) ^ 2)⁻¹) * (k * 2 ^ (n * k)), fun {_ _ _ _ _ Y A N H S B c f K} h b cv s z ⟨pos, dec⟩ => ?_⟩
  filter_upwards [N.isFar b s z, eventually_countable_forall.2 fun l : ℕ => (A.patch (N.chart l)).isTest (h l) b.div b.nonneg cv
    (s := K / (l + 1) ^ ((m + 1) * (n * k) + 2))
    (w := (K / (l + 1) ^ ((m + 1) * (n * k) + 2)) • ((K / (l + 1) ^ ((m + 1) * (n * k) + 2))⁻¹ • A.weight (N.chart l) (N.part l * f)).clip) (by positivity)
    fun x => by grw [Weight.smul_apply, abs_mul, Weight.abs_clip_apply_le_one, mul_one, abs_of_pos (by positivity)]] with T far le eq R a χ o nef t
  rw [mul_assoc, mul_assoc, mul_assoc, ← tsum_mul_right]
  refine Objects.IsTest.tsum (fun l => (le l ((l + 1) ^ m * R) a χ _ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by simp)) o)
    (by rw [mul_smul, ← smul_sub]; exact T.Nef.smul_mem (by positivity) nef) (t.mono fun _ m => m.mono (by simp))
    ((far l a χ t).congr fun p q => (Weight.mul_clip_inv_smul_of_abs_le (by positivity) ?_).symm)).of_le ?_) (sum.mul_right _)
  · rw [Atlas.weight_eq (N.part_smooth l s) q, Pi.mul_apply]
    by_cases z : N.part l (A.point (N.chart l) p) = 0
    · rw [z, zero_mul, abs_zero]; positivity
    · grw [abs_mul, N.abs_part, one_mul, dec l _ fun j h e => z (N.part_eq_zero h e)]
  · have := t.2
    grw [price T eq, ← pow_le_pow_right₀ o (show n * k ≤ (m + 1) * (n * k) + 2 by nlinarith [(m * (n * k)).zero_le]),
      pow_le_pow_right₀ (a := (l + 1 : ℝ)) (by simp) m.le_succ]
    apply le_of_eq
    rw [pow_add (l + 1 : ℝ) (_ * _) 2]
    simp only [mul_pow, ← pow_mul, Nat.succ_eq_add_one, mul_assoc]
    field_simp

variable {n N : ℕ} {Q : Type} [Divisors Q] [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero N] [NeZero n] [IsGauss (Fld n)] {pr : Q → Pair n}
  (h : IsFamily pr) (rank : 2 ≤ frank n)
include h rank

variable (N) in
theorem exists_norm_falls : ∃ H : Q → ℝ, IsConvex H ∧ ∀ (d : ℕ) [NeZero d], ∃ (e q : ℕ) (E : ℝ), ∀ {P : Type} [Divisors P] {ρ : P → Q} {Z f σ A}, Pulls ρ →
    IsSpecial Z N (fun p => pr (ρ p)) → IsRapid (n := n) (N := N) f σ → Falls f A e → ∀ᶠ T in theories P d, ∀ R ≥ (1 : ℝ), R • T.H - H ∘ ρ ∈ T.Nef →
      ∀ ⦃a χ⦄, T.IsTest (T.LiesOn Z) a χ → T.IsTest (T.LiesOn Z) (E * R ^ q * A * a) (test (fun p => pr (ρ p)) T f Z χ) := by
  let W := ChartNet.of (h.nonempty_charts (N := N) rank).some
  obtain ⟨_, m, b⟩ := W.bounded
  obtain ⟨H, cH, rfl⟩ := Atlas.Net.Bounded.convex (N := W.net) b
  refine ⟨H, cH, fun d _ => ?_⟩
  obtain ⟨q, E, bound⟩ := uniform_bound (frank n) m (Infinity.True.Finite.const d 0)
  obtain ⟨e, B, decays⟩ := W.decays q
  refine ⟨e, q, E * 2 ^ q * B, fun {P _ ρ Z f σ A} pulls s w le => ?_⟩
  have maps : MapsTo (sharp fun p => pr (ρ p)) (sharp pr) ρ := ⟨pulls, fun p => p.2⟩
  let W' := W.pull maps s.fibre.units
  obtain ⟨_, adm⟩ := admits_atlas s.fibre σ
  filter_upwards [s.1.exists_inner ((s.test_eq_net_test rfl W' w).and (eventually_inner_of_rich (bound (N := W'.net) (H := (H ∘ Subtype.val) ∘ maps.map) (fun l => maps.bounded (b l)) adm
    s.fibre.convexOn w.1.mem w.2 (decays le)))) (pulls cH)] with T k R one nef a χ t
  obtain ⟨I, rfl, big, eq, k⟩ := k R (by linarith) nef
  exact I.isTest_iff.1 (Eq.subst (funext (eq t)).symm ((k I.const _ a _ (by linarith) big (I.isTest_iff.2 t)).2.of_le (le_of_eq (by ring))))

variable (N) in
theorem exists_norm : ∃ H : Q → ℝ, IsConvex H ∧ ∀ (d : ℕ) [NeZero d], ∃ (e q : ℕ) (E : ℝ), ∀ {P : Type} [Divisors P] {ρ : P → Q} {Z f σ A}, Pulls ρ →
    IsSpecial Z N (fun p => pr (ρ p)) → IsShort (N := N) f σ → Cusp.Bound f e A → ∀ᶠ T in theories P d, ∀ R ≥ (1 : ℝ), R • T.H - H ∘ ρ ∈ T.Nef →
      ∀ ⦃a χ⦄, T.IsTest (T.LiesOn Z) a χ → T.IsTest (T.LiesOn Z) (E * R ^ q * A * a) (test (fun p => pr (ρ p)) T f Z χ) := by
  refine (exists_norm_falls N h rank).imp fun H => .imp_right fun k d _ => ?_
  obtain ⟨e, q, E, k⟩ := k d
  obtain ⟨B, falls⟩ := exists_falls n N e
  exact ⟨e, q, E * B, fun pulls z w le => (k pulls z w.isRapid (falls le)).mono fun T k R one nef a χ t => (k R one nef t).of_le (le_of_eq (by ring))⟩

theorem exists_norm_at {φ} (t : Cusp.IsTame N φ) : ∃ H : Q → ℝ, IsConvex H ∧ ∀ (d : ℕ) [NeZero d], ∃ (q : ℕ), ∃ E ≥ (0 : ℝ), ∀ {P : Type} [Divisors P] {ρ : P → Q} {Z}, Pulls ρ →
    IsSpecial Z N (fun p => pr (ρ p)) → ∀ (b : ℂ) (s : ℝ), ‖b‖ ≤ 1 → ∀ᶠ T in theories P d, ∀ R ≥ (1 : ℝ), R • T.H - H ∘ ρ ∈ T.Nef →
      ∀ ⦃a χ⦄, T.IsTest (T.LiesOn Z) a χ → T.IsTest (T.LiesOn Z) (E * (R * Real.exp |s|) ^ q * a) (test (fun p => pr (ρ p)) T (Period.weightAt N φ b s) Z χ) := by
  refine (exists_norm N h rank).imp fun H => .imp_right fun k d _ => ?_
  obtain ⟨e, q, E, k⟩ := k d
  obtain ⟨C, bound⟩ := t.bound e
  refine ⟨q + (frank n + e), |E * C| * Real.exp 1 ^ (frank n + e), by positivity, fun pulls z b s le => ?_⟩
  refine (k pulls z (isShort_weightAt t b s) (bound _ (Real.exp (|s| + 1) ^ frank n) (|s| + 1) (by positivity) fun σ ne => ?_)).mono
    fun T k R one nef a χ test => (k R one nef test).of_le ?_
  · have near : |σ + Period.snap s| ≤ 1 / 4 := not_lt.1 fun l => ne (by simp [show Period.plateau (σ + Period.snap s) = 0 from max_eq_left (min_le_of_right_le (by linarith))])
    have snap := abs_le.1 (show |Period.snap s - s| ≤ _ from Period.exists_countable_rounding.choose_spec.2.1 s)
    have small : |σ| ≤ |s| + 1 := abs_le.2 (by constructor <;> linarith [abs_le.1 near, abs_le.1 (le_refl |s|)])
    have pos : 0 ≤ Period.plateau (σ + Period.snap s) := le_max_left ..
    have : (0 : ℝ) ≤ frank n - 1 := sub_nonneg.2 (mod_cast one_le_two.trans rank)
    refine ⟨?_, small⟩
    grw [norm_mul, le, one_mul, Complex.norm_of_nonneg (by positivity), show Period.plateau (σ + Period.snap s) ≤ 1 from max_le zero_le_one (min_le_left ..), one_mul,
      ← Real.exp_nat_mul, le_of_abs_le small]
    gcongr; linarith
  have := test.nonneg
  have big : 1 ≤ Real.exp |s| := by simp
  calc _ = E * C * Real.exp 1 ^ (frank n + e) * (R ^ q * Real.exp |s| ^ (frank n + e)) * a := by rw [Real.exp_add]; ring
    _ ≤ _ := by grw [mul_pow, ← pow_le_pow_right₀ one (q.le_add_right _), ← pow_le_pow_right₀ big ((frank n + e).le_add_left q), ← le_abs_self (E * C)]

end FormsAsCovers.Summit.Fibres
