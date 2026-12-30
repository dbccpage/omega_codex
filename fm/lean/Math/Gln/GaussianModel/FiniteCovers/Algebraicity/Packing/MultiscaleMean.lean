import Gln.GaussianModel.FiniteCovers.Algebraicity.Packing.LatticeUnion
import Gln.GaussianModel.FiniteCovers.Algebraicity.Packing.PackingTheorem.Main
import Gln.GaussianModel.FiniteCovers.Algebraicity.Shtukas.Counting.MultiscaleUnionBound
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Packing
open Shtuka₂ Shtuka₂.Count FiniteCoverTheory.Flags Real MeasureTheory

section
variable {N S : System} (Ω : Type) [Finite Ω] [Nonempty Ω]

theorem exists_tower (hS : S.Exact) : ∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (_ : GaussianFoundations.RankLattice L) (_ : CompleteSpace L)
    (T : Pack.Tower (S.L Ω) L) (g : ∀ n, GaussianFoundations.Flag.Map (S.L (Power Ω n)) L), (∀ n, (g n).IsEmb) ∧
      ∀ w (y : S.Flag Ω) n, T.stack w y n = (power S (fun j => ((w j : ℝ) • y : GaussianFoundations.Flag _)) n).map (g n) := by
  have i (n) := S.indep (Power Ω n) Ω hS
  obtain ⟨g, emb, e⟩ := Pack.Rising.exists_union (α := fun n => S.L (Power Ω n)) ⟨fun n => S.inlFlagMap Ω, fun n => (i n).left⟩
  replace e (n a) : g (n + 1) (S.inl Ω a) = g n a := e n a
  refine ⟨_, _, _, _, inferInstance, ⟨fun n => (· ∈ Set.range (g n)), fun n => (g (n + 1)).comp (S.inrFlagMap (Power Ω n)),
    monotone_nat_of_le_succ fun n _ ⟨a, h⟩ => ⟨_, (e n a).trans h⟩, .of_forall fun n => ⟨⟨⟨⊥, by simp⟩, ⟨⊤, by simp⟩, ?_, ?_⟩, ?_, fun a b => ?_, ?_⟩,
    fun n a => ⟨_, rfl⟩⟩, g, emb, fun w y n => ?_⟩
  · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨_, (emb n).inf a b⟩
  · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨_, (emb n).sup a b⟩
  · exact (Isometry.of_dist_eq (f := g n) fun a b => by
      simp only [GaussianFoundations.dist_eq_rk, ← (emb n).inf, ← (emb n).sup, (emb n).rk_eq]).isClosedEmbedding.isClosed_range
  · exact (congrArg (g (n + 1)) ((i n).right.inf a b)).trans ((emb _).inf ..)
  · rintro _ b ⟨a, rfl⟩
    rw [(emb n).rk_eq, ← e, GaussianFoundations.Flag.Map.comp_apply, ← (emb _).inf, (emb _).rk_eq]
    exact hS a b
  · induction n with
    | zero => exact (GaussianFoundations.Flag.map_zero _).symm
    | succ n ih =>
      rw [Pack.Tower.stack, ih, power, S.oplus_eq_map]; erw [(emb _).map_add]
      exact congrArg₂ _ (GaussianFoundations.Flag.ext fun t => (e n _).symm.trans (congrArg (g (n + 1)) (GaussianFoundations.Flag.map_apply _ (S.inlFlagMap Ω) t).symm))
        (GaussianFoundations.Flag.ext fun t => congrArg (g (n + 1)) (GaussianFoundations.Flag.map_apply ((w n : ℝ) • y : GaussianFoundations.Flag _) _ t).symm)

variable {Ω} {ι α : Type} [Fintype ι] [Nonempty ι] [Fintype α] {μ : α → ℝ}

theorem union_bound {Ψ : Rule N S α} (Φ : IsMean μ Ψ) (ρ : α → N.Flag Ω) (e : ι → α → N.Flag Ω) {K : α → ℝ} {B : ℝ}
    (c : ∀ x a, Capped (e x a)) (few : ∀ a, (Set.range (e · a)).ncard ≤ exp (K a)) (each : ∀ x a, expMoment (ρ a) (e x a) ≤ .ofReal (exp B)) :
    ∃ J, Capped J ∧ (∀ x, Ψ Ω (e x) ≤ J) ∧ expMoment (Ψ Ω ρ) J ≤ .ofReal (exp (∑ a, μ a * K a + B)) := by
  classical
  have mx (a) : ∃ J, Capped J ∧ (∀ x, e x a ≤ J) ∧ expMoment (ρ a) (GaussianFoundations.Flag.shift J (-K a)) ≤ .ofReal (exp B) := by
    obtain ⟨J, c, l, u⟩ := exists_max (ρ a) (s := Finset.univ.image (e · a)) (by simp) (by simpa using (c · a))
    refine ⟨J, c, by simpa using l, ?_⟩
    have card : ((Finset.univ.image (e · a)).card : ℝ) ≤ exp (K a) := le_trans (by simp [← Set.ncard_coe_finset]) (few a)
    have u := u.trans (Finset.sum_le_card_nsmul _ _ (.ofReal (exp B)) (by simpa using (each · a)))
    rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast] at u
    rw [← GaussianFoundations.Flag.shift_zero (ρ a), moment_shift_shift]
    grw [u, card]
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← exp_add]
    simp
  choose J cJ lJ mJ using mx
  refine ⟨Ψ Ω J, Φ.capped cJ, fun x => Φ.mono (lJ · x), ?_⟩
  have u := moment_le_sum Finset.univ Φ.nonneg (Φ.call_le ρ fun a => GaussianFoundations.Flag.shift (J a) (-K a))
  have u := u.trans (Finset.sum_le_sum fun a _ => mul_le_mul_right (mJ a) _)
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun a _ => Φ.nonneg a, Φ.total, ENNReal.ofReal_one, one_mul] at u
  have : Ψ Ω J = GaussianFoundations.Flag.shift (Ψ Ω fun a => GaussianFoundations.Flag.shift (J a) (-K a)) (∑ a, μ a * K a) := by simp [Φ.shift_eq, GaussianFoundations.Flag.shift_shift]
  rw [this, ← GaussianFoundations.Flag.shift_zero (Ψ Ω ρ), moment_shift_shift, sub_zero, exp_add, ENNReal.ofReal_mul (exp_pos _).le]
  gcongr

end

theorem packing_power (ι : Type) [Fintype ι] [Nonempty ι] (q : ℕ) {M w₁ : ℝ} (hM : 2 ≤ M) (hι : log (Fintype.card ι) ≤ M) (pos : 0 < w₁) :
    ∃ w₀ > 0, ∀ {S : System} {Ω : Type} [Finite Ω] [Nonempty Ω] (R : S.Flag Ω) (X : ι → S.Flag Ω) (v H : ℝ), S.Exact → (R ∈ Set.Icc (GaussianFoundations.Flag.const 0) (GaussianFoundations.Flag.const M)) →
      (∀ x, (X x ∈ Set.Icc (GaussianFoundations.Flag.const 0) (GaussianFoundations.Flag.const M))) → (∀ x, GaussianFoundations.Flag.mean (X x) = GaussianFoundations.Flag.mean R) → 0 ≤ v → (∀ x, v - (M ^ 418)⁻¹ ≤ dist R (X x) ^ 2) →
      (∀ (w : ℕ → ℝ) n, (∀ j, w j = 0 ∨ w j ∈ Set.Icc w₀ w₁) → ∃ J, Capped J ∧ (∀ x, power S (fun j => ((w j : ℝ) • X x : GaussianFoundations.Flag _)) n ≤ J) ∧
        expMoment (power S (fun j => ((w j : ℝ) • R : GaussianFoundations.Flag _)) n) J ≤ .ofReal (exp (H + v / 2 * ∑ j ∈ .range n, w j ^ 2))) → Clusters q M⁻¹ (H + 2 * q) R X := by
  have M0 : 0 < M := by linarith
  have M1 := inv_nonneg.2 M0.le
  obtain ⟨w₀, w0, h⟩ := Pack.packing.{0} ι q (M ^ 14) (w₁ * M) (le_trans (by norm_num) (pow_le_pow_left₀ two_pos.le hM 14))
    (hι.trans (le_self_pow₀ (by linarith) (by simp))) (by positivity)
  refine ⟨w₀ * M⁻¹, by positivity, fun {S Ω _ _} R X v H hS cR cX le v0 far union => ?_⟩
  obtain ⟨L, _, _, _, _, T, g, emb, e⟩ := exists_tower Ω hS
  have cap {y : S.Flag Ω} (c : y ∈ Set.Icc (GaussianFoundations.Flag.const 0) (GaussianFoundations.Flag.const M)) : ((M⁻¹ : ℝ) • y : GaussianFoundations.Flag _).LawSupportedIn (.Icc 0 1) := inCap_iff_val.1 (by simpa [M0.ne'] using FiniteCoverTheory.Flags.InCap.dil c M1)
  refine (h _ L T ((M⁻¹ : ℝ) • R : GaussianFoundations.Flag _) (fun x => ((M⁻¹ : ℝ) • X x : GaussianFoundations.Flag _)) (M⁻¹ ^ 2 * v) H (S.total_eq Ω)
    ((g 0).top ▸ ((emb 0).rk_eq ⊤).trans (S.total_eq _)) (cap cR) (fun x => cap (cX x)) (fun x => ?_) (by positivity) (fun x => ?_)
    fun w n hw => ?_).imp fun A ⟨a, b⟩ => ⟨fun i lt => ⟨(a i lt).1, fun x hx y hy => ?_⟩, b⟩
  · rw [GaussianFoundations.Flag.mean_smul _ M1, GaussianFoundations.Flag.mean_smul _ M1, le]
  · rw [← FiniteCoverTheory.Flags.dist_eq_d2, dist_dil M1, mul_pow]
    exact le_trans (le_of_eq (by field_simp)) (mul_le_mul_of_nonneg_left (far x) (sq_nonneg _))
  · have wp (j) : 0 ≤ w j := (hw j).elim (·.ge) (w0.le.trans ·.1)
    obtain ⟨J, c, l, m⟩ := union (fun j => w j * M⁻¹) n fun j => (hw j).imp (by simp +contextual)
      fun h => ⟨mul_le_mul_of_nonneg_right h.1 M1, (mul_inv_le_iff₀ M0).2 h.2⟩
    simp only [e, GaussianFoundations.Flag.smul_smul _ (wp _) M1]
    refine ⟨J.map (g n), let ⟨a, b, c⟩ := c; ⟨a, b, (inCap_iff_val.1 c).map _⟩, fun x => GaussianFoundations.Flag.map_mono _ (l x), ?_⟩
    rw [moment_eq_laplace (capped_power S (fun j => (FiniteCoverTheory.Flags.InCap.capped (FiniteCoverTheory.Flags.InCap.dil cR (mul_nonneg (wp j) M1)))) n) c, ENNReal.ofReal_le_ofReal_iff (exp_pos _).le] at m
    rw [Pack.moment, (emb n).joint, GaussianFoundations.Flag.integral_swap, one_mul]
    convert m using 1
    · simp only [laplace, div_one, neg_one_mul, neg_add_eq_sub]
    · simp only [mul_pow, ← Finset.sum_mul]; congr 1; ring
  · have d := (a i lt).2 x hx y hy
    have k (u) (Y : S.Flag Ω) : Pack.flagInterpolation u ((M⁻¹ : ℝ) • R : GaussianFoundations.Flag _) ((M⁻¹ : ℝ) • Y) = ((M⁻¹ : ℝ) • along u R Y) := by
      rw [along, flag_smul_add, dil_comm M⁻¹, dil_comm M⁻¹]; rfl
    rw [k, k, ← FiniteCoverTheory.Flags.dist_eq_d2, dist_dil M1, inv_mul_le_iff₀ M0] at d
    exact d.trans (le_of_eq_of_le (by field_simp) (inv_anti₀ M0 (le_self_pow₀ (n := 13) (by linarith) (by simp))))

theorem clusters_capped (q : ℕ) (ι : Type) [Fintype ι] [Nonempty ι] {M δ : ℝ} (hM : 2 ≤ M) (hι : log (Fintype.card ι) ≤ M) (δ0 : 0 < δ)
    (δ1 : δ * M ^ 421 ≤ 1) : ∃ (m : ℕ) (s : Fin (m + 1) → ℝ), (∀ j, 1 ≤ s j) ∧ ∀ {N S : System} {α : Type} [Fintype α]
      {μ : α → ℝ} {Λ : ℝ → Rule N S α} {Ω : Type} [Finite Ω] [Nonempty Ω] (ρ : α → N.Flag Ω) (e : ι → α → N.Flag Ω)
      (K : α → ℝ), N.Exact → S.Exact → IsFlow μ Λ → (∀ a, (ρ a ∈ Set.Icc (GaussianFoundations.Flag.const 0) (GaussianFoundations.Flag.const M))) → (∀ x a, (e x a ∈ Set.Icc (GaussianFoundations.Flag.const 0) (GaussianFoundations.Flag.const M))) →
      (∀ x a, GaussianFoundations.Flag.mean (e x a) = GaussianFoundations.Flag.mean (ρ a)) → (∀ x a, dist (ρ a) (e x a) ≤ 1) → (∀ a, (Set.range (e · a)).ncard ≤ exp (K a)) →
      (∀ x, 1 - δ ≤ dist (blend Λ s Ω ρ) (blend Λ s Ω (e x)) ^ 2) →
      Clusters q M⁻¹ (∑ a, μ a * K a + 2 * q) (blend Λ s Ω ρ) fun x => blend Λ s Ω (e x) := by
  have M0 : 0 < M := by linarith
  have δ2 : δ ≤ 1 := (le_mul_of_one_le_right δ0.le (one_le_pow₀ (by linarith only [hM]))).trans δ1
  have δ3 : δ * 2 ^ 3 ≤ (M ^ 418)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by positivity)]
    exact le_trans (by rw [pow_add M 3 418, ← mul_assoc]; gcongr) δ1
  clear δ1
  obtain ⟨w₀, w0, hk⟩ := packing_power ι q hM hι (div_pos δ0 M0)
  generalize (M ^ 418)⁻¹ = γ at δ3 hk
  obtain ⟨m, s, one, hs⟩ := exists_scales (η := δ / 2 * w₀ ^ 2) M0 w0 (by positivity)
  refine ⟨m, s, one, fun {N S α _ μ Λ Ω _ _} ρ e K hN hS f cρ ce le de few far => ?_⟩
  have Φ := f.blend hS one
  refine hk _ _ (1 + 4 * δ) _ hS (Φ.inCap cρ) (fun x => Φ.inCap (ce x)) (by simp [Φ.len_eq, le]) (by positivity)
    (fun x => by linarith only [far x, δ3, δ0]) fun w k hw => ?_
  have wp (j) : 0 ≤ w j ∧ w j * M ≤ δ := by
    rcases hw j with h | h
    · simp [h, δ0.le]
    · exact ⟨w0.le.trans h.1, (le_div_iff₀ M0).1 h.2⟩
  let P (y : N.Flag Ω) := power N (fun j => ((w j : ℝ) • y)) k
  have cd {y : N.Flag Ω} (c : y ∈ Set.Icc (GaussianFoundations.Flag.const 0) (GaussianFoundations.Flag.const M)) (j) : Capped ((w j : ℝ) • y) := (FiniteCoverTheory.Flags.InCap.capped (FiniteCoverTheory.Flags.InCap.dil c (wp j).1))
  have near {C : α → N.Flag Ω} (c : ∀ a, (C a ∈ Set.Icc (GaussianFoundations.Flag.const 0) (GaussianFoundations.Flag.const M))) :
      Near (δ / 2 * ∑ j ∈ .range k, w j ^ 2) (blend Λ s _ fun a => P (C a)) (power S (fun j => ((w j : ℝ) • blend Λ s Ω C)) k) := by
    rw [Φ.power, Finset.mul_sum]
    refine near_power S (fun j => ?_) k
    rcases hw j with h | h
    · simpa [h, Φ.zero] using Near.refl (0 : S.Flag Ω)
    · exact (hs f c (.inr ⟨h.1, by nlinarith only [wp j, hM, δ2]⟩)).mono (by gcongr; exact h.1)
  obtain ⟨J, c, l, u⟩ := union_bound Φ (fun a => P (ρ a)) (fun x a => P (e x a)) (K := K) (B := (1 / 2 + δ) * ∑ j ∈ .range k, w j ^ 2)
    (fun x a => capped_power N (cd (ce x a)) k)
    (fun a => le_trans (Nat.cast_le.2 (Set.range_comp' P _ ▸ Set.ncard_image_le (Set.finite_range _))) (few a)) fun x a => by
      rw [Finset.mul_sum, exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le]
      exact (moment_power_le_prod N hN (cd (cρ a)) (cd (ce x a)) k).trans (Finset.prod_le_prod fun j _ =>
        moment_smul_le_exp (N.total_eq _) (cρ a) (ce x a) (le x a) (de x a) (wp j).1 δ0.le δ2 (wp j).2)
  refine ⟨_, c.shift _, fun x => (near (ce x)).2.trans (shift_mono _ (l x)), (moment_anti_left (le_shift_iff.1 (near cρ).1) _).trans ?_⟩
  rw [moment_shift_shift]
  grw [u]
  rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.2 (by linarith only))

end FiniteCoverTheory.DivisibilityMarkings.Packing
