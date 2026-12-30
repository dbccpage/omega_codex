import Gln.GaussianModel.AllRanks.Base.Systems

namespace Grand.Base
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass.Descent.Counting Filter Topology Finset Real
open Maass hiding Sys
open Maass.Descent (hull degree)
open GaussianFoundations.Integers (constants)

variable {Ω : Lin} [World Ω] {k : SubField Ω} {J : Type*} {φ : Frob Ω} {g : J → Ω.Sub Unit → ℝ} {E I N W Y : Sys Ω} {m t D D' δ ε η : ℝ}

structure Setting (φ : Frob Ω) (k : SubField Ω) (g : J → Ω.Sub Unit → ℝ) : Prop where
  rich : k.Rich
  le : k ≤ constants Ω
  constantsLe : constants Ω ≤ old k
  gauge (j) : IsGauge (constants Ω) ⊤ (g j)
  dense (A : Ω.Sub Unit) {ε : ℝ} : 0 < ε → ∃ B, Bdl B ∧ dist B A ≤ ε ∧ ∃ s, ∀ j, ∀ t > 0, g j (φ.emb t B) ≤ t * s

def Tame (φ : Frob Ω) (g : J → Ω.Sub Unit → ℝ) (N : Sys Ω) : Prop := N ∈ finite Ω ∧ ∃ s ≥ 0, ∀ j, ∀ t > 0, size (g j) (φ.flow t N) ≤ t * s

theorem harm_mul_le (r : (constants Ω).Rich) (M N : Sys Ω) : harm (systemProfile (M * N)) ≤ harm (systemProfile M) :=
  intervalIntegral.integral_mono_on zero_le_one ((profile_profile _).integrable_harm le_rfl zero_le_one) ((profile_profile _).integrable_harm le_rfl zero_le_one)
    fun x ⟨p, _⟩ => by linear_combination 2 * x * sysProfile_le_mul r (inv_nonneg.2 p) M N

theorem efficient_of_entropy (r : (constants Ω).Rich) (z : 0 < δ) (z1 : δ ≤ 1) (p : 0 < t) (l : t ≤ δ) (d : 0 < D) (b : IsBlock t D' I.kernel)
    (le : D + t / δ ≤ D') (two : 2 ≤ m * D) (yom : m * D * harm (systemProfile (Y * I)) ≤ 1) (ent : sent (Y * I * W) < log (m * D) + δ ^ 4 / 256)
    (near : ∀ u ≥ 0, systemProfile (Y * I * N) u ≤ systemProfile (Y * I * W) u + δ ^ 2 / 4 * u) : Efficient 1 m δ (Y * N).kernel := by
  have pos := two_pos.trans_le two
  have J (M : Sys Ω) (a : m * D * harm (systemProfile M) ≤ 1) (b : sent M < log (m * D) + δ ^ 4 / 256) :=
    ((profile_profile M.kernel).jensen (one_le_two.trans two)).2 (δ ^ 2 / 4) two (by positivity) (by nlinarith) (by unfold systemProfile sent entropy at *; linarith)
  have lo := (J _ yom ((sent_le_mul r _ W).trans_lt ent)).1.trans (sysProfile_le_mul r pos.le _ N)
  have hi := (near _ (by positivity)).trans (add_le_add (J _ ((mul_le_mul_of_nonneg_left (harm_mul_le r _ W) pos.le).trans yom) ent).2 le_rfl)
  obtain ⟨B, is, i⟩ := I.exists_indep (Y * N).kernel
  rw [mul_right_comm Y, sysProfile_eq_profile ((Sys.is_kernel _).mul is i)] at lo hi
  generalize (Y * N).kernel = A at *
  obtain ⟨K, k⟩ : ∃ K, IsMinimiser (constants Ω) ((1 + δ) * (m * D)) ⊤ (A ⊔ B) K := ⟨_, isMinimiser (Class.top _) (by positivity) _⟩
  refine ⟨t, p, by linarith, D, d, B, K, i, is.ne_top, isEven_of_isBlock (of_is I.is_kernel is IsBlock.perm b) p le, by rwa [div_one, mul_assoc], ?_⟩
  have a := (k.tangent pos.le).trans (add_le_add (unnormalisedHull_mono (Λ' := 2 * (m * D)) k.nonneg (by nlinarith) le_rfl le_rfl) le_rfl)
  have r0 := sub_nonneg.2 (rk_le_one (A ⊔ B))
  rw [← hull_eq, ← hull_eq, ← mul_profile _ pos.le, ← mul_profile _ (by positivity)] at a
  exact le_of_mul_le_mul_left (by linear_combination a + (1 - rk (A ⊔ B)) * (lo + hi)) (mul_pos z pos)

namespace Setting
variable (h : Setting φ k g)
include h

theorem rich_constants : (constants Ω).Rich := h.rich.hasPackingsAndSwaps_of_le_of_le h.le h.constantsLe

theorem tame_of {B : Ω.Sub Unit} {s : ℝ} (a : N.Is B) (b : Bdl B) (l : ∀ j, ∀ t > 0, g j (φ.emb t B) ≤ t * s) : Tame φ g N := by
  have := target_pos.2 a.ne_top
  refine ⟨(bounded_kernel_iff a).2 b, |s| / (1 - rk B), by positivity, fun j t p => ?_⟩
  grw [size_eq (φ.is_flow t a) (h.gauge j), Emb.rk_eq, l j t p, ← le_abs_self, mul_div_assoc]

theorem tame_mul : Tame φ g N → Tame φ g W → Tame φ g (N * W) := fun ⟨a, s, p, l⟩ ⟨b, s', p', l'⟩ =>
  ⟨mul_mem a b, s + 2 * s', by positivity, fun j t p => by rw [map_mul]; linarith [size_mul (h.gauge j) (φ.flow t N) (φ.flow t W), l j t p, l' j t p]⟩

theorem exists_cover (𝒱 : Finset (Sys Ω)) (p : 0 < ε) : ∃ W, Tame φ g W ∧ ∀ V ∈ 𝒱, ∀ M, ∀ u ≥ 0, systemProfile (M * V) u ≤ systemProfile (M * W) u + ε * u := by
  induction 𝒱 using Finset.cons_induction with
  | empty => exact ⟨1, h.tame_of (s := 0) Sys.is_one (Class.bot _) fun j => by simp [(h.gauge j).bot], by simp⟩
  | cons V 𝒱 _ ih =>
    obtain ⟨W, w, l⟩ := ih
    have r := target_pos.2 V.is_kernel.ne_top
    obtain ⟨B, b, d, s, t⟩ := h.dense V.kernel (lt_min (half_pos r) (half_pos (mul_pos p r)))
    rw [le_min_iff] at d
    have is := Sys.is_of (A := B) (target_pos.1 (by linarith [le_of_abs_le (abs_rk_sub_le B V.kernel)]))
    refine ⟨_, h.tame_mul w (h.tame_of is b t), (forall_mem_cons _ _).2 ⟨fun M u z => ?_, fun V m M u z => ?_⟩⟩
    · grw [sysProfile_mul_le_add_of_near (ε := ε) V.is_kernel is (by linarith) z, mul_comm W, ← mul_assoc, ← sysProfile_le_mul h.rich_constants z _ W]
    · grw [l V m M u z, ← mul_assoc, ← sysProfile_le_mul h.rich_constants z (M * W)]

theorem exists_efficient (tame : Tame φ g N) (d0 : 0 < sdeg N) (z : 0 < δ) (z1 : δ ≤ 1) (η0 : 0 < η) (𝒱 : Finset (Sys Ω)) : ∃ n > 0, ∃ t > 0, ∃ ν₀,
    t ≤ δ ^ 2 / 2 ∧ φ.block N 1 n ∈ finite Ω ∧ sdeg (φ.block N 1 n) = 1 ∧ IsBlock t (1 - δ / 2) (φ.block N 1 n).kernel ∧
      ∀ j, ∃ ν ≤ ν₀, ∃ Z a C, ∃ Y : Sys Ω, ∃ m ≥ 1, Layer k ν Z a C ∧ Y.Is (a ⊔ C) ∧ burden (g j) ν Z a ≤ η * (rk Z - rk a) ∧ sdeg Y + t ≤ δ / 2 ∧
        m * (sdeg Y + t) ≤ ν ∧ ∀ V ∈ 𝒱, Efficient 1 m δ (Y * (φ.block N 1 n * V)).kernel := by
  have r := h.rich_constants
  obtain ⟨fin, s, s0, sN⟩ := tame
  obtain ⟨γ, γ0, eγ⟩ : ∃ γ > 0, δ ^ 4 / 256 = 20 * γ := ⟨δ ^ 4 / 256 / 20, by positivity, by ring⟩
  have γδ : γ ≤ δ / 20 := by linarith [pow_le_of_le_one z.le z1 four_ne_zero]
  obtain ⟨c, c0, layer⟩ := exists_layer h.rich h.le h.constantsLe γ0
  obtain ⟨κ, κ0, eκ⟩ : ∃ κ ≥ 0, 2 * s / sdeg N * (1 + 2 * γ) = κ := ⟨_, by positivity, rfl⟩
  obtain ⟨d, d0', dδ, dκ⟩ := ((eventually_le_nhds (show 0 < δ / 8 by positivity)).and
    ((Continuous.tendsto' (f := fun d => 2 * (κ * d)) (by fun_prop) 0 0 (by simp)).eventually_lt_const (mul_pos c0 η0))).exists_gt
  obtain ⟨t, t0, et⟩ : ∃ t > 0, t = γ * (γ * d / 2) := ⟨_, by positivity, rfl⟩
  have γd := mul_pos γ0 d0'
  have tγ : t / γ = γ * d / 2 := by rw [et]; field_simp
  have td : t ≤ γ * d / 2 := et.trans_le (mul_le_of_le_one_left (by positivity) (by linarith))
  have tδ : t ≤ δ ^ 2 / 2 := td.trans (by rw [sq]; gcongr <;> linarith)
  obtain ⟨n, n0, finE, degE, blockE⟩ := (φ.eventually_block fin d0 one_pos t0 (sub_lt_self 1 (half_pos z))).exists
  obtain ⟨W, tW, cover⟩ := h.exists_cover 𝒱 (show 0 < δ ^ 2 / 4 by positivity)
  obtain ⟨finW, s', s0', sW⟩ := h.tame_mul ⟨finE, _, by positivity, fun j _ => φ.size_block d0 one_pos (h.gauge j) n0 (sN j)⟩ tW
  refine ⟨n, n0, t, t0, ?_⟩
  generalize φ.block N 1 n = E at *
  have lim (a b : ℝ) : Tendsto (fun θ => (a + θ * b) / (1 - θ)) (𝓝 0) (𝓝 a) := by
    simpa using ContinuousAt.tendsto (f := fun θ => (a + θ * b) / (1 - θ)) (x := 0) (by fun_prop (disch := simp))
  obtain ⟨θ, θ0, θ8, θd, θs⟩ := ((eventually_le_nhds (show (0 : ℝ) < 1 / 8 by simp)).and <|
    ((lim ((1 + 2 * γ) * d) (sdeg (E * W))).eventually_le_const (u := (1 + 3 * γ) * d) (by linarith)).and <|
      ((lim (κ * d) (2 * s')).const_mul 2).eventually_le_const dκ).exists_gt
  have θ1 : θ < 1 := by linarith
  obtain ⟨D, D0, rfl⟩ : ∃ D > 0, θ * D = d := ⟨d / θ, by positivity, by field_simp⟩
  have γD := mul_pos γ0 D0
  have D1 : 0 < (1 + 2 * γ) * D := by positivity
  obtain ⟨n', n0', finI, degI, blockI⟩ := (φ.eventually_block (c := (1 + γ) * D) fin d0 D1 t0 (by linarith)).exists
  have sI (j t) (p : 0 < t) := φ.size_block d0 D1 (h.gauge j) n0' (sN j) p
  generalize φ.block N ((1 + 2 * γ) * D) n' = I at *
  obtain ⟨i, slow⟩ := φ.exists_slow θ0 θ1 (mul_mem finI finW) γ0
  obtain ⟨finX, degX⟩ := φ.systemDeg_tower θ0 θ1 (mul_mem finI finW) i
  have sX (j) := φ.size_tower (N := I * (E * W)) (s := κ * D + 2 * s') θ0 θ1 (h.gauge j) (by positivity) (fun t p => by
    rw [map_mul, ← eκ]; linarith [size_mul (h.gauge j) (φ.flow t I) (φ.flow t (E * W)), sI j t p, sW j t p]) i
  generalize φ.tower (I * (E * W)) θ i = X at *
  replace degX : sdeg X / (θ * D) ≤ 1 + 3 * γ := (div_le_iff₀ d0').2 (by rw [systemDeg_mul finI finW, degI] at degX; linear_combination degX + θd)
  obtain ⟨Q, isQ, iQ⟩ := (I * (E * W)).exists_indep X.kernel
  obtain ⟨ν₀, layer⟩ := layer finX X.is_kernel.ne_top isQ.ne_top iQ d0'
  refine ⟨ν₀, tδ, finE, degE, blockE, fun j => ?_⟩
  obtain ⟨ν, le, Z, a, C, L, i, good⟩ := layer ((h.gauge j).smul (inv_pos.2 η0).le) (by
    rw [inv_mul_le_iff₀ η0, ← mul_assoc, ← div_le_iff₀ (target_pos.2 X.is_kernel.ne_top), ← size]; linear_combination sX j + θs)
  obtain ⟨Y, isY⟩ : ∃ Y : Sys Ω, Y.Is (a ⊔ C) := ⟨_, Sys.is_of L.ne_top⟩
  have bY := Bdl.sup L.bdl L.neutral.1
  have dY := systemDeg_nonneg ((bounded_kernel_iff isY).2 bY)
  have ν0 := one_pos.trans_le L.one_le
  have σ0 := L.pos
  have b0 := L.burden_nonneg (h.gauge j)
  rw [← sent_eq (isY.mul isQ i), ← sent_eq (X.is_kernel.mul isQ iQ), ← sent, ← sdeg, ← systemDeg_eq isY bY, ← mul_assoc Y,
    show burden (fun A => η⁻¹ * g j A) ν Z a / (rk Z - rk a) = burden (g j) ν Z a / (η * (rk Z - rk a)) by unfold burden; field_simp] at good
  obtain ⟨x, x0, ex⟩ : ∃ x > 0, sdeg Y + (t + t / γ) = x * (θ * D) := ⟨_, by positivity, (div_mul_cancel₀ _ d0'.ne').symm⟩
  obtain ⟨m, m0, em⟩ : ∃ m > 0, ν = m * (x * (θ * D)) := ⟨_, by positivity, (div_mul_cancel₀ _ (by positivity)).symm⟩
  have yom : m * D * harm (systemProfile (Y * I)) ≤ 1 := by
    obtain ⟨B, is, i⟩ := I.exists_indep (a ⊔ C)
    grw [sysProfile_eq_profile (isY.mul is i), yomdin bY (of_is I.is_kernel is IsBlock.perm blockI) i L.ne_top is.ne_top t0 D0 γ0 L.one_le L.above]
    rw [← systemDeg_eq isY bY, ex, em]; exact le_of_eq (by field_simp)
  have lo : log (m * D) ≤ sent (Y * I * (E * W)) := le_trans (by
    obtain l | l := le_total (m * D) 1
    · exact (log_le_log (by positivity) l).trans ((above_one _).le_entropy (Sys.is_kernel _).ne_top le_rfl)
    · have := ((profile_profile (Y * I).kernel).jensen l).1
      rw [systemProfile] at yom; rw [sent, entropy]; linarith) (sent_le_mul r (Y * I) _)
  have logs : log ν = log (m * D) + log x + log θ := by rw [← log_mul (by positivity) x0.ne', ← log_mul (by positivity) θ0.ne', em]; congr 1; ring
  have near : x - γ ≤ sdeg Y / (θ * D) := (le_div_iff₀ d0').2 (by linarith)
  have b1 : 0 ≤ burden (g j) ν Z a / (η * (rk Z - rk a)) := by positivity
  have l₁ := log_le_sub_one_of_pos x0
  have l₂ := log_div x0.ne' two_ne_zero ▸ log_le_sub_one_of_pos (half_pos x0)
  have x4 : x ≤ 4 := by linarith [log_le_sub_one_of_pos two_pos]
  have xd : x * (θ * D) ≤ δ / 2 := by grw [x4]; linarith
  refine ⟨ν, le, Z, a, C, Y, m, L.one_le.trans (em.trans_le (mul_le_of_le_one_right m0.le (by linarith))), L, isY, (div_le_one (by positivity)).1 (by linarith),
    by linarith, em ▸ mul_le_mul_of_nonneg_left (by linarith) m0.le, fun V v => ?_⟩
  refine efficient_of_entropy (W := E * W) r z z1 t0 (by linarith) D0 blockI ?_ ?_ yom (by linarith) fun u p => by
    simpa only [mul_assoc] using cover V v (Y * I * E) u p
  · have : t / δ ≤ t / γ := by gcongr; linarith
    linarith [mul_le_mul_of_nonneg_left θ8 γD.le]
  · have : x * θ ≤ 1 / 2 := by grw [x4]; linarith
    linear_combination 2 * (L.one_le + em + m * D * this)

end Setting
end Grand.Base
