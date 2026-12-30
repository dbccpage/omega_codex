import Gln.GaussianModel.FormsAsCovers.Correspondence.Recurrences.FlowRecurrence
import Gln.GaussianModel.Foundations.CompactLieGroups.Basic
noncomputable section
namespace FormsAsCovers.Close.Span
open GaussianFoundations Filter Topology Polynomial
open GaussianFoundations.Ideles (Place pnorm DegOne)
variable {F : Type} [Field F] [NumberField F] {Y Z : Flow} (R : Recurrence F) {Fr : DegOne F → Z} {ε : ℝ}

theorem move_le {ι : Type*} {g : Z} {n : ℕ} {δ : ℝ} {μ : ι → Circle} (near : ∀ i, ‖(μ i : ℂ) ^ n - 1‖ ≤ δ) (s : Finset ι) {f : Z → ℂ} {B : ℝ}
    (h : aeval (act g) (∏ i ∈ s, (X - C (μ i : ℂ))) f = 0) (b : ∀ k : ℕ, ‖f (g ^ k)‖ ≤ B) : ‖f (g ^ n) - f 1‖ ≤ (2 ^ s.card - 1) * δ * B := by
  induction s using Finset.cons_induction generalizing f B with
  | empty => simp at h; simp [h]
  | cons i s _ ih =>
    refine drift_le (a := fun k => f (g ^ (n * k))) (ν := μ i ^ n) (by simp) (fun _ => b _) fun k => ?_
    obtain ⟨Q, e⟩ := sub_dvd_pow_sub_pow X (C (μ i : ℂ)) (n * k)
    have v : aeval (act g) (X ^ (n * k) - C (μ i : ℂ) ^ (n * k)) f = fun σ => f (g ^ (n * k) * σ) - (μ i : ℂ) ^ (n * k) * f σ := by
      rw [← C_pow, map_sub, aeval_C, aeval_X_pow]; ext; simp [-map_pow]
    have := ih (f := aeval (act g) (X ^ (n * k) - C (μ i : ℂ) ^ (n * k)) f) (B := B + B)
      (by rw [← Module.End.mul_apply, ← map_mul, e, ← mul_assoc, mul_comm _ Q, mul_comm _ (X - _), map_mul, Module.End.mul_apply,
        ← Finset.prod_cons (f := fun i => X - C (μ i : ℂ)) ‹_›, h, map_zero])
      fun j => by rw [v]; exact norm_sub_le_of_le (pow_add g .. ▸ b _) (by simpa using b j)
    rw [v] at this
    convert norm_sub_le_of_le this (norm_mul_le_of_le (near i) (b (n * k))) using 1
    · congr 1; simp only [mul_add, mul_one, pow_add g]; ring
    · rw [Finset.card_cons]; ring

variable (Fr) in
def small (ε : ℝ) : Set Z := {η | Z.pos η = 0 ∧ ∀ f ∈ space R Fr, ∀ B, (∀ g, Z.pos g = 0 → ‖f g‖ ≤ B) → ‖f η - f 1‖ ≤ ε * B}

theorem isCompact_small : IsCompact (small R Fr ε) := by
  simp only [small, Set.ofPred_and, Set.ofPred_forall]
  exact Z.isCompact_ker.inter_right <| isClosed_iInter fun f => isClosed_iInter fun m => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le (m.1.sub continuous_const).norm continuous_const

theorem inv_mul_small {a b : Z} (h : a ∈ small R Fr (ε / 2)) (k : b ∈ small R Fr (ε / 2)) : a⁻¹ * b ∈ small R Fr ε := by
  refine ⟨by simp [h.1, k.1], fun f m B l => ?_⟩
  have l (g) (p : Z.pos g = 0) : ‖act a⁻¹ f g‖ ≤ B := l _ (by simp [h.1, p])
  convert norm_sub_le_of_le (k.2 _ (act_mem m _) B l) (h.2 _ (act_mem m _) B l) using 1
  · simp
  · ring

variable (c : IsChebotarev Fr)
include c

theorem exists_pow_small (p : 0 < ε) : ∃ N : Finset ℕ+, ∀ g, Z.pos g = 0 → ∃ k ∈ N, g ^ (k : ℕ) ∈ small R Fr ε := by
  obtain ⟨δ, d, lt⟩ := exists_pos_mul_lt p (2 ^ R.degree - 1)
  obtain ⟨N, h⟩ := exists_pow_bound (U := {μ : Fin R.degree → Circle | ∀ i, ‖(μ i : ℂ) - 1‖ ≤ δ}) <| eventually_all.2 fun i =>
    (Continuous.tendsto' (by fun_prop) _ 0 (by simp)).eventually_le_const d
  refine ⟨N, fun g z => ?_⟩
  obtain ⟨μ, r⟩ := exists_roots R c g
  obtain ⟨k, m, near⟩ := h μ
  refine ⟨k, m, by simp [z], fun f m B l => (move_le (δ := δ) (by simpa using near) _ (r f m) fun _ => l _ (by simp [z])).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by simpa using lt.le) ((norm_nonneg _).trans (l g z))

theorem eventually_small (π : Z.Hom Y) (lie : Y.Lie) (p : 0 < ε) : ∀ᶠ y in 𝓝 1, ∃ η ∈ small R Fr ε, π η = Y.phase y := by
  have : Lie.IsLie Y := ⟨lie⟩
  obtain ⟨N, h⟩ := exists_pow_small R c (half_pos p)
  obtain ⟨g, n⟩ := exists_nhds_of_pow (G := Y.ker) (N := N)
    (((isCompact_small R (Fr := Fr) (ε := ε / 2)).image (map_continuous π)).isClosed.preimage continuous_subtype_val) fun y => by
      obtain ⟨g, e⟩ := π.surjective y
      obtain ⟨k, a, b⟩ := h g (by simp [← π.pos_map, e])
      exact ⟨k, a, _, b, by simp [e]⟩
  obtain ⟨a, m, e⟩ := mem_of_mem_nhds n
  filter_upwards [(by fun_prop : Continuous fun y => g * Zeros.toKer Y y).tendsto' 1 g (by simp) n] with y ⟨b, k, d⟩
  exact ⟨_, inv_mul_small R m k, by simp [e, d, Zeros.coe_toKer]⟩

theorem exists_times : ∃ T : Finset ℝ, ∀ f ∈ space R Fr, (∀ t ∈ T, f (Z.real t) = 0) → ∀ t, f (Z.real t) = 0 := by
  obtain ⟨H, h, -, k⟩ := exists_kills R c (Z.real √2)
  obtain ⟨Q, q, -, l⟩ := exists_kills R c (Z.real 1)
  have e (n : ℤ) (t : ℝ) : Z.real (n * t) = Z.real t ^ n := by rw [← zsmul_eq_mul]; exact Z.realHom.map_zpow (.ofAdd t) n
  refine ⟨.image₂ (fun i j : ℕ => i * √2 + j * 1) (.Iic H.natDegree) (.Iic Q.natDegree), fun f m z =>
    mem_of_irrational (a := √2) (b := 1) (isClosed_eq (m.1.comp Z.continuous_real) continuous_const) (by simpa using irrational_sqrt_two) fun a b => ?_⟩
  have : f (_ * 1) = 0 := (k f m).two (l f m) h q (LinearMap.ker (.proj 1)) (fun i x j y => show f (_ * 1) = 0 by
    rw [mul_one, ← Z.real_nat_mul, ← Z.real_nat_mul, ← Z.real_add]
    exact z _ (Finset.mem_image₂_of_mem (Finset.mem_Iic.2 x) (Finset.mem_Iic.2 y))) a b
  rwa [mul_one, ← e, ← e, ← Z.real_add] at this

theorem eventually_real (p : 0 < ε) : ∀ᶠ t in 𝓝 0, ∀ f ∈ space R Fr, (∀ s, |s| ≤ 1 → ‖f (Z.real s)‖ ≤ 1) → ‖f (Z.real t) - f 1‖ ≤ ε := by
  obtain ⟨T, h⟩ := exists_times R c
  let W := (space R Fr).map (LinearMap.funLeft ℂ ℂ Z.real)
  have fg : W.FG := Module.Finite.iff_fg.1 <| .of_injective (LinearMap.funLeft ℂ ℂ (Subtype.val : T → ℝ) ∘ₗ W.subtype) <| by
    rw [injective_iff_map_eq_zero]
    rintro ⟨_, f, m, rfl⟩ z
    exact Subtype.ext (funext (h f m fun t k => congrFun z ⟨t, k⟩))
  obtain ⟨N, e, ce, k⟩ := exists_sample (fun (f : space R Fr) (t : Set.Icc (-1 : ℝ) 1) => f.1 (Z.real t)) (fun f => f.2.1.comp (by fun_prop))
    (fg.map (LinearMap.funLeft ℂ ℂ Subtype.val)) fun f => ⟨_, ⟨f, f.2, rfl⟩, rfl⟩
  rw [← map_nhds_subtype_coe_eq_nhds (p := (· ∈ Set.Icc (-1 : ℝ) 1)) (by simp) (Icc_mem_nhds (by simp) one_pos), eventually_map]
  filter_upwards [eventually_sample ce _ p] with t l f m b
  have := (l fun n => f (Z.real n)).trans <| mul_le_of_le_one_left p.le <| (pi_norm_le_iff_of_nonneg zero_le_one).2 fun n => b _ (abs_le.2 n.1.2)
  rwa [← k ⟨f, m⟩, ← k ⟨f, m⟩, Z.real_zero] at this

theorem exists_points (lie : Z.Lie) : ∃ N : Finset Z, ∀ f ∈ space R Fr, (∀ n ∈ N, f n = 0) → ∀ g, Z.pos g = 0 → f g = 0 := by
  obtain ⟨N, sub, h⟩ := Z.isCompact_ker.elim_nhds_subcover (fun n => {g | Z.phase (n⁻¹ * g) ∈ small R Fr (1 / 2)}) fun n _ =>
    (((continuous_const_mul n⁻¹).tendsto' n 1 (by simp)).eventually (eventually_small R c (.id Z) lie one_half_pos)).mono
      fun _ ⟨_, a, b⟩ => b ▸ a
  refine ⟨N, fun f m z g p => ?_⟩
  obtain ⟨x, q : Z.pos x = 0, top⟩ := Z.isCompact_ker.exists_isMaxOn ⟨g, p⟩ m.1.norm.continuousOn
  obtain ⟨n, a, b⟩ := Set.mem_iUnion₂.1 (h q)
  have r : Z.pos n = 0 := sub n a
  have := b.2 _ (act_mem m n) ‖f x‖ fun g p => top (a := n * g) (by simp [r, p])
  simp [Flow.phase_apply, q, r, z n a] at this
  exact norm_le_zero_iff.1 (le_trans (b := ‖f x‖) (top p) (by linarith))

theorem finiteDimensional (lie : Z.Lie) : FiniteDimensional ℂ (space R Fr) := by
  obtain ⟨T, h⟩ := exists_times R c
  obtain ⟨N, k⟩ := exists_points R c lie
  refine .of_injective (LinearMap.funLeft ℂ ℂ (fun p : T × N => Z.real p.1 * p.2) ∘ₗ (space R Fr).subtype) <|
    (injective_iff_map_eq_zero _).2 fun f z => Subtype.ext <| funext fun σ => ?_
  simpa using h _ (right_mem f.2 (Z.phase σ)) (fun t a => k _ (act_mem f.2 (Z.real t)) (fun n b => congrFun z (⟨t, a⟩, ⟨n, b⟩)) _ (Z.pos_phase σ)) (Z.pos σ)
end FormsAsCovers.Close.Span
