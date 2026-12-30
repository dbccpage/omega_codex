import Gln.GaussianModel.AllRanks.SmallDirections.FarFrequencyMean
import Gln.GaussianModel.AllRanks.SmallDirections.ChebyshevMean
import Gln.GaussianModel.AllRanks.SmallDirections.TranslationNorm
noncomputable section
namespace Grand.Theta
open Filter Topology MeasureTheory 𝔸 Scalar Test ComplexConjugate BoundedContinuousFunction
variable {n N : ℕ} {c : ℝ} {S : Test (Fin n) ℂ}

abbrev Banach (n : ℕ) := ((Fin n → 𝔸) →ᵇ ℂ) × ((Fin n → 𝔸) →ᵇ ℂ)

@[fun_prop] theorem continuous_weight : Continuous (weight (n := n)) := .rpow_const (by fun_prop) fun _ => .inl (by positivity)

def weigh : Test (Fin n) ℂ →ₗ[ℂ] (Fin n → 𝔸) →ᵇ ℂ where
  toFun S := .ofNormedAddCommGroup (fun x => S x / weight x) (S.continuous.div (by fun_prop) (by simp [(weight_pos _).ne'])) (decay S) fun x => by
    simpa [abs_of_pos (weight_pos x), div_le_iff₀ (weight_pos x)] using norm_le_decay S x
  map_add' _ _ := BoundedContinuousFunction.ext fun _ => add_div ..
  map_smul' _ _ := BoundedContinuousFunction.ext fun _ => mul_div_assoc ..

def embed : Test (Fin n) ℂ →ₗ[ℂ] Banach n := weigh.prod (weigh ∘ₗ transform)

theorem embed_fst (S : Test (Fin n) ℂ) (x) : (embed S).1 x = S x / weight x := rfl
theorem embed_snd (S : Test (Fin n) ℂ) (x) : (embed S).2 x = transform S x / weight x := rfl

theorem norm_embed_le_iff : ‖embed S‖ ≤ c ↔ ∀ x, ‖S x‖ ≤ c * weight x ∧ ‖transform S x‖ ≤ c * weight x := by
  simp [norm_prod_le_iff, norm_le_of_nonempty, embed_fst, embed_snd, forall_and, abs_of_pos (weight_pos _), div_le_iff₀ (weight_pos _)]

theorem le_embed (S : Test (Fin n) ℂ) (x) : ‖S x‖ ≤ ‖embed S‖ * weight x ∧ ‖transform S x‖ ≤ ‖embed S‖ * weight x := norm_embed_le_iff.1 le_rfl x

theorem embed_smul (t : ℝ) (S : Test (Fin n) ℂ) : embed (t • S) = t • embed S := embed.map_smul_of_tower t S

theorem weight_le (p : 0 ≤ c) (a x : Fin n → 𝔸) :
    c * weight (x - a) ≤ (1 + ‖real a‖) ^ (n + 1) * c * weight x ∧ c * weight x ≤ (1 + ‖real a‖) ^ (n + 1) * c * weight x := by
  have := weight_pos x; have q := weight_pos a
  refine ⟨?_, by gcongr; exact le_mul_of_one_le_left p (one_le_pow₀ (by simp))⟩
  have h := weight_mul_le (x - a) a
  rw [sub_add_cancel] at h
  grw [← inv_weight_le, ← h]; exact le_of_eq (by field_simp)

theorem norm_embed_translate (a) (S : Test (Fin n) ℂ) : ‖embed (translate a S)‖ ≤ (1 + ‖real a‖) ^ (n + 1) * ‖embed S‖ := norm_embed_le_iff.2 fun x =>
  have h := weight_le (norm_nonneg (embed S)) a x
  ⟨(le_embed S _).1.trans h.1, by simpa [transform_translate] using (le_embed S _).2.trans h.2⟩

theorem norm_embed_modulate (a) (S : Test (Fin n) ℂ) : ‖embed (modulate a S)‖ ≤ (1 + ‖real a‖) ^ (n + 1) * ‖embed S‖ := norm_embed_le_iff.2 fun x =>
  have h := weight_le (norm_nonneg (embed S)) a x
  ⟨by simpa using (le_embed S _).1.trans h.2, transform_modulate a S ▸ (le_embed S _).2.trans h.1⟩

theorem continuous_embed (S : Test (Fin n) ℂ) : Continuous fun a => embed (translate (-a) S) := by
  have k (φ : Test (Fin n) ℝ) : Continuous fun a => embed (toComplex (translate a φ)) := continuous_iff_continuousAt.2 fun a =>
    tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero (by simp) (fun b => by
      rw [← map_sub, ← map_sub]
      exact norm_embed_le_iff.2 fun x => have := weight_pos x; ⟨by grw [toComplex_apply, Complex.norm_real, norm_le_decay, decay_le_cheb],
        by grw [← hat_eq, norm_le_decay, decay_hat_le]⟩) (tendsto_cheb_translate φ a)
  refine (((k (Test.map Complex.reCLM S)).add ((k (Test.map Complex.imCLM S)).const_smul Complex.I)).comp continuous_neg).congr fun a => ?_
  simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply]
  rw [← map_smul, ← map_add]; exact congrArg _ (Test.ext fun x => by simp [Complex.ext_iff])

def check : Test (Fin n) ℝ →ₗ[ℝ] Test (Fin n) ℂ := reflect ∘ₗ hat

@[simp] theorem transform_check (σ : Test (Fin n) ℝ) : transform (check σ) = toComplex σ := transform_reflect_transform _

theorem level_check (σ : Test (Fin n) ℝ) : (check σ).level ∣ σ.level := (level_reflect_dvd _).trans ((level_transform_dvd _).trans (level_map_dvd ..))

def realPartWave (ξ : Fin n → 𝔸) : Test (Fin n) ℂ →ₗ[ℝ] Test (Fin n) ℝ := Test.map Complex.reCLM ∘ₗ (modulate (-ξ)).restrictScalars ℝ

theorem wavy_apply_eq_re_conj_psi_mul (ξ) (S : Test (Fin n) ℂ) (x) : realPartWave ξ S x = (conj (psi (ξ ⬝ᵥ x) : ℂ) * S x).re := by
  rw [← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, ← neg_dotProduct]; rfl

theorem mirror_translate (ξ) (σ : Test (Fin n) ℝ) : mirror (translate (-ξ) σ) = realPartWave ξ (check σ) := Test.ext fun x => by
  rw [mirror_apply, wavy_apply_eq_re_conj_psi_mul, show toComplex (translate (-ξ) σ) = Test.translate (-ξ) (toComplex σ) from rfl, transform_translate, neg_neg,
    show check σ x = _ from (reflect_apply ..).trans (conj_transform σ x).symm, ← map_mul, Complex.conj_re]; rfl

theorem abs_wavy_le_and_norm_hat_wavy_le (ξ) (S : Test (Fin n) ℂ) (x) : |realPartWave ξ S x| ≤ ‖S x‖ ∧ ‖hat (realPartWave ξ S) x‖ ≤ ‖transform S (ξ + x)‖ + ‖transform S (ξ - x)‖ := by
  refine ⟨by grw [wavy_apply_eq_re_conj_psi_mul, Complex.abs_re_le_norm]; simp, ?_⟩
  have e (S : Test (Fin n) ℂ) : 2 * hat (Test.map Complex.reCLM S) x = transform S x + conj (transform S (-x)) := by
    conv_rhs => rw [show S = toComplex (Test.map Complex.reCLM S) + Complex.I • toComplex (Test.map Complex.imCLM S) from
      Test.ext fun x => by simp [Complex.ext_iff]]
    simp [conj_transform, hat_eq]; ring
  have := (congrArg (‖·‖) (e (modulate (-ξ) S))).trans_le (norm_add_le ..)
  simp only [transform_modulate, Test.translate_apply, sub_neg_eq_add, neg_add_eq_sub, norm_mul, Complex.norm_conj, add_comm x] at this
  exact (le_mul_of_one_le_left (norm_nonneg _) (by simp)).trans this

theorem exists_factor [NeZero n] {C h} (k : IsChebyshev (n := n) C h) (z : N ≠ 0) : ∃ (γ : (Fin n → 𝔸) → ℝ) (s : ℝ), (∀ ξ, 0 ≤ γ ξ) ∧ (farMean n).Le γ s ∧
    (∀ R M, M ≠ 0 → ∃ b, ∀ ξ ∈ Scalar.box n R M, γ ξ ≤ b) ∧ ∀ ξ S, S.level ∣ N → h (realPartWave ξ S) ≤ γ ξ * ‖embed S‖ := by
  obtain ⟨A, A0, le⟩ := IsChebyshev.exists_le n
  have C0 := k.1
  have best {α : Type} (p : α → Prop) (f : α → ℝ) (a) (m : p a) (b) (l : ∀ a, p a → f a ≤ b) : ∃ a, p a ∧ ∀ a', p a' → f a' ≤ f a + 1 := by
    obtain ⟨_, ⟨a, m, rfl⟩, lt⟩ := exists_lt_of_lt_csSup (s := f '' {a | p a}) ⟨_, a, m, rfl⟩ (sub_one_lt _)
    exact ⟨a, m, fun a' m => by linarith [le_csSup (s := f '' {a | p a}) ⟨b, Set.forall_mem_image.2 l⟩ ⟨a', m, rfl⟩]⟩
  choose t t0 top using fun φ : Test (Fin n) ℝ => best (0 < ·) (fun t : ℝ => h (t • φ) / t) 1 one_pos _ fun t p => (div_le_iff₀ p).2 <|
    (le k _ φ.level_ne_zero _ (level_smul_dvd t φ)).trans_eq (by rw [map_smul_eq_mul, Real.norm_of_nonneg p.le, mul_comm t, ← mul_assoc])
  have k' : IsChebyshev C fun φ => h (t φ • φ) / t φ := ⟨C0, fun s p φ M c z p0 l spread => by
    have e (a) (x : ℝ) : p a / t (φ a) * (‖t (φ a)‖ * x) = p a * x := by rw [Real.norm_of_nonneg (t0 _).le, ← mul_assoc, div_mul_cancel₀ _ (t0 _).ne']
    have := k.sum_le s (fun a => p a / t (φ a)) (fun a => t (φ a) • φ a) (c := c) z (fun a m => div_nonneg (p0 a m) (t0 _).le)
      (fun a m x n => l a m x (right_ne_zero_of_mul n)) (by simpa only [map_smul, Test.smul_apply, norm_smul, e])
    simp only [map_smul_eq_mul, e] at this
    simpa only [div_mul_eq_mul_div, mul_div_assoc] using this⟩
  generalize e : (fun φ => h (t φ • φ) / t φ) = h' at k'
  replace top (φ) (t : ℝ) (p : 0 < t) : h (t • φ) ≤ (h' φ + 1) * t := e ▸ (div_le_iff₀ p).1 (top φ t p)
  have bound (R M) (z' : M ≠ 0) : ∃ b, ∀ ξ ∈ Scalar.box n R M, ∀ S : Test (Fin n) ℂ, S.level ∣ N ∧ ‖embed S‖ ≤ 1 → h' (realPartWave ξ S) ≤ b := by
    refine ⟨_, fun ξ m S ⟨l, one⟩ => (le k' _ (mul_ne_zero z z') _ ((level_map_dvd ..).trans (level_modulate_dvd (l.mul_right M)
      (lattice_inv_le (by simp) (mul_ne_zero z z') (neg_mem_box.2 m).2)))).trans (mul_le_mul_of_nonneg_left (c := 1 + 2 * (1 + R) ^ (n + 1)) ?_ (by positivity))⟩
    rw [norm_embed_le_iff] at one
    refine add_le_add (decay_le fun x => (abs_wavy_le_and_norm_hat_wavy_le ..).1.trans (one x).1) (decay_le fun x => (abs_wavy_le_and_norm_hat_wavy_le ..).2.trans ?_)
    have := weight_pos x
    grw [(one _).2, (one _).2, ← weight_neg (ξ - x), neg_sub, add_comm ξ, ← sub_neg_eq_add x, (weight_le zero_le_one ..).1, (weight_le zero_le_one ..).1,
      map_neg, norm_neg, m.1]
    linarith
  choose S good most using fun ξ => have ⟨M, z, m⟩ := (divisible_ne_zero.and (eventually_mem_lattice (finite ξ))).exists
    (bound _ M z).elim fun b l => best _ (fun S => h' (realPartWave ξ S)) 0 (by simp) b (l ξ ⟨le_rfl, m⟩)
  have k₀ : IsChebyshev C fun φ => max (h' φ) 0 := ⟨C0, fun s p φ M c z p0 l spread => by
    classical
    refine le_of_eq_of_le ?_ ((k'.sum_le {a ∈ s | 0 ≤ h' (φ a)} p φ z (by grind) (by grind) (spread.mono (fun x => ?_) le_rfl)).trans ?_)
    · rw [Finset.sum_filter]; exact Finset.sum_congr rfl (by grind)
    · exact Finset.sum_le_sum_of_subset_of_nonneg (by simp) fun a m _ => mul_nonneg (p0 a m) (by simp)
    · exact mul_le_mul_of_nonneg_left (add_le_add (Finset.sum_le_sum_of_subset_of_nonneg (by simp) fun a m _ => mul_nonneg (p0 a m) (by simp)) le_rfl)
        (by positivity)⟩
  obtain ⟨s, mean⟩ := k₀.exists_farMean_le z
  refine ⟨fun ξ => max (h' (realPartWave ξ (S ξ))) 0 + 2, s + 2, fun _ => by positivity, (mean _ fun ξ x => ?_).add_const 2, fun R M z => ?_, fun ξ T l => ?_⟩
  · have one := norm_embed_le_iff.1 (good ξ).2
    have k {T : Test (Fin n) ℂ} (l : T.level ∣ N) (h : ∀ x, ‖T x‖ ≤ 1 * weight x) (x) : ‖T x‖ ≤ major N x :=
      ((lives l z).norm_le x).trans (mul_le_of_le_one_left (major_nonneg ..) (decay_le h))
    have k' := k ((level_transform_dvd _).trans (good ξ).1) (one · |>.2)
    exact ⟨(abs_wavy_le_and_norm_hat_wavy_le ..).1.trans (k (good ξ).1 (one · |>.1) x), (abs_wavy_le_and_norm_hat_wavy_le ..).2.trans (add_le_add (k' _) (k' _))⟩
  · exact (bound R M z).elim fun b l => ⟨max b 0 + 2, fun ξ m => by dsimp only; grw [l ξ m _ (good ξ)]⟩
  refine ge_of_tendsto (x := 𝓝[>] ‖embed T‖) (((continuous_const_mul _).tendsto _).mono_left inf_le_left) (eventually_nhdsWithin_of_forall fun t lt => ?_)
  have p := (norm_nonneg _).trans_lt lt
  have := top (realPartWave ξ (t⁻¹ • T)) t p
  grw [← map_smul, smul_inv_smul₀ p.ne', most ξ _ ⟨(level_smul_dvd ..).trans l, by
    rw [embed_smul, norm_smul_of_nonneg (by positivity)]; exact inv_mul_le_one_of_le₀ (le_of_lt lt) p.le⟩] at this
  exact this.trans (by gcongr 1; grind)

end Grand.Theta
