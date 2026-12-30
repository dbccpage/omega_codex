import Gln.AnabelianGeometry.TeichmullerForms.Theta.Span.LaplaceMethod

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Span
open Filter Topology MeasureTheory ComplexConjugate
open scoped InnerProductSpace

variable {P X H : Type} [TopologicalSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

structure Patch (π : P → X) where
  dim : ℕ
  chart : OpenPartialHomeomorph X (Fin dim → ℂ)
  lift : (Fin dim → ℂ) → P
  apply_lift : ∀ z ∈ chart.target, π (lift z) = chart.symm z

variable {π : P → X}

structure IsProjectiveEmbedding (c : X → Patch π) (v : P → H) : Prop where
  mem_source : ∀ x, x ∈ (c x).chart.source
  one_le : ∀ x, 1 ≤ ‖v x‖
  bounded : ∃ B, ∀ x, ‖v x‖ ≤ B
  eq_iff : ∀ x y, π x = π y ↔ ∃ a : ℂ, v x = a • v y
  analytic : ∀ x, AnalyticOnNhd ℂ (fun z => v ((c x).lift z)) (c x).chart.target
  immersion : ∀ x, ∀ z ∈ (c x).chart.target, ∀ z' ∈ (c x).chart.target,
    ‖z' - z‖ ^ 2 ≤ area (v ((c x).lift z)) (v ((c x).lift z'))

def direction (v : H) : H := (‖v‖⁻¹ : ℂ) • v

def IsHolomorphic {G : Type} (c : X → Patch π) (f : P → G → ℂ) : Prop :=
  ∀ x g, DifferentiableOn ℂ (fun z => f ((c x).lift z) g) (c x).chart.target

namespace IsProjectiveEmbedding
variable {c : X → Patch π} {v : P → H} (h : IsProjectiveEmbedding c v)
include h

theorem ne_zero (x : P) : v x ≠ 0 := norm_pos_iff.1 (one_pos.trans_le (h.one_le x))

theorem cosine_eq {x y : P} (e : π x = π y) : cosine (direction (v x)) = cosine (v y) := by
  obtain ⟨a, ha⟩ := (h.eq_iff x y).1 e
  rw [direction, cosine_smul (by simp [h.ne_zero]), ha, cosine_smul (left_ne_zero_of_smul (ha ▸ h.ne_zero x))]

theorem cosine_lt_one {x y : P} (e : π y ≠ π x) : cosine (v x) (v y) < 1 := by
  rw [cosine, div_lt_one (by simp [h.ne_zero])]
  refine (norm_inner_le_norm _ _).lt_of_ne fun e' => ?_
  obtain ⟨a, -, ha⟩ := (norm_inner_eq_norm_iff (h.ne_zero x) (h.ne_zero y)).1 e'
  exact e ((h.eq_iff _ _).2 ⟨a, ha⟩)

theorem exists_decay (x : X) : ∃ a > 0, ∀ z ∈ (c x).chart.target, ∀ z' ∈ (c x).chart.target,
    cosine (v ((c x).lift z)) (v ((c x).lift z')) ≤ Real.exp (-(a * ‖z' - z‖ ^ 2)) := by
  obtain ⟨B, hB⟩ := h.bounded
  have : 0 < B := one_pos.trans_le ((h.one_le _).trans (hB ((c x).lift 0)))
  refine ⟨((B * B) ^ 2)⁻¹ / 2, by positivity, fun z hz z' hz' => ?_⟩
  have hi := h.immersion x z hz z' hz'
  generalize (c x).lift z = y, (c x).lift z' = y' at hi
  have : ‖z' - z‖ ^ 2 / (B * B) ^ 2 ≤ 1 - cosine (v y) (v y') ^ 2 := by
    rw [one_sub_cosine_sq (h.ne_zero _) (h.ne_zero _)]
    have := h.ne_zero y; have := h.ne_zero y'
    exact div_le_div₀ ((sq_nonneg _).trans hi) hi (by positivity) (by gcongr <;> apply hB)
  rw [div_eq_inv_mul] at this
  grw [← Real.add_one_le_exp]
  nlinarith [sq_nonneg (cosine (v y) (v y') - 1)]

variable [CompactSpace X]

theorem eventually_exists_integral {C : ℝ} (hC : 0 ≤ C) : ∀ᶠ l in atTop, ∃ Λ : (P → ℂ) →ₗ[ℂ] ℂ,
    ∀ (Ψ : P → P → ℂ) (x₀ : P),
      (∀ x, IsSesquiholomorphic (c x).chart.target fun z z' => Ψ ((c x).lift z) ((c x).lift z')) →
      (∀ x y, ‖Ψ x y‖ ≤ C * ‖v x‖ ^ l) →
      (∀ x, π x = π x₀ → 1 ≤ (Ψ x x / ⟪direction (v x₀), v x⟫_ℂ ^ l).re) →
        0 < (Λ fun x => Ψ x x * ⟪v x, direction (v x₀)⟫_ℂ ^ l).re := by
  have cutoff (x) : ∃ χ, IsCutoff (c x).chart.target (fun z => v ((c x).lift z)) χ ∧ χ ((c x).chart x) = 1 := by
    obtain ⟨χ, h₁, h₂, h₃, h₄, h₅⟩ := exists_contDiff_tsupport_subset (n := 0)
      ((c x).chart.open_target.mem_nhds ((c x).chart.map_source (h.mem_source x)))
    exact ⟨χ, ⟨(c x).chart.open_target, h.analytic x, fun _ => h.ne_zero _, h₃.continuous, h₂, h₁,
      fun z => h₄ ⟨z, rfl⟩⟩, h₅⟩
  choose χ hχ hχ₁ using cutoff
  obtain ⟨I, hI⟩ := finite_cover_nhds (U := fun x => {y | y ∈ (c x).chart.source ∧ 0 < χ x ((c x).chart y)})
    fun x => inter_mem ((c x).chart.open_source.mem_nhds (h.mem_source x))
      (((hχ x).continuous.continuousAt.comp ((c x).chart.continuousAt (h.mem_source x))).eventually
        (lt_mem_nhds (by simp [hχ₁])))
  let L (i l) (J : P → ℂ) := localIntegral (fun z => v ((c i).lift z)) (χ i) l fun z => J ((c i).lift z)
  let D : Submodule ℂ (P → ℂ) :=
    { carrier := {J | ∀ i, ContinuousOn (fun z => J ((c i).lift z)) (c i).chart.target}
      add_mem' := fun a b i => (a i).add (b i)
      zero_mem' := fun _ => continuousOn_const
      smul_mem' := fun a _ b i => (b i).const_smul a }
  choose Λ hΛ using fun l => LinearMap.exists_extend (p := D) (V' := ℂ)
    { toFun := fun J => ∑ i ∈ I, L i l J
      map_add' := fun J K => by
        simp only [L, localIntegral, Submodule.coe_add, Pi.add_apply, add_div, smul_add, Finset.sum_add_distrib,
          fun i => integral_add ((hχ i).integrable (J.2 i) l) ((hχ i).integrable (K.2 i) l)]
      map_smul' := fun a J => by
        simp only [L, localIntegral, Submodule.coe_smul, Pi.smul_apply, smul_div_assoc, smul_comm (_ : ℝ) a,
          integral_smul, Finset.smul_sum, RingHom.id_apply] }
  by_contra! bad
  obtain ⟨l, hl, bad⟩ := extraction_of_frequently_atTop bad
  choose Ψ x hΨ hle hpeak hneg using fun n => bad n (Λ (l n))
  have : FirstCountableTopology X := ⟨fun y => by
    rw [← (c y).chart.symm_map_nhds_eq (h.mem_source y)]; infer_instance⟩
  obtain ⟨y, φ, hφ, hy⟩ := CompactSpace.tendsto_subseq fun n => π (x n)
  replace hl := (hl.comp hφ).tendsto_atTop
  have hw (n) : ‖direction (v (x (φ n)))‖ = 1 := norm_smul_inv_norm (h.ne_zero _)
  have hπ {i y} (hi : y ∈ (c i).chart.source) : π ((c i).lift ((c i).chart y)) = y := by
    rw [(c i).apply_lift _ ((c i).chart.map_source hi), (c i).chart.left_inv hi]
  have near {i} (hi : y ∈ (c i).chart.source) :=
    (hy.eventually ((c i).chart.open_source.mem_nhds hi)).mono fun n hn => hπ hn
  have key (i) : ∃ (ρ : ℝ) (δ : ℕ → ℝ), 0 ≤ ρ ∧ (y ∈ (c i).chart.source ∧ 0 < χ i ((c i).chart y) → 0 < ρ) ∧
      Tendsto δ atTop (𝓝 ρ) ∧ ∀ᶠ n in atTop,
        δ n ≤ (L i (l (φ n)) fun z => Ψ (φ n) z z * ⟪v z, direction (v (x (φ n)))⟫_ℂ ^ l (φ n)).re := by
    by_cases hi : y ∈ (c i).chart.source
    · obtain ⟨a, ha, hdecay⟩ := h.exists_decay i
      obtain ⟨ρ, hρ, lim⟩ := (hχ i).tendsto_near hC hl hw (fun n z z' => hle (φ n) _ ((c i).lift z'))
        (fun n => hΨ (φ n) i) ha hdecay (((c i).chart.continuousAt hi).tendsto.comp hy)
        ((c i).chart.map_source hi) ((near hi).mono fun n hn => h.cosine_eq hn.symm)
      have h₀ := mul_nonneg ((hχ i).mem ((c i).chart y)).1 hρ.le
      replace lim := ((Complex.continuous_re.tendsto 0).comp lim).add_const (χ i ((c i).chart y) * ρ)
      rw [Complex.zero_re, zero_add] at lim
      refine ⟨_, _, h₀, fun h => mul_pos h.2 hρ, lim, (near hi).mono fun n hn => ?_⟩
      have := le_mul_of_one_le_right h₀ (hpeak _ _ hn)
      simp only [Function.comp_apply, Complex.sub_re, Complex.re_ofReal_mul, L] at this ⊢
      linarith
    · have hs := h.mem_source y
      have lim := (hχ i).tendsto_far hC hl hw (fun n z z' => hle (φ n) _ ((c i).lift z'))
        ((h.analytic y _ ((c y).chart.map_source hs)).continuousAt.tendsto.comp
          (((c y).chart.continuousAt hs).tendsto.comp hy)) (h.ne_zero _)
        ((near hs).mono fun n hn => h.cosine_eq hn.symm) fun z hz => h.cosine_lt_one <| by
          rw [hπ hs, (c i).apply_lift z hz]
          exact ne_of_mem_of_not_mem ((c i).chart.map_target hz) hi
      exact ⟨0, _, le_rfl, fun h => (hi h.1).elim, (Complex.continuous_re.tendsto 0).comp lim,
        .of_forall fun _ => le_rfl⟩
  choose ρ δ hρ hρ' hδ hδ' using key
  obtain ⟨i, hi, hiy⟩ := Set.mem_iUnion₂.1 (hI ▸ Set.mem_univ y)
  refine (Finset.sum_pos' (fun i _ => hρ i) ⟨i, hi, hρ' i hiy⟩).not_ge
    (le_of_tendsto (tendsto_finsetSum I fun i _ => hδ i) ((I.eventually_all.2 fun i _ => hδ' i).mono
      fun n hn => (Finset.sum_le_sum hn).trans (le_of_eq_of_le ?_ (hneg (φ n)))))
  rw [← Complex.re_sum]
  exact congrArg _ (LinearMap.congr_fun (hΛ (l (φ n)))
    ⟨fun z => Ψ (φ n) z z * ⟪v z, direction (v (x (φ n)))⟫_ℂ ^ l (φ n), fun i =>
      (hΨ (φ n) i).diagonal.mul (((h.analytic i).continuousOn.inner continuousOn_const).pow _)⟩).symm

theorem eventually_le {C : ℝ} (hC : 0 ≤ C) : ∀ᶠ l in atTop,
    ∀ (G : Type) [Fintype G] (S M : Submodule ℂ (P → G → ℂ)), FiniteDimensional ℂ S → S ≤ M →
      (∀ f ∈ M, IsHolomorphic c f ∧ ∃ B, ∀ x g, ‖f x g‖ ≤ B) →
      (∀ f ∈ M, ∀ x₀ g₀, f x₀ g₀ = ‖v x₀‖ ^ l → (∀ x g, ‖f x g‖ ≤ 2 * ‖v x‖ ^ l) →
        ∃ k : P → G → ℂ, IsHolomorphic c k ∧ (∀ x, ∑ g, ‖k x g‖ ≤ C) ∧
          (fun x _ => ⟪direction (v x₀), v x⟫_ℂ) ^ l * k ∈ S ∧
          ∀ x, π x = π x₀ → 1 ≤ ((∑ g, f x g * conj (k x g)) / ⟪direction (v x₀), v x⟫_ℂ ^ l).re) →
      M ≤ S := by
  filter_upwards [h.eventually_exists_integral (C := 2 * C) (by positivity)]
  rintro l ⟨Λ, hΛ⟩ G _ S M _ hSM hM hpeak f₀ hf₀
  let B : (P → G → ℂ) →ₗ[ℂ] (P → G → ℂ) →ₗ⋆[ℂ] ℂ := LinearMap.mk₂'ₛₗ _ _
    (fun f k => Λ fun x => ∑ g, f x g * conj (k x g))
    (fun _ _ _ => by rw [← map_add]; congr 1; ext; simp [add_mul, Finset.sum_add_distrib])
    (fun _ _ _ => by rw [← map_smul]; congr 1; ext; simp [Finset.mul_sum, mul_assoc])
    (fun _ _ _ => by rw [← map_add]; congr 1; ext; simp [mul_add, Finset.sum_add_distrib])
    (fun _ _ _ => by rw [← map_smul]; congr 1; ext; simp [Finset.mul_sum, mul_left_comm])
  by_contra hS
  obtain ⟨f, hfM, hf, horth⟩ : ∃ f ∈ M, f ≠ 0 ∧ ∀ k ∈ S, B f k = 0 := by
    let b := Module.finBasis ℂ S
    obtain ⟨f, h₁, h₂⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt
      (f := (LinearMap.pi fun i => B.flip (b i)).domRestrict (S ⊔ ℂ ∙ f₀)) (by
        rw [Module.finrank_fin_fun]
        exact Submodule.finrank_lt_finrank_of_lt (Submodule.lt_sup_iff_notMem.2 hS)))
    have : (B f).domRestrict S = 0 := b.ext fun i => congrFun h₁ i
    exact ⟨f, sup_le hSM ((Submodule.span_singleton_le_iff_mem _ _).2 hf₀) f.2, by simpa using h₂,
      fun k hk => LinearMap.congr_fun this ⟨k, hk⟩⟩
  have hv (x) : 0 < ‖v x‖ ^ l := pow_pos (norm_pos_iff.2 (h.ne_zero x)) _
  obtain ⟨x₀, g₀, h₀, hmax⟩ : ∃ x₀ g₀, f x₀ g₀ ≠ 0 ∧
      ∀ x g, ‖f x g‖ / ‖v x‖ ^ l ≤ 2 * (‖f x₀ g₀‖ / ‖v x₀‖ ^ l) := by
    obtain ⟨x, g, hx⟩ : ∃ x g, f x g ≠ 0 := by simpa [funext_iff] using hf
    obtain ⟨R, hR⟩ := (hM f hfM).2
    have : Nonempty (P × G) := ⟨x, g⟩
    have hle := le_ciSup (f := fun q : P × G => ‖f q.1 q.2‖ / ‖v q.1‖ ^ l) ⟨R, Set.forall_mem_range.2 fun q =>
      (div_le_self (norm_nonneg _) (one_le_pow₀ (h.one_le _))).trans (hR _ _)⟩
    have hpos := (div_pos (norm_pos_iff.2 hx) (hv x)).trans_le (hle (x, g))
    obtain ⟨q, hq⟩ := exists_lt_of_lt_ciSup (half_lt_self hpos)
    exact ⟨q.1, q.2, fun e => by rw [e, norm_zero, zero_div] at hq; linarith,
      fun x g => (hle (x, g)).trans (by linarith)⟩
  obtain ⟨f, hfM, horth, h₁, h₂⟩ : ∃ f ∈ M, (∀ k ∈ S, B f k = 0) ∧ f x₀ g₀ = ‖v x₀‖ ^ l ∧
      ∀ x g, ‖f x g‖ ≤ 2 * ‖v x‖ ^ l := by
    refine ⟨_, M.smul_mem (‖v x₀‖ ^ l / f x₀ g₀) hfM, fun k hk => by simp [horth k hk], by simp [h₀], fun x g => ?_⟩
    have := hmax x g
    rw [← mul_div_assoc, div_le_div_iff₀ (hv _) (hv _)] at this
    simp only [Pi.smul_apply, norm_smul, norm_div, norm_pow, Complex.norm_real, norm_norm]
    rw [div_mul_eq_mul_div, div_le_iff₀ (norm_pos_iff.2 h₀)]; linarith
  obtain ⟨k, hk, hkC, hkS, hk₀⟩ := hpeak f hfM x₀ g₀ h₁ h₂
  have hf := (hM f hfM).1
  refine (hΛ (fun x y => ∑ g, f x g * conj (k y g)) x₀ (fun x => ⟨?_, fun _ => ?_, fun _ => ?_⟩)
    (fun x y => ?_) hk₀).ne' ?_
  · exact continuousOn_finsetSum _ fun g _ => (hf x g).continuousOn.mul (hk x g).continuousOn.star
  · exact .fun_sum fun g _ => (hf x g).mul_const _
  · simp only [map_sum, map_mul, Complex.conj_conj]
    exact .fun_sum fun g _ => (hk x g).const_mul _
  · grw [norm_sum_le_of_le _ fun g _ => norm_mul_le_of_le (h₂ x g) (Complex.norm_conj (k y g)).le,
      ← Finset.mul_sum, hkC, mul_right_comm]
  · refine congrArg Complex.re (Eq.trans (congrArg Λ (funext fun x => ?_)) (horth _ hkS))
    simp only [Finset.sum_mul, Pi.mul_apply, Pi.pow_apply, map_mul, map_pow, inner_conj_symm]
    exact Finset.sum_congr rfl fun _ _ => by ring

end IsProjectiveEmbedding
end MainClauses.AnabelianReciprocity.Forms.Theta.Span
