import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.Main

open NumberField Filter RamanujanSelberg IsDedekindDomain
open scoped Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection.SolubleGlobalisation
open GeneralLinearForms.Local
open GeneralLinearForms.SpinorDefinitions (kv)

section
variable {A B : Type} [NormedField A] [NormedField B] {f : A →+* B}
theorem lt_one (c : Continuous f) {x : A} (h : ‖x‖ < 1) : ‖f x‖ < 1 :=
  tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.1 (by simpa [Function.comp_def] using (c.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h))

theorem le_iff (c : Continuous f) (hA : ∃ ϖ : A, ϖ ≠ 0 ∧ ‖ϖ‖ < 1) (x y : A) : ‖f x‖ ≤ ‖f y‖ ↔ ‖x‖ ≤ ‖y‖ := by
  obtain ⟨ϖ, ϖ0, ϖ1⟩ := hA
  rcases eq_or_ne x 0 with rfl | x0
  · simp
  have fx : 0 < ‖f x‖ := by simpa
  refine ⟨fun h => not_lt.1 fun h' => ?_, fun h => not_lt.1 fun h' => ?_⟩
  · have := lt_one c (x := y / x) (by rwa [norm_div, div_lt_one (norm_pos_iff.2 x0)])
    rw [map_div₀, norm_div, div_lt_one fx] at this
    exact this.not_ge h
  · have y0 : 0 < ‖y‖ := (norm_pos_iff.2 x0).trans_le h
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 ((map_ne_zero f).2 ϖ0)) ((div_lt_one fx).2 h')
    have := lt_one c (x := ϖ * (x / y) ^ n) (by
      rw [norm_mul, norm_pow, norm_div]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (by positivity) ((div_le_one y0).2 h))).trans_lt ϖ1)
    rw [map_mul, map_pow, map_div₀, norm_mul, norm_pow, norm_div, ← inv_div, inv_pow, ← div_eq_mul_inv,
      div_lt_one (pow_pos (div_pos (by simpa using y0) fx) n)] at this
    exact this.not_gt hn

theorem isUniformInducing (c : Continuous f) (hA : ∃ ϖ : A, ϖ ≠ 0 ∧ ‖ϖ‖ < 1) : IsUniformInducing f :=
  Metric.isUniformInducing_iff.2 ⟨uniformContinuous_addMonoidHom_of_continuous c, fun δ hδ => by
    obtain ⟨ϖ, ϖ0, ϖ1⟩ := id hA
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ ϖ1
    refine ⟨‖f (ϖ ^ n)‖, by simp [ϖ0], fun {a b} h => ?_⟩
    rw [dist_eq_norm, ← map_sub] at h
    exact (dist_eq_norm a b).trans_lt (((le_iff c hA _ _).1 h.le).trans_lt (norm_pow ϖ n ▸ hn))⟩

theorem continuous_of_le (h : ∀ x, ‖x‖ ≤ 1 → ‖f x‖ ≤ 1) {ϖ : A} (ϖ0 : ϖ ≠ 0) (ϖ1 : ‖f ϖ‖ < 1) : UniformContinuous f :=
  Metric.uniformContinuous_iff.2 fun δ hδ => by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ ϖ1
    have : 0 < ‖ϖ ^ n‖ := by simp [ϖ0]
    refine ⟨_, this, fun {a b} h' => ?_⟩
    have := h ((a - b) / ϖ ^ n) (by rw [norm_div, div_le_one this, ← dist_eq_norm]; exact h'.le)
    rw [map_div₀, norm_div, div_le_one (by simp [ϖ0]), map_pow, norm_pow, map_sub, ← dist_eq_norm] at this
    exact this.trans_lt hn
end

variable {K : Type} [Field K] [NumberField K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p}
theorem norm_lt (x : 𝓞 K) : ‖algebraMap K (kv v) x‖ < 1 ↔ x ∈ v.asIdeal := FinitePlace.norm_lt_one_iff_mem K v x
theorem small (v : Pl K) : ∃ ϖ : kv v, ϖ ≠ 0 ∧ ‖ϖ‖ < 1 :=
  have ⟨x, h, x0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  ⟨_, by simpa using x0, (norm_lt x).2 h⟩
theorem place {ι : kv v →+* PadicAlgCl p} (c : Continuous ι) (h : ∀ x, ι (algebraMap K (kv v) x) = t x) : PlaceOf t v := fun x => by
  rw [← norm_lt, ← h, ← not_le, ← not_le, ← norm_one (α := kv v), ← le_iff c (small v), map_one, norm_one, norm_one]
theorem norm_le (h : PlaceOf t v) {x : K} (hx : ‖algebraMap K (kv v) x‖ ≤ 1) : ‖t x‖ ≤ 1 := by
  obtain ⟨n, d, e⟩ := v.exists_primeCompl_mul_eq_of_integer x (by
    rw [← v.valuedAdicCompletion_eq_valuation']; exact Valued.toNormedField.norm_le_one_iff.1 hx)
  have := PlaceOfEmbedding₆.norm_le t n
  rw [show (n : K) = _ from e.symm, map_mul, norm_mul] at this
  exact (le_mul_of_one_le_right (norm_nonneg _) (not_lt.1 fun h' => d.2 ((h _).2 h'))).trans this

theorem extend (h : PlaceOf t v) (F : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] F] (hF : ∀ x, t x ∈ F) :
    ∃ ι : kv v →+* PadicAlgCl p, Topology.IsEmbedding ι ∧ (∀ x, ι (algebraMap K (kv v) x) = t x) ∧ Set.range ι = closure (Set.range t) := by
  let : NormedField K := NormedField.induced K (kv v) (algebraMap K (kv v)) (algebraMap K (kv v)).injective
  have : CompleteSpace F := FiniteDimensional.complete ℚ_[p] F
  have ue : IsUniformInducing (algebraMap K (kv v)) := ⟨rfl⟩
  have dr := v.denseRange_algebraMap (K := K)
  have uc : UniformContinuous (t.codRestrict F hF) := continuous_of_le (fun x hx => norm_le h hx) (ϖ := (p : ℕ)) (Nat.cast_ne_zero.2 p.2.ne_zero)
    (show ‖t _‖ < 1 by simpa using QuaternionForms.Weil.Numbers.norm_prime_lt (p := p))
  let ι := (algebraMap F (PadicAlgCl p)).comp (IsDenseInducing.extendRingHom ue dr uc)
  have c : Continuous ι := continuous_subtype_val.comp (uniformContinuous_uniformly_extend ue dr uc).continuous
  have e (x : K) : ι (algebraMap K (kv v) x) = t x := congrArg Subtype.val (uniformly_extend_of_ind ue dr uc x)
  have u := isUniformInducing c (small v)
  refine ⟨ι, ⟨u.isInducing, ι.injective⟩, e, subset_antisymm ?_ (closure_minimal ?_ u.isComplete_range.isClosed)⟩
  · rw [show (t : K → _) = ι ∘ algebraMap K (kv v) from (funext e).symm, Set.range_comp]
    exact c.range_subset_closure_image_dense dr
  · rintro _ ⟨x, rfl⟩; exact ⟨_, e x⟩

end GeneralLinearForms.LocalBijection.SolubleGlobalisation
