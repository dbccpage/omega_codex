import Gln.AnabelianGeometry.CoveringTowers.Crowell.Basic

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Kernel

open Matrix Iwasawa

variable {p : ℕ} [Fact p.Prime] {T : Type} [CommGroup T] [TopologicalSpace T] (K : Crowell p T)

theorem not_dvd_param (i : Fin K.rank) : ¬(p : Iwasawa p T) ∣ K.param i := by
  simpa [Ideal.mem_span_singleton] using
    K.isBasis.notMem_span_insert_image K.span_param (Set.notMem_empty i)

theorem exists_cycles (i : Fin K.rank) (v : K.cycles)
    (h : ∀ l, v.1 l ∈ Ideal.span {(p : Iwasawa p T), K.param i}) :
    ∃ m n : K.cycles, v = K.param i • m + (p : Iwasawa p T) • n := by
  have := K.isFree
  choose n m e using fun l => Ideal.mem_span_pair.1 (h l)
  have hv : v.1 = K.param i • m + (p : Iwasawa p T) • n := funext fun l => by simp [← e]; ring
  have h₀ := K.mem_cycles.1 v.2
  rw [hv, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h₀
  obtain ⟨b, hb⟩ := ((prime_p p T).dvd_or_dvd (a := K.param i) (b := m ⬝ᵥ K.param)
    ⟨-(n ⬝ᵥ K.param), by linear_combination h₀⟩).resolve_left (not_dvd_param K i)
  obtain ⟨c, hc⟩ : ∃ c, c ⬝ᵥ K.param = b := Ideal.mem_span_range_iff_exists_fun.1 <| by
    have : m ⬝ᵥ K.param ∈ augmentationIdeal p T := sum_mem fun l _ => Ideal.mul_mem_left _ _ (K.param_mem l)
    rw [K.span_param]
    simpa [hb, augmentationIdeal, (Fact.out : p.Prime).ne_zero] using this
  refine ⟨⟨m - (p : Iwasawa p T) • c, by simp [K.mem_cycles, hb, hc]⟩,
    ⟨n + K.param i • c, K.mem_cycles.2 (mul_left_cancel₀ (prime_p p T).ne_zero ?_)⟩,
    Subtype.ext (hv.trans ?_)⟩
  · rw [add_dotProduct, smul_dotProduct, hc, smul_eq_mul]
    linear_combination h₀ - K.param i * hb
  · simp only [Submodule.coe_add, Submodule.coe_smul]
    module

theorem exists_eq_param_smul {i k : Fin K.rank} (hik : k ≠ i) {u v w : K.module}
    (h : K.param k • u = K.param i • v + (p : Iwasawa p T) • w) :
    ∃ m n : K.module, u = K.param i • m + (p : Iwasawa p T) • n := by
  obtain ⟨u, rfl⟩ := K.mkQ_surjective u
  obtain ⟨v, rfl⟩ := K.mkQ_surjective v
  obtain ⟨w, rfl⟩ := K.mkQ_surjective w
  simp only [← map_smul, ← map_add, K.mkQ_eq_mkQ_iff] at h
  obtain ⟨a, ha⟩ := h
  replace ha (l) : K.param k * u.1 l = K.param i * v.1 l + p * w.1 l + a * K.relation l := congrFun ha l
  have mem : a ∈ Ideal.span (insert (p : Iwasawa p T) (K.param '' {i, k})) := by
    by_contra hn
    obtain ⟨j, hj⟩ := Fin.exists_ne_and_ne_of_two_lt i k (by have := K.four_le; omega)
    refine K.isBasis.notMem_span_insert_image K.span_param (s := {i, k}) (i := j) (by simpa) ?_
    refine (K.span_relation.ge.trans (Ideal.span_le.2 (Set.range_subset_iff.2 fun l => ?_))) (K.param_mem j)
    refine ((K.isBasis.isPrime_span_insert_image K.span_param _).mem_or_mem ?_).resolve_left hn
    rw [Set.image_pair]
    exact Submodule.mem_span_triple.2 ⟨-w.1 l, -v.1 l, u.1 l, by
      simp only [smul_eq_mul]; linear_combination ha l⟩
  rw [Set.image_pair] at mem
  obtain ⟨b, c, d, rfl⟩ := Submodule.mem_span_triple.1 mem
  obtain ⟨m, n, e⟩ := exists_cycles K i (u - d • ⟨K.relation, K.sum_relation⟩) fun l => by
    rw [← Set.image_singleton]
    refine ((K.isBasis.isPrime_span_insert_image K.span_param _).mem_or_mem ?_).resolve_left
      (K.isBasis.notMem_span_insert_image K.span_param (s := {i}) hik)
    rw [Set.image_singleton]
    refine Ideal.mem_span_pair.2 ⟨w.1 l + b * K.relation l, v.1 l + c * K.relation l, ?_⟩
    change _ = _ * (u.1 l - d * K.relation l)
    simp only [smul_eq_mul] at ha
    linear_combination -ha l
  refine ⟨K.mkQ m, K.mkQ n, ?_⟩
  simp only [← map_smul, ← map_add, ← e, K.mkQ_eq_mkQ_iff]
  exact ⟨d, (sub_add_cancel _ _).symm⟩

end MainClauses.AnabelianReciprocity.Tower.Exact.Kernel
