import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Law.LocalisedSubmodules
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
namespace ArtinAllFields.EisensteinContinuation₃.ContinuationLaws
open Submodule IsLocalRing
variable {Λ D U V ι : Type} [CommRing Λ] [CommRing D] [Algebra Λ D] [IsLocalRing Λ] [AddCommGroup V] [Module Λ V]
local notation "ψ" => algebraMap Λ D

theorem exists_of_mem_loc {m f : D} {N : Submodule Λ D} (h : f ∈ loc (maximalIdeal Λ) m N) :
    ∃ n ∈ N, m ∣ f - n := by
  obtain ⟨s, hs, n, hn, u, e⟩ := h
  obtain ⟨t, ht⟩ := (notMem_maximalIdeal.1 hs).exists_left_inv
  have : ψ t * ψ s = 1 := by rw [← map_mul, ht, _root_.map_one]
  exact ⟨_, map_mul_mem t hn, ψ t * u, by linear_combination ψ t * e - f * this⟩

theorem loc_zero (N : Submodule Λ D) : loc (maximalIdeal Λ) 0 N = N :=
  le_antisymm (fun f h => by simpa [sub_eq_zero] using exists_of_mem_loc h) le_loc

variable [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ]

theorem iInf_sup_le {W : Submodule Λ V} (fg : W.FG) (K : ℕ → Submodule Λ V) (hK : Antitone K) :
    ⨅ k, W ⊔ K k ≤ W ⊔ ⨅ k, K k := by
  induction W, fg using Submodule.fg_induction generalizing K with
  | singleton x =>
    intro v hv
    have (k : ℕ) : ∃ r : Λ, v - r • x ∈ K k := by
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup.1 ((mem_iInf _).1 hv k)
      obtain ⟨r, rfl⟩ := mem_span_singleton.1 ha
      exact ⟨r, by simpa⟩
    choose r hr using this
    let J k : Ideal Λ := (K k).comap (LinearMap.toSpanSingleton Λ V x)
    have hJ : Antitone J := fun _ _ h => comap_mono (hK h)
    have H {i j : ℕ} (h : i ≤ j) : r i - r j ∈ J i := by
      simpa [J, sub_smul] using sub_mem (hK h (hr j)) (hr i)
    obtain ⟨y, -, hy⟩ := ArtinSoluble.CA.exists_mem_cosets J hJ.directed_ge r (fun i j => (le_total i j).elim
      (fun h => mem_sup_left (H h)) fun h => mem_sup_right (sub_mem_comm_iff.1 (H h))) 0 0 (by simp)
    refine mem_sup.2 ⟨y • x, mem_span_singleton.2 ⟨y, rfl⟩, v - y • x, (mem_iInf _).2 fun k => ?_, by simp⟩
    simpa [sub_smul] using sub_mem (hr k) (mem_comap.1 (hy k))
  | sup A B _ _ hA hB =>
    simp only [sup_assoc]
    exact (hA _ fun _ _ h => sup_le_sup_left (hK h) _).trans (sup_le_sup_left (hB K hK) _)

variable [IsDomain D] [IsNoetherianRing D]

theorem exists_solution [Module.Finite Λ V] {p : D} (hp : Prime p) (Φ : ι → V →ₗ[Λ] D) (v : ι → D)
    (h : ∀ k : ℕ, ∃ x, ∀ i, p ^ k ∣ v i - Φ i x) : ∃ x, ∀ i, Φ i x = v i := by
  let K (k : ℕ) : Submodule Λ (ι → D) := pi Set.univ fun _ => (Ideal.span {p ^ k}).restrictScalars Λ
  have hK k w : w ∈ K k ↔ ∀ i, p ^ k ∣ w i := by simp [K, Ideal.mem_span_singleton]
  have : v ∈ ⨅ k, LinearMap.range (LinearMap.pi Φ) ⊔ K k := (mem_iInf _).2 fun k =>
    let ⟨x, hx⟩ := h k; mem_sup.2 ⟨_, ⟨x, rfl⟩, v - LinearMap.pi Φ x, (hK _ _).2 hx, by simp⟩
  obtain ⟨_, ⟨x, rfl⟩, w, hw, rfl⟩ := mem_sup.1 (iInf_sup_le (fg_range _) K
    (fun _ _ l w hw => (hK _ _).2 fun i => (pow_dvd_pow _ l).trans ((hK _ _).1 hw i)) this)
  refine ⟨x, fun i => ?_⟩
  suffices w i = 0 by simp [this]
  by_contra ne
  obtain ⟨k, hk⟩ := FiniteMultiplicity.of_prime_left hp ne
  exact hk ((hK _ _).1 ((mem_iInf _).1 hw _) i)

theorem exact_of_near [Fintype ι] {p : ℕ} (hp : Prime (p : D)) (hm : (p : Λ) ∈ maximalIdeal Λ) {γ γ' : U → D}
    (T' : ι → D) (hT : span Λ (Set.range γ') = span Λ (Set.range T'))
    (near : ∀ k : ℕ, ∃ c c' : D, ¬ (p : D) ∣ c ∧ ∀ a,
      ∃ f ∈ loc (maximalIdeal Λ) ((p : D) ^ k) ((Λ ∙ c') * span Λ (Set.range γ')), c * γ a - c' * γ' a = p * f) :
    ∃ T : ι → D, span Λ (Set.range γ) = span Λ (Set.range T) ∧
      ∀ R : ι → Λ, ∑ i, ψ (R i) * T' i = 0 → ∑ i, ψ (R i) * T i = 0 := by
  choose r hr using fun i => mem_span_iff.1 (hT.ge (subset_span ⟨i, rfl⟩))
  let T₀ i := (r i).sum fun a x => ψ x * γ a
  let M := span Λ (Set.range T₀)
  have key (k : ℕ) : (∀ a, γ a ∈ loc (maximalIdeal Λ) ((p : D) ^ k) M) ∧ ∃ u : ι → M, ∀ R : ι → Λ,
      ∑ i, ψ (R i) * T' i = 0 → (p : D) ^ k ∣ ∑ i, ψ (R i) * (T₀ i - p * u i) := by
    obtain ⟨c, c', hc, h⟩ := near k
    choose f hf e using h
    have H (i : ι) : ∃ F ∈ loc (maximalIdeal Λ) ((p : D) ^ k) ((Λ ∙ c') * span Λ (Set.range γ')),
        c' * T' i = c * T₀ i - p * F := by
      refine ⟨(r i).sum fun a x => ψ x * f a, sum_mem fun a _ => map_mul_mem _ (hf a), ?_⟩
      simp only [← hr, T₀, Finsupp.mul_sum, ← Finsupp.sum_sub]
      exact Finsupp.sum_congr fun a _ => by linear_combination -ψ (r i a) * e a
    have le : (Λ ∙ c') * span Λ (Set.range γ') ≤ loc (maximalIdeal Λ) ((p : D) ^ k) ((Λ ∙ c) * M) := by
      rw [hT] at H ⊢
      refine nakayama ((fg_span_singleton _).mul (fg_span (Set.finite_range _))) (single_mul_le fun i => ?_)
      obtain ⟨F, ⟨s, hs, n, hn, d⟩, e⟩ := H i
      rw [e]
      exact sub_mem (loc_mono le_sup_left (left_mem c (le_loc (subset_span ⟨i, rfl⟩))))
        ⟨s, hs, _, mem_sup_right (smul_mem_smul hm hn), by dvd_by d.mul_left (p : D)⟩
    refine ⟨fun a => cancel hp hc (loc_le le ?_), ?_⟩
    · rw [eq_add_of_sub_eq (e a)]
      exact add_mem (by simpa using map_mul_mem (p : Λ) (hf a)) (left_mem _ (le_loc (subset_span ⟨a, rfl⟩)))
    have (i : ι) : ∃ u : M, (p : D) ^ k ∣ c * (T₀ i - p * u) - c' * T' i := by
      obtain ⟨F, hF, e⟩ := H i
      obtain ⟨n, hn, d⟩ := exists_of_mem_loc (loc_le le hF)
      obtain ⟨u, hu, rfl⟩ := mem_span_singleton_mul.1 hn
      exact ⟨⟨u, hu⟩, by rw [e]; dvd_by d.mul_left (p : D)⟩
    choose u hu using this
    refine ⟨u, fun R hR => hp.pow_dvd_of_dvd_mul_left k hc ?_⟩
    rw [← sub_zero (c * _), ← mul_zero c', ← hR, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun i _ => by dvd_by (hu i).mul_left (ψ (R i))
  have fg : M.FG := fg_span (Set.finite_range _)
  have : Module.Finite Λ M := .of_fg fg
  have hM : span Λ (Set.range γ) = M := by
    refine le_antisymm (span_le.2 (Set.range_subset_iff.2 fun a => ?_))
      (span_le.2 (Set.range_subset_iff.2 fun i => mem_span_iff.2 ⟨r i, rfl⟩))
    obtain ⟨x, hx⟩ := exists_solution hp (fun _ : Unit => M.subtype) (fun _ => γ a) fun k =>
      let ⟨n, hn, d⟩ := exists_of_mem_loc ((key k).1 a); ⟨⟨n, hn⟩, fun _ => d⟩
    exact hx () ▸ x.2
  let Φ (R : ι → Λ) : (ι → M) →ₗ[Λ] D := ∑ i, (R i * p) • M.subtype ∘ₗ LinearMap.proj i
  have hΦ (R : ι → Λ) (u : ι → M) : ∑ i, ψ (R i) * T₀ i - Φ R u = ∑ i, ψ (R i) * (T₀ i - p * u i) := by
    simp [Φ, mul_sub, Algebra.smul_def, mul_assoc]
  obtain ⟨u, hu⟩ := exists_solution hp (fun R : {R : ι → Λ // ∑ i, ψ (R i) * T' i = 0} => Φ R)
    (fun R => ∑ i, ψ (R.1 i) * T₀ i) fun k => let ⟨u, hu⟩ := (key k).2; ⟨u, fun R => hΦ R u ▸ hu R R.2⟩
  refine ⟨fun i => T₀ i - p * u i, hM.trans (le_antisymm ?_ ?_), fun R hR => by rw [← hΦ, hu ⟨R, hR⟩, sub_self]⟩
  · exact le_of_le_smul_of_le_jacobson_bot fg (maximalIdeal_le_jacobson _)
      (span_le.2 (Set.range_subset_iff.2 fun i => mem_sup.2
        ⟨_, subset_span ⟨i, rfl⟩, _, smul_mem_smul hm (u i).2, by simp [Algebra.smul_def]⟩))
  · exact span_le.2 (Set.range_subset_iff.2 fun i =>
      M.sub_mem (subset_span ⟨i, rfl⟩) (by simpa using map_mul_mem (p : Λ) (u i).2))

end ArtinAllFields.EisensteinContinuation₃.ContinuationLaws
