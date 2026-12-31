import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRingTheorems
namespace ArtinAllFields.EF.An.ContinuationRules
open ArtinSoluble ArtinSoluble.L Polynomial
variable {R : Type} [CommRing R] [IsNoetherianRing R]

theorem exists_torsion (I J : Ideal R) (T : R) : ∃ t : ℕ, ∀ (k j : ℕ) x, T ^ j * x ∈ J ⊔ I ^ k → T ^ (t * k) * x ∈ J ⊔ I ^ k := by
  let N (j : ℕ) : Ideal (reesAlgebra I) := ⟨⟨⟨{f | ∀ k, T ^ j * f.1.coeff k ∈ J ⊔ I ^ (k + 1)},
    fun a b k => by simpa [mul_add] using add_mem (a k) (b k)⟩, by simp⟩, fun g f h k => by
      change _ * (g.1 * f.1).coeff k ∈ _
      rw [coeff_mul, Finset.mul_sum]
      refine sum_mem fun q m => ?_
      have := Ideal.mul_mem_mul (g.2 q.1) (h q.2)
      rw [Ideal.mul_sup, ← pow_add, ← add_assoc, show q.1 + q.2 = k by simpa using m, mul_left_comm] at this
      exact sup_le_sup_right (Ideal.mul_le_inf.trans inf_le_right : I ^ q.1 * J ≤ J) _ this⟩
  have mono : Monotone N := fun i j l f h k => Ideal.mem_of_dvd _ (mul_dvd_mul_right (pow_dvd_pow T l) _) (h k)
  obtain ⟨t, ht⟩ := monotone_stabilizes_iff_noetherian.2 inferInstance ⟨N, mono⟩
  refine ⟨t, fun k j x h => ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨a, ma, y, my, e⟩ := Submodule.mem_sup.1 (ih (sup_le_sup_left (Ideal.pow_le_pow_right k.le_succ) J h))
    have ma (c) : c * a ∈ J ⊔ I ^ (k + 1) := Ideal.mem_sup_left (J.mul_mem_left c ma)
    have : ⟨monomial k y, reesAlgebra.monomial_mem.2 my⟩ ∈ N t := (ht _ (le_max_left t j)).ge <| mono (le_max_right t j) fun i => by
      rcases eq_or_ne k i with rfl | n
      · rw [coeff_monomial_same, eq_sub_of_add_eq' e, mul_sub, mul_left_comm]; exact sub_mem (Ideal.mul_mem_left _ _ h) (ma _)
      · simp [coeff_monomial, n]
    convert add_mem (ma (T ^ t)) (this k) using 1
    rw [coeff_monomial_same, ← mul_add, e]; ring

open Bdry in
theorem isOver_of_mul {I : Ideal R} {T a : R} [Regular I T] {y : Bdry I T} (reg : IsLeftRegular (algebraMap R (Bdry I T) a))
    (h : IsOver (algebraMap R _ a * y)) : IsOver y := by
  obtain ⟨c, m, h⟩ := h
  obtain ⟨t, ht⟩ := exists_torsion I (.span {a}) T
  obtain ⟨r, hr⟩ := (ideal I T).exists_pow_inf_eq_pow_smul (Ideal.span {algebraMap R (Bdry I T) a})
  have cl {x b : Bdry I T} {n : ℕ} {J : Ideal _} : x - b * Bdry.inv I T ^ n ∈ J ↔ algebraMap R _ T ^ n * x - b ∈ J := by
    rw [← J.unit_mul_mem_iff_mem ((isUnit_T I T).pow n), mul_sub, mul_left_comm, pow_mul_inv_pow, mul_one]
  refine ⟨c + t, c * r + m + t * (r + 1), over_iff.2 fun k => ?_⟩
  obtain ⟨b, hb⟩ := over_iff.1 h (k + r)
  obtain ⟨b', i, hi⟩ := approx y (k + r + 1)
  rw [cl] at hb hi
  have : T ^ i * b - T ^ (c * (k + r) + m) * b' * a ∈ I ^ (k + r + 1) := by
    rw [← algebraMap_mem_iff (T := T)]
    convert sub_mem (Ideal.mul_mem_left _ (algebraMap R _ (T ^ (c * (k + r) + m) * a)) hi) (Ideal.mul_mem_left _ (algebraMap R _ (T ^ i)) hb) using 1
    simp only [map_sub, map_mul, map_pow]; ring
  obtain ⟨q, e, me, E⟩ := Ideal.mem_span_singleton_sup.1 (ht _ i b (Ideal.mem_span_singleton_sup.2 ⟨_, _, this, add_sub_cancel _ _⟩))
  have E := congrArg (algebraMap R (Bdry I T)) E
  simp only [map_add, map_mul, map_pow] at E
  have ar {z} (h : algebraMap R _ a * z ∈ ideal I T ^ (k + r + 1)) : z ∈ ideal I T ^ (k + 1) := by
    have := hr (k + r + 1) (by omega)
    simp only [smul_eq_mul, Ideal.mul_top, show k + r + 1 - r = k + 1 by omega] at this
    obtain ⟨w, mw, e⟩ := Ideal.mem_mul_span_singleton.1 (Ideal.mul_mono_right inf_le_right (this.le ⟨h, Ideal.mem_span_singleton.2 (dvd_mul_right _ _)⟩))
    exact reg ((mul_comm _ _).trans e) ▸ mw
  refine ⟨q, cl.2 (ar ?_)⟩
  convert add_mem (Ideal.mul_mem_left _ (algebraMap R _ T ^ (t * (k + r + 1))) hb) (Bdry.algebraMap_mem me) using 1
  linear_combination -E

variable {C V V' G : Type} [NontriviallyNormedField C] [NormedAddCommGroup V] [NormedSpace C V] [IsUltrametricDist V] [NormedAddCommGroup V'] [NormedSpace C V']

theorem interpolate {X ι : Type} (W : Submodule C (X → C)) (bd : ∀ g ∈ W, BddAbove (Set.range (‖g ·‖))) (P : AddSubmonoid (X → V'))
    (mem : ∀ g ∈ W, ∀ v, (g · • v) ∈ P) (L : V' →ₗ[C] V) (s : Finset ι) (v : ι → V) (g : ι → X → C) (hg : ∀ i, g i ∈ W) (f : X → V') {ε δ : ℝ}
    (pos : 0 < ε) (lt : ε < δ) (h : ∀ x, ‖L (f x) - ∑ i ∈ s, g i x • v i‖ ≤ ε) : ∃ q ∈ P, ∀ x, ‖L (f x - q x)‖ ≤ δ := by
  classical
  induction s using Finset.induction generalizing g f ε with
  | empty => exact ⟨0, zero_mem _, fun x => by simpa using (h x).trans lt.le⟩
  | insert j s n ih =>
    simp only [Finset.sum_insert n] at h
    by_cases! z : ∀ x, g j x = 0
    · exact ih g hg f pos lt (by simpa [z] using h)
    obtain ⟨x₁, ne⟩ := z
    obtain ⟨η, l, lt⟩ := exists_between lt
    have η0 := pos.trans l
    have : Nonempty X := ⟨x₁⟩
    have le := le_ciSup (bd _ (hg j))
    have M0 := (norm_pos_iff.2 ne).trans_le (le x₁)
    obtain ⟨o, ho⟩ := exists_lt_of_lt_ciSup (mul_lt_of_lt_one_right M0 ((div_lt_one η0).2 l))
    have o0 := (mul_pos M0 (div_pos pos η0)).trans ho
    obtain ⟨u, mu, e, b⟩ : ∃ u ∈ W, (∀ x, u x * g j o = g j x) ∧ ∀ x, ‖u x‖ * ε ≤ η := by
      refine ⟨_, W.smul_mem (g j o)⁻¹ (hg j), fun x => (mul_comm _ _).trans (mul_inv_cancel_left₀ (norm_pos_iff.1 o0) _), fun x => ?_⟩
      rw [← mul_div_assoc, div_lt_iff₀ η0] at ho
      rw [Pi.smul_apply, norm_smul, norm_inv, mul_assoc, inv_mul_le_iff₀ o0]
      exact (mul_le_mul_of_nonneg_right (le x) pos.le).trans ho.le
    obtain ⟨q, mq, H⟩ := ih (fun i => g i - g i o • u) (fun i => sub_mem (hg i) (W.smul_mem _ mu)) (fun x => f x - u x • f o) η0 lt fun x => by
      refine le_of_eq_of_le (congrArg norm ?_) ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((h x).trans l.le)
        (((norm_neg _).trans (norm_smul (u x) _)).trans_le ((mul_le_mul_of_nonneg_left (h o) (norm_nonneg _)).trans (b x)))))
      simp only [← e x, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_smul, mul_comm _ (u x), mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, map_sub, map_smul]
      module
    exact ⟨_, add_mem (mem u mu (f o)) mq, fun x => by rw [Pi.add_apply, ← sub_sub]; exact H x⟩

theorem approx_of_map [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {U : Set (Chars G C)} {f : Chars G C → V'} (L : V' →ₗ[C] V)
    (emb : Topology.IsInducing L) (h : Chars.Approx U fun χ => L (f χ)) : Chars.Approx U f := fun ε pos => by
  obtain ⟨δ, δ0, H⟩ := (emb.basis_nhds (x := 0) Metric.nhds_basis_closedBall).mem_iff.1 (Metric.closedBall_mem_nhds 0 pos)
  obtain ⟨a, ha⟩ := h _ (half_pos δ0)
  let g (g : G) (χ : U) : C := χ.1 g
  have one (x χ) : ‖g x χ‖ ≤ 1 := not_lt.1 fun l => by
    obtain ⟨M, b⟩ := (isCompact_range (Units.continuous_val.comp χ.1.continuous).norm).bddAbove
    obtain ⟨n, l⟩ := pow_unbounded_of_one_lt M l
    exact l.not_ge (b ⟨x ^ n, by simp [g]⟩)
  obtain ⟨q, ⟨b, e⟩, hq⟩ := interpolate (LinearMap.range (Finsupp.linearCombination C g))
    (by rintro _ ⟨c, rfl⟩; refine ⟨∑ i ∈ c.support, ‖c i‖ * 1, Set.forall_mem_range.2 fun χ => ?_⟩
        rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply]
        exact norm_sum_le_of_le _ fun i _ => norm_mul_le_of_le le_rfl (one i χ))
    ⟨⟨{q : U → V' | ∃ a : G →₀ V', ∀ χ, q χ = Chars.poly a χ.1}, fun ⟨a, x⟩ ⟨b, y⟩ => ⟨a + b, by simp [x, y, Chars.poly, Finsupp.sum_add_index']⟩⟩, 0, by simp [Chars.poly]⟩
    (by rintro _ ⟨c, rfl⟩ v; refine ⟨c.mapRange (· • v) (zero_smul _ _), fun χ => ?_⟩
        rw [Chars.poly, Finsupp.sum_mapRange_index (by simp)]
        simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_smul, smul_smul, g, mul_comm])
    L a.support a g (fun i => ⟨.single i 1, by simp⟩) (f ·) (half_pos δ0) (half_lt_self δ0) fun χ => ha χ χ.2
  exact ⟨b, fun χ m => mem_closedBall_zero_iff.1 (H (by simpa [e] using hq ⟨χ, m⟩))⟩

theorem ultra_quot (W : Submodule C V) : IsUltrametricDist (V ⧸ W) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => le_of_forall_pos_le_add fun ε h => by
    obtain ⟨a, rfl, ha⟩ := Submodule.Quotient.norm_mk_lt x h
    obtain ⟨b, rfl, hb⟩ := Submodule.Quotient.norm_mk_lt y h
    exact (Submodule.Quotient.norm_mk_le W (a + b)).trans ((IsUltrametricDist.norm_add_le_max a b).trans ((max_le_max ha.le hb.le).trans (max_add_add_right ..).le))

end ArtinAllFields.EF.An.ContinuationRules
