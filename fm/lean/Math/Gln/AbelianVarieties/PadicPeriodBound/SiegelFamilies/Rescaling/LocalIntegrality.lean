import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Rescaling.Defs

noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.L
variable {p : ℕ} [Fact p.Prime] {σ : Type}

def W (io : ℂ →+* ℂ_[p]) : Subring ℂ where
  carrier := {x | ‖io x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    change ‖io _‖ ≤ 1
    rw [map_mul, norm_mul]; exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    change ‖io _‖ ≤ 1
    rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

variable {io : ℂ →+* ℂ_[p]}
theorem mem_W {x} : x ∈ W io ↔ ‖io x‖ ≤ 1 := Iff.rfl

theorem norm_p : ‖(p : ℂ_[p])‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
  exact Padic.norm_p_lt_one

theorem p_ne : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero

theorem pow_W (x : ℂ) : ∃ k : ℕ, (p : ℂ) ^ k * x ∈ W io := by
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (norm_p (p := p))).mul_const ‖io x‖
  obtain ⟨k, hk⟩ := (this.eventually (ge_mem_nhds (show 0 * ‖io x‖ < 1 by simp))).exists
  exact ⟨k, by rwa [mem_W, map_mul, map_pow, map_natCast, norm_mul, norm_pow]⟩

theorem integers_le_valuationSubring {K : IntermediateField ℚ ℂ} : IntegersAwayFrom₂ K 1 ≤ W io := fun _ hc =>
  int_norm io (fun r : ℤ => by simpa using IsUltrametricDist.norm_intCast_le_one ℂ_[p] r) (mem_localizedIntegers_one_iff.1 hc).2

open NumberField in
theorem kappa_one {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K] {x : ℂ} (hx : x ∈ K) (h : x ∈ W io) :
    ∃ κ ∈ IntegersAwayFrom₂ K 1, ‖io κ‖ = 1 ∧ κ * x ∈ IntegersAwayFrom₂ K 1 := by
  haveI : NumberField K := {}
  let j : 𝓞 K →+* ℂ := (algebraMap K ℂ).comp (algebraMap (𝓞 K) K)
  have hj : ∀ z, j z ∈ IntegersAwayFrom₂ K 1 := fun z => mem_localizedIntegers_one_iff.2 ⟨(z : K).2, (RingOfIntegers.isIntegral z).map j.toIntAlgHom⟩
  have hn : ∀ z, ‖io (j z)‖ ≤ 1 := fun z => integers_le_valuationSubring (hj z)
  let P : Ideal (𝓞 K) :=
    { carrier := {z | ‖io (j z)‖ < 1}
      add_mem' := fun {a b} ha hb => by
        change ‖io _‖ < 1
        rw [map_add, map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
      zero_mem' := by simp
      smul_mem' := fun a b hb => by
        change ‖io (j (a * b))‖ < 1
        rw [map_mul, map_mul, norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right (hn a) (norm_nonneg _) hb }
  have hP : ∀ z, z ∉ P → ‖io (j z)‖ = 1 := fun z k => le_antisymm (hn z) (not_lt.1 k)
  haveI : P.IsPrime := by
    refine ⟨(Ideal.ne_top_iff_one _).2 fun k : ‖io (j 1)‖ < 1 => by simp at k, fun {a b} (k : ‖io (j (a * b))‖ < 1) => ?_⟩
    by_contra hc
    rw [map_mul, map_mul, norm_mul, hP a fun u => hc (.inl u), hP b fun u => hc (.inr u)] at k
    simp at k
  have h0 : P ≠ ⊥ := fun e => by
    have : (p : 𝓞 K) ∈ P := by change ‖io (j p)‖ < 1; simpa using norm_p (p := p)
    rw [e, Ideal.mem_bot] at this
    exact (Fact.out : p.Prime).ne_zero (by exact_mod_cast this)
  haveI := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 K) h0 (Localization.AtPrime P)
  obtain ⟨a, b, hb, e⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (⟨x, hx⟩ : K)
  have hb' : j b ≠ 0 := by
    have := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := K) hb
    exact fun u => this ((algebraMap K ℂ).injective (u.trans (map_zero _).symm))
  have e' : j a = x * j b := by
    have := congrArg (algebraMap K ℂ) e
    rw [map_div₀] at this
    exact (div_eq_iff hb').1 this
  have key : ∀ u v : 𝓞 K, ∀ c, algebraMap _ (Localization.AtPrime P) u * c = algebraMap _ _ v → ∃ r s, s ∉ P ∧ j u * j r = j v * j s := by
    intro u v c k
    obtain ⟨⟨r, s⟩, k'⟩ := IsLocalization.surj P.primeCompl c
    refine ⟨r, s, s.2, ?_⟩
    rw [← map_mul, ← map_mul]
    congr 1
    apply IsLocalization.injective (Localization.AtPrime P) P.primeCompl_le_nonZeroDivisors
    rw [map_mul, map_mul, ← k, ← k', mul_assoc]
  obtain ⟨c, k | k⟩ := ValuationRing.cond (algebraMap _ (Localization.AtPrime P) a) (algebraMap _ _ b)
  · obtain ⟨r, s, hs, u⟩ := key _ _ _ k
    have u' : j r * x = j s := mul_left_cancel₀ hb' (by rw [← u, e']; ring)
    refine ⟨j r, hj r, le_antisymm (hn r) ?_, u' ▸ hj s⟩
    rw [← hP s hs, ← u', map_mul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) h
  · obtain ⟨r, s, hs, u⟩ := key _ _ _ k
    have u' : j s * x = j r := mul_left_cancel₀ hb' (by rw [u, e']; ring)
    exact ⟨j s, hj s, hP s hs, u' ▸ hj r⟩

theorem kappa {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K] {S : Set ℂ} (hS : S.Finite) (h : ∀ x ∈ S, x ∈ K ∧ x ∈ W io) :
    ∃ κ ∈ IntegersAwayFrom₂ K 1, ‖io κ‖ = 1 ∧ ∀ x ∈ S, κ * x ∈ IntegersAwayFrom₂ K 1 := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨1, one_mem _, by simp, by simp⟩
  | @insert a S _ _ ih =>
    obtain ⟨κ, h1, h2, h3⟩ := ih fun x k => h x (.inr k)
    obtain ⟨κ', k1, k2, k3⟩ := kappa_one (h a (.inl rfl)).1 (h a (.inl rfl)).2
    refine ⟨κ * κ', mul_mem h1 k1, by rw [map_mul, norm_mul, h2, k2, one_mul], ?_⟩
    rintro x (rfl | k)
    · rw [mul_assoc]; exact mul_mem h1 k3
    · rw [mul_right_comm]; exact mul_mem (h3 x k) k1

open Polynomial in
theorem sheets_integral (S : Subring ℂ) {A : ℂ[X]} (hm : A.Monic) (hs : A.Separable) (h1 : ∀ a, A.eval a = 0 → a ∈ S)
    (h2 : ∀ a a', A.eval a = 0 → A.eval a' = 0 → (a - a')⁻¹ ∈ S) : (∀ a, A.eval a = 0 → (A.derivative.eval a)⁻¹ ∈ S) ∧
    (∀ B : ℂ[X], B.degree < A.degree → (∀ a, A.eval a = 0 → B.eval a ∈ S) → ∀ k, B.coeff k ∈ S) ∧ ∀ k, A.coeff k ∈ S := by
  classical
  let s : Finset ℂ := ⟨A.roots, nodup_roots hs⟩
  have hr : ∀ a, a ∈ s ↔ A.eval a = 0 := fun a => mem_roots hm.ne_zero
  have e : A = Lagrange.nodal s id := (IsAlgClosed.splits A).eq_prod_roots_of_monic hm
  let R := (mapRingHom S.subtype).range
  have hR : ∀ B ∈ R, ∀ k, B.coeff k ∈ S := fun B hB k => by simpa using (mem_map_range _).1 hB k
  have hC : ∀ a ∈ S, C a ∈ R := fun a ha => ⟨C ⟨a, ha⟩, by simp⟩
  have hX : X ∈ R := ⟨X, by simp⟩
  refine ⟨fun a ha => ?_, fun B hB hv => hR B ?_, hR A ?_⟩
  · have := Lagrange.eval_nodal_derivative_eval_node_eq (v := id) ((hr a).2 ha)
    rw [← e, Lagrange.eval_nodal] at this
    rw [show A.derivative.eval a = _ from this, ← Finset.prod_inv_distrib]
    exact prod_mem fun b hb => h2 _ _ ha ((hr b).1 (Finset.mem_of_mem_erase hb))
  · rw [e, Lagrange.degree_nodal] at hB
    rw [Lagrange.eq_interpolate (v := id) Function.injective_id.injOn hB, Lagrange.interpolate_apply]
    refine sum_mem fun a ha => mul_mem (hC _ (hv a ((hr a).1 ha))) (prod_mem fun b hb => ?_)
    have hb' := (hr b).1 (Finset.mem_of_mem_erase hb)
    exact mul_mem (hC _ (h2 _ _ ((hr a).1 ha) hb')) (sub_mem hX (hC _ (h1 _ hb')))
  · rw [e]
    exact prod_mem fun b hb => sub_mem hX (hC _ (h1 _ ((hr b).1 hb)))

end MumfordTateTateForms.LG.LevelRing.L
