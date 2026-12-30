import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.ZetaEstimates.Part03
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Reciprocity.FrobeniusExistence
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Places.Part04

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open NumberField
open scoped Pointwise

private theorem on_sum {ι κ : Type} (F : ι → Finset κ) (u : κ → ι) (g : ι → ℝ) (f : κ → ℝ) (hf : Summable f) (f0 : ∀ x, 0 ≤ f x) (g0 : ∀ v, 0 ≤ g v)
    (hu : ∀ v, ∀ Q ∈ F v, u Q = v) (h : ∀ v, g v ≤ ∑ Q ∈ F v, f Q) : ∑' v, g v ≤ ∑' Q, f Q := by
  classical
  refine Real.tsum_le_of_sum_le g0 fun T => (Finset.sum_le_sum fun v _ => h v).trans ?_
  rw [← Finset.sum_biUnion fun v _ v' _ e => Finset.disjoint_left.2 fun Q h1 h2 => e ((hu v Q h1).symm.trans (hu v' Q h2))]
  exact hf.sum_le_tsum _ fun _ _ => f0 _

private theorem on_card {R : Type} [CommRing R] [IsDomain R] [Finite R] {N : ℕ} (hN : 1 < N) (h : ∀ x : R, x ^ N = x) : Nat.card R ≤ N := by
  classical
  have := Fintype.ofFinite R
  let := Fintype.fieldOfDomain R
  rw [Nat.card_eq_fintype_card, ← FiniteField.X_pow_card_sub_X_natDegree_eq R hN]
  exact Polynomial.card_le_degree_of_subset_roots fun x _ => (Polynomial.mem_roots (FiniteField.X_pow_card_sub_X_ne_zero R hN)).2 (by simp [h x])

private theorem on_split (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (L : IntermediateField K Ω) [FiniteDimensional K L] [IsGalois K L]
    [NumberField L] (v : Ideal (𝓞 K)) [hv : v.IsMaximal] (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver v]
    (h : ∀ g q, q.IsMaximal → q.comap (algebraMap (𝓞 K) (𝓞 Ω)) = v → IsFrobeniusElementAt g q → g ∈ L.fixingSubgroup) :
    Ideal.absNorm Q = Ideal.absNorm v ∧ (v.primesOver (𝓞 L)).ncard = Module.finrank K L := by
  have : IsAlgClosure L Ω := ⟨IsAlgClosure.isAlgClosed K, Algebra.IsAlgebraic.tower_top (K := K) L⟩
  obtain ⟨q, hq, e⟩ := gal_over L Ω Q
  have e' : q.comap (algebraMap (𝓞 K) (𝓞 Ω)) = v := by
    rw [Ideal.over_def Q v, ← e]; ext; rfl
  obtain ⟨φ, hφ⟩ := exists_frobenius_of_isMaximal (K := K) q hq
  have hi : Q.inertia (L ≃ₐ[K] L) = ⊥ := by
    rw [← e, ← thIS K Ω L q hq, Subgroup.map_eq_bot_iff, IntermediateField.restrictNormalHom_ker]
    exact fun t ht => (Subgroup.mul_mem_cancel_right _ (h φ q hq e' hφ)).1 (h _ q hq e' (frobenius_inertia_mul hφ ht))
  have h1 : 1 < Ideal.absNorm v := by
    have := mt Ideal.absNorm_eq_zero_iff.1 (ringOfIntegers_ne_bot_of_isMaximal hv)
    have := mt Ideal.absNorm_eq_one_iff.1 hv.ne_top
    omega
  have h2 : Ideal.absNorm Q ≤ Ideal.absNorm v := by
    have : Finite (𝓞 L ⧸ Q) := Ideal.finiteQuotientOfFreeOfNeBot Q (ringOfIntegers_ne_bot_of_isMaximal ‹_›)
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    refine on_card h1 fun x => ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h3 := hφ (algebraMap (𝓞 L) (𝓞 Ω) x)
    have h4 : φ • algebraMap (𝓞 L) (𝓞 Ω) x = algebraMap (𝓞 L) (𝓞 Ω) x := RingOfIntegers.ext (h φ q hq e' hφ (x : L))
    rw [h4, e', ← map_pow, ← map_sub, ← Ideal.mem_comap, e, ← Ideal.Quotient.eq, map_pow] at h3
    exact h3.symm
  have h3 : Ideal.absNorm Q = Ideal.absNorm v ^ Q.inertiaDeg (𝓞 K) := by
    rw [← Ideal.absNorm_relNorm (𝓞 K), Ideal.relNorm_eq_pow_of_isMaximal Q v, map_pow]
  have h4 : Q.inertiaDeg (𝓞 K) = 1 := by
    refine le_antisymm ((Nat.pow_le_pow_iff_right h1).1 (by rwa [← h3, pow_one])) (Nat.pos_of_ne_zero fun e => ?_)
    rw [e, pow_zero, Ideal.absNorm_eq_one_iff] at h3
    exact Ideal.IsMaximal.ne_top ‹_› h3
  have : Finite (𝓞 K ⧸ v) := Ideal.finiteQuotientOfFreeOfNeBot v (ringOfIntegers_ne_bot_of_isMaximal hv)
  have h5 := Ideal.ncard_primesOver_mul_card_inertia_mul_finrank (G := L ≃ₐ[K] L) v Q
  rw [h4, hi, IsGalois.card_aut_eq_finrank] at h5
  exact ⟨by rw [h3, h4, pow_one], by simpa using h5⟩

theorem frobenius_generation_of_lemmas : EulerProductEstimate → DedekindZetaPoleEstimate → IdealSetExtensionLemma → FrobeniusGeneration := by
  intro hE hZ hS K Ω _ _ _ _ _ H m hm hH h
  classical
  have := isProfiniteGroup_galoisGroup K Ω
  have := Subgroup.quotient_finite_of_isOpen H hH
  have : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hc := H.normalCore_isClosed (H.isClosed_of_isOpen hH)
  obtain ⟨L, e⟩ : ∃ L : IntermediateField K Ω, L.fixingSubgroup = H.normalCore := ⟨_, InfiniteGalois.fixingSubgroup_fixedField (⟨H.normalCore, hc⟩ : ClosedSubgroup _)⟩
  obtain ⟨_, _⟩ := (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois L).1
    (e ▸ ⟨H.normalCore.isOpen_of_isClosed_of_finiteIndex hc, H.normalCore_normal⟩)
  have : NumberField L := .of_module_finite K L
  obtain ⟨C, hC⟩ := abs_primeIdealSeries_sub_log_le hE hZ L
  obtain ⟨c, c', -, hz⟩ := hZ L
  have key := hS K K {v | (m : 𝓞 K) ∉ v} m (Module.finrank K L) hm
    (fun Q _ h2 _ h3 => h2 (by simpa [Ideal.mem_comap] using Ideal.relNorm_le_comap (𝓞 K) Q h3)) ⟨C, fun s h1 h2 => by
      have r0 : ∀ n : ℕ, 0 ≤ (n : ℝ) ^ (-s) := fun n => Real.rpow_nonneg (Nat.cast_nonneg _) _
      refine le_trans ?_ (sub_le_iff_le_add'.1 (abs_le.1 (hC s h1 h2)).2)
      unfold Ps
      rw [← tsum_mul_left]
      have f0 : ∀ Q : Ideal (𝓞 L), 0 ≤ if Q.IsMaximal then 1 * (Ideal.absNorm Q : ℝ) ^ (-s) else 0 := fun Q => by split_ifs <;> simp [r0]
      refine on_sum (fun v => if v.IsMaximal then IsDedekindDomain.primesOverFinset v (𝓞 L) else ∅) (Ideal.under (𝓞 K)) _ _
        ((hz s h1 h2).1.of_nonneg_of_le f0 fun Q => by split_ifs <;> simp [r0]) f0 (fun v => mul_nonneg (Nat.cast_nonneg _) ?_) (fun v Q hQ => ?_) fun v => ?_
      · split_ifs
        · exact mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (r0 _)
        · rfl
      · split_ifs at hQ with hv
        · exact ((IsDedekindDomain.mem_primesOverFinset_iff (ringOfIntegers_ne_bot_of_isMaximal hv) _).1 hQ).2.over.symm
        · simp at hQ
      · by_cases hv : v.IsMaximal; swap
        · simp [hv]
        by_cases hv' : (m : 𝓞 K) ∈ v
        · simpa [hv, hv'] using Finset.sum_nonneg fun Q _ => f0 Q
        have k : ∀ Q ∈ v.primesOver (𝓞 L), Q.IsMaximal ∧ Ideal.absNorm Q = Ideal.absNorm v ∧ (v.primesOver (𝓞 L)).ncard = Module.finrank K L := fun Q ⟨_, _⟩ => by
          have := Ideal.IsMaximal.of_liesOver_isMaximal Q v
          refine ⟨this, on_split K Ω L v Q fun g q hq e' hg => e ▸ fun t => h _ _ ?_ ?_ (frobenius_conj_smul hg t)⟩
          · exact CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := 𝓞 K) _ (by rwa [comap_smul_ideal_ringOfIntegers, e'])
          · rwa [← map_natCast (algebraMap (𝓞 K) (𝓞 Ω)), ← Ideal.mem_comap, comap_smul_ideal_ringOfIntegers, e']
        obtain ⟨Q, hQ⟩ : Nonempty (v.primesOver (𝓞 L)) := inferInstance
        rw [if_pos hv, if_pos hv, Finset.sum_congr rfl fun P hP => by
          obtain ⟨k1, k2, -⟩ := k P ((IsDedekindDomain.mem_primesOverFinset_iff (ringOfIntegers_ne_bot_of_isMaximal hv) _).1 hP)
          rw [if_pos k1, k2], ← (k Q hQ).2.2, ← IsDedekindDomain.coe_primesOverFinset (ringOfIntegers_ne_bot_of_isMaximal hv), Set.ncard_coe_finset]
        simp [hv']⟩
  have h1 : Module.finrank K L = 1 := le_antisymm (by simpa using key) Module.finrank_pos
  rw [IntermediateField.finrank_eq_one_iff.1 h1, IntermediateField.fixingSubgroup_bot] at e
  exact top_le_iff.1 (e.le.trans H.normalCore_le)
end ProPGrothendieck.MeasureValuedCocycles
