import Gln.ForMathlib.LinearAlgebra.Subspace.Avoidance
import Gln.ForMathlib.NumberField.Adelic.Duality
later_mathlib

open Module Function Real IsDedekindDomain Submodule Finset
open scoped ComplexConjugate

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {r : Place K → ℝ}

variable (K) in
class HasBasesInIntervals : Prop where
  exists_basis {r : Place K → ℝ} (hr : r.HasFiniteSupport) (mem : ∀ w, r w ∈ w.valueGroup)
    (volume : logDegreeRootDiscr K - log (finrank ℚ K) ≤ placeAverage r) :
    ∃ b : Basis (Fin (finrank ℚ K)) ℚ K, ∀ i w, w.abs (b i) ≤ exp (r w)

instance (priority := low) : HasBasesInIntervals K where
  exists_basis {r} hr mem volume := by
    let N : AdelicNorm K K Unit :=
      { forms _ := .pi fun _ ↦ .id
        side w _ := r w
        injective _ _ _ eq := congrFun eq ()
        finite_range := Set.finite_range_const
        hasFiniteSupport_side := hr.subset fun w ↦ by simp [funext_iff]
        side_mem w _ := mem w }
    let s := -(logRootDiscr K + 6 * (1 + log (finrank ℚ K)))
    have near : N.MeanLogDistLE ⊥ (-placeAverage r) 1 :=
      ⟨(-r ·), hr.neg, by simp, by simp [N, AdelicNorm.toFun]⟩
    have long (φ) (short : N.IsShortForm ⊤ (-s) φ) : φ = 0 :=
      LinearMap.ext_ring <| by_contra fun ne ↦ by
      have nonneg : 0 ≤ -s + -placeAverage r := short.add_nonneg near bot_le mem_top ne
      linarith [logDegreeRootDiscr.eq_def K, log_natCast_nonneg (finrank ℚ K)]
    have killed (z φ) (short : N.IsShortForm (.map .id ⊤) (-s) φ) : φ z = 0 := by
      simp [long φ (by simpa using short)]
    have spans (z) : z ∈ span ℚ {z ∈ ⊤ | N.IsShort 0 z} :=
      N.mem_span_isShort_of_le .id mem_top (killed z) ℚ (by simp [s])
    obtain ⟨b, short⟩ := (finBasis ℚ K).exists_forall_mem_of_span_eq_top (eq_top_iff'.2 spans)
    exact ⟨b, fun i w ↦ by simpa using! N.isShort_iff.1 (short i).2 w ()⟩

instance : HasBasesInIntervals ℚ where
  exists_basis {r} hr mem volume := by
    obtain ⟨n, finite, hn⟩ := exists_forall_eq_mul_valueGroupStep hr mem
    obtain ⟨I, hI, count_eq⟩ := FractionalIdeal.exists_count_eq ℚ finite.neg
    have : IsPrincipalIdealRing (𝓞 ℚ) := .of_surjective _ Rat.ringOfIntegersEquiv.symm.surjective
    obtain ⟨q, rfl⟩ : ∃ q, I = .spanSingleton _ q := ⟨_, I.eq_spanSingleton_of_principal⟩
    have ne : q ≠ 0 := by simpa [FractionalIdeal.spanSingleton_eq_zero_iff] using hI
    have log_eq (v) : log ((Place.finite v).abs q) = r (.finite v) := by
      simp [Place.log_abs_finite, v.ord_eq_count ne, count_eq, hn]
    have log_le (w : InfinitePlace ℚ) : log (w q) ≤ r (.infinite w) := by
      have split : r = fun v ↦ log (v.abs q) + v.arch * (r (.infinite w) - log (w q)) :=
        funext (Place.rec (fun w' ↦ by simp [Subsingleton.elim w' w]) (by simp [log_eq]))
      rw [split, placeAverage_add, placeAverage_log_abs, placeAverage_arch_mul] at volume
      linarith [one_le_logDegreeRootDiscr ℚ, show log (finrank ℚ ℚ) = 0 by simp]
    obtain ⟨b, hb⟩ :=
      (finBasis ℚ ℚ).exists_forall_mem_of_span_eq_top (Ideal.span_singleton_eq_top.2 ne.isUnit)
    exact ⟨b, fun i w ↦ hb i ▸ le_exp_of_log_le (w.rec log_le fun v ↦ (log_eq v).le)⟩

section Interval

variable [HasBasesInIntervals K] (hr : r.HasFiniteSupport) (mem : ∀ w, r w ∈ w.valueGroup)
  (volume : logDegreeRootDiscr K ≤ placeAverage r)
include hr mem volume

theorem exists_ne_zero_abs_le_exp : ∃ c : K, c ≠ 0 ∧ ∀ w, w.abs c ≤ exp (r w) :=
  have ⟨b, hb⟩ :=
    HasBasesInIntervals.exists_basis hr mem ((sub_le_self _ (log_natCast_nonneg _)).trans volume)
  ⟨b ⟨0, finrank_pos⟩, b.ne_zero _, hb _⟩

theorem exists_abs_le_and_norm_sub_le {x : (K →+* ℂ) → ℂ}
    (hx : ∀ σ, x (ComplexEmbedding.conjugate σ) = conj (x σ)) :
    ∃ z : K, (∀ v, (Place.finite v).abs z ≤ exp (r (.finite v))) ∧
      ∀ σ : K →+* ℂ, ‖x σ - σ z‖ ≤ exp (r (.infinite (.mk σ))) := by
  set d := finrank ℚ K
  have pos : (0 : ℝ) < d := mod_cast finrank_pos
  have large : logDegreeRootDiscr K - log d ≤ placeAverage fun w ↦ r w - w.arch * log d := by
    grw [placeAverage_sub, placeAverage_arch_mul, volume]
  obtain ⟨e, he⟩ := HasBasesInIntervals.exists_basis (by fun_prop) (by simp [sub_mem, mem]) large
  obtain ⟨c, hc⟩ : ∃ c : _ → ℝ, ∀ σ, x σ = ∑ i, c i * σ (e i) :=
    exists_eq_sum_real_mul_embedding_of_conj _ hx
  refine ⟨∑ i, ⌊c i⌋ * e i, fun v ↦ ?_, fun σ ↦ ?_⟩
  · simpa using (Place.finite v).abs_sum_intCast_mul_le _ (exp_nonneg _) fun i _ ↦ he i _
  have e_le (i) : ‖σ (e i)‖ ≤ exp (r (.infinite (.mk σ))) / d := by
    simpa [exp_sub, exp_log, pos] using he i (.infinite (.mk σ))
  calc _ = ‖∑ i, Int.fract (c i) • σ (e i)‖ := by
        simp [hc, Int.fract, sub_mul, -Int.self_sub_floor]
    _ ≤ ∑ _ : Fin d, 1 * (exp (r (.infinite (.mk σ))) / d) := by
        grw [norm_sum_le, norm_smul_le, e_le,
          (norm_of_nonneg (Int.fract_nonneg _)).le, Int.fract_lt_one]
    _ = _ := by simp [field]

end Interval

variable (K) in
theorem exists_basis_house_le : ∃ b : Basis (Fin (finrank ℚ K)) ℚ K,
    ∀ i, IsIntegral ℤ (b i) ∧ house (b i) ≤ exp (logDegreeRootDiscr K) := by
  obtain ⟨b, hb⟩ :=
    HasBasesInIntervals.exists_basis (r := fun w : Place K ↦ w.arch * logDegreeRootDiscr K)
      (by fun_prop) (by simp) (by simp [log_natCast_nonneg])
  exact ⟨b, fun i ↦ ⟨isIntegral_of_abs_le (hb i),
    house_le_iff_forall_infinitePlace.2 fun w ↦ by simpa using hb i (.infinite w)⟩⟩

variable (K) in
theorem exists_basis_absLogHeight₁_le :
    ∃ b : Basis (Fin (finrank ℚ K)) ℚ K, ∀ i, absLogHeight₁ (b i) ≤ logDegreeRootDiscr K :=
  (exists_basis_house_le K).imp fun _ hb i ↦
    absLogHeight₁_le_of_house_le (hb i).1 (zero_le_one.trans (one_le_logDegreeRootDiscr K)) (hb i).2

variable (K) in
theorem exists_injective_house_le : ∃ θ : 𝓞 K, Injective (fun σ : K →+* ℂ ↦ σ θ) ∧
    house (θ : K) ≤ finrank ℚ K ^ 3 * exp (logDegreeRootDiscr K) := by
  classical
  obtain ⟨b, hb⟩ := exists_basis_house_le K
  have differ (p : (K →+* ℂ) × (K →+* ℂ)) (ne : p ∈ univ.offDiag) :
      ∃ j, p.1 (b j) - p.2 (b j) ≠ 0 := by
    contrapose! ne with same
    simpa [DFunLike.ext_iff] using b.ext (f₁ := p.1.toRatAlgHom.toLinearMap)
      (f₂ := p.2.toRatAlgHom.toLinearMap)
      fun j ↦ sub_eq_zero.1 (same j)
  obtain ⟨a, a_le, ne⟩ := exists_nat_sum_mul_ne_zero _ _ differ
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝓞 K, θ = ∑ j, a j * b j :=
    ⟨⟨∑ j, a j * b j, IsIntegral.sum _ fun j _ ↦ (isIntegral_natCast _).mul (hb j).1⟩, rfl⟩
  refine ⟨θ, fun σ τ eq ↦ by_contra fun apart ↦ ne (σ, τ) (by simpa) ?_, ?_⟩
  · simpa [hθ, mul_sub, sub_eq_zero] using eq
  · calc _ ≤ ∑ j, a j * house (b j) := by simp only [hθ, ← house_nat_mul, house_sum_le_sum_house]
      _ ≤ _ := by
        grw [(hb _).2, a_le, offDiag_card, Nat.sub_le]
        simp [Embeddings.card, pow_three, mul_assoc]

theorem exists_integer_norm_sub_le {x : (K →+* ℂ) → ℂ}
    (hx : ∀ σ, x (ComplexEmbedding.conjugate σ) = conj (x σ)) :
    ∃ u : 𝓞 K, ∀ σ : K →+* ℂ, ‖x σ - σ u‖ ≤ exp (logDegreeRootDiscr K) := by
  obtain ⟨u, integral, near⟩ :=
    exists_abs_le_and_norm_sub_le (r := (·.arch * logDegreeRootDiscr K)) (by fun_prop) (by simp)
      (by simp) hx
  exact ⟨⟨u, Place.isIntegral_iff_abs_finite_le_one.2 (by simpa using integral)⟩,
    by simpa using! near⟩

end NumberField
