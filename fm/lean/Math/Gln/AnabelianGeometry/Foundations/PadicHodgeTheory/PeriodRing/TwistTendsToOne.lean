import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRing.GeometricSeriesNorms
noncomputable section
open Classical Matrix Filter
namespace PadicSections.G.HilbertFormsHodgeTate
open PadicSections.G.SectionDatumSenTheory

theorem B3e_of (h1 : B1) (h2 : B2) : B3e := by
  intro l _ B _ O sh k ϖ q R _ D te θ t X u hB ht hX hu ε hε
  have H1 := h1 l B O sh k ϖ q R D te θ hB
  have H2 := h2 l B O sh k ϖ q R D te θ t X hB ht hX
  obtain ⟨θ₀, hT⟩ := D.uf.2.1
  have hϖ : ϖ ≠ 0 := D.uf.1.1
  have hϖc : (ϖ : ℂ_[l]) ≠ 0 := by exact_mod_cast hϖ
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (norm_natCast_prime_padicComplex_lt_one l)
  have hbij : Function.Bijective fun a : B => a ^ (l ^ N) := by
    have := hT.perf.iterate N
    rwa [pow_iterate] at this
  obtain ⟨tN, htN⟩ := hbij.2 (t : B)
  simp only at htN
  have hLpos : 0 < l ^ N := pow_pos (Fact.out : l.Prime).pos N
  have htNO : tN ∈ O := by
    rw [hT.mem]
    have h := congrArg (fun b => ‖sh b‖) htN
    simp only [map_pow, norm_pow] at h
    have h' : ‖sh (t : B)‖ ≤ 1 := (hT.mem _).mp t.2
    rw [← h] at h'
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hLpos.ne').mp h'
  have hw0 : sh tN ^ (l ^ N) = (ϖ : ℂ_[l]) := by rw [← map_pow, htN, ht]
  have hw0ne : sh tN ≠ 0 := by
    intro h; rw [h, zero_pow hLpos.ne'] at hw0; exact hϖc hw0.symm
  have hint : IsIntegral ℚ_[l] (sh tN) := by
    have := k.2
    have hi : IsIntegral ℚ_[l] ((ϖ : k.1) : ℂ_[l]) :=
      (Algebra.IsIntegral.isIntegral (R := ℚ_[l]) ϖ).map k.1.val
    rw [← hw0] at hi
    exact IsIntegral.of_pow hLpos hi
  let k' : FinitePadicSubfield l := ⟨k.1 ⊔ IntermediateField.adjoin ℚ_[l] {sh tN}, by
    have := k.2
    have := IntermediateField.adjoin.finiteDimensional hint
    infer_instance⟩
  refine ⟨k', fun σ hσ' => ?_⟩
  have hσ : IsIsometryFixingField k σ := ⟨hσ'.1, fun a ha => hσ'.2 a (le_sup_left (a := k.1) ha)⟩
  have hσw : σ (sh tN) = sh tN :=
    hσ'.2 _ (le_sup_right (a := k.1) (IntermediateField.mem_adjoin_simple_self ℚ_[l] (sh tN)))
  obtain ⟨⟨g, hg⟩, _⟩ := H1.2.2 σ hσ
  let tNO : O := ⟨tN, htNO⟩
  have htN0 : tN ≠ 0 := by intro h; rw [h, map_zero] at hw0ne; exact hw0ne rfl
  have hηsh : sh ((g tNO : B) / tN) = 1 := by
    rw [map_div₀, (hg tNO).1]
    change σ (sh tN) / sh tN = 1
    rw [hσw, div_self hw0ne]
  have hηO : (g tNO : B) / tN ∈ O := by rw [hT.mem, hηsh, norm_one]
  let η : O := ⟨_, hηO⟩
  have htt : t = tNO ^ (l ^ N) := Subtype.ext (by simp [tNO, htN])
  have hgt : g t = η ^ (l ^ N) * t := by
    apply Subtype.ext
    rw [htt, map_pow]
    push_cast
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ htN0)]
  have hte : ((te (g t) : D.A) : R) = ((te η : D.A) : R) ^ (l ^ N) * te t := by
    rw [hgt, map_mul, map_pow]; simp
  have hθη : θ (te η) = 1 := by rw [(hB.1 η).2]; exact hηsh
  obtain ⟨w, hw⟩ := ((H2.1 (((te η : D.A) : R) - 1)).2.1).mp (by rw [map_sub, hθη, map_one, sub_self])
  have hwn : ‖w‖ ≤ 1 := by
    rw [← (H2.1 w).1, ← hw]
    have := D.uf.2.2.2
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.isNonarchimedean_norm _ _).trans (max_le (bmaxPeriodRing_norm_coe_le_one D _) ?_)
    show ‖(-1 : R)‖ ≤ 1
    rw [norm_neg]
    simpa using bmaxPeriodRing_norm_coe_le_one D (1 : D.A)
  obtain ⟨hz1, hz2⟩ := mul_neg_geom_sum_and_theta_neg_geom_sum θ X (te η : R) w (l ^ N) hθη hw
  set z := -(w * ∑ i ∈ Finset.range (l ^ N), ((te η : D.A) : R) ^ i)
  have hac := congrArg (D.ac σ) hX
  rw [map_mul, map_sub, (D.act σ hσ).2.1 ϖ, hu σ hσ, (hg t).2, hte] at hac
  have key : X * (D.al ϖ * u σ) = X * (D.al ϖ + z * te t) := by
    linear_combination hac - ((te t : D.A) : R) * hz1 - hX
  have hcan : D.al ϖ * u σ = D.al ϖ + z * te t := by
    have h0 : X * (D.al ϖ * u σ - (D.al ϖ + z * te t)) = 0 := by rw [mul_sub, key, sub_self]
    have := (H2.1 (D.al ϖ * u σ - (D.al ϖ + z * te t))).1
    rw [h0, norm_zero] at this
    exact sub_eq_zero.mp (norm_eq_zero.mp this.symm)
  have hθ := congrArg θ hcan
  rw [map_mul, map_add, map_mul, hB.2.1, (hB.1 t).2, ht] at hθ
  have hd : θ (u σ) - 1 = θ z := by
    have : (ϖ : ℂ_[l]) * (θ (u σ) - 1 - θ z) = 0 := by linear_combination hθ
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hϖc)
  show ‖θ (u σ) - 1‖ ≤ ε
  rw [hd, hz2, norm_neg, norm_mul, Nat.cast_pow, norm_pow]
  calc ‖θ w‖ * ‖(l : ℂ_[l])‖ ^ N ≤ 1 * ‖(l : ℂ_[l])‖ ^ N :=
        mul_le_mul_of_nonneg_right ((hB.2.2 w).trans hwn) (by positivity)
    _ ≤ ε := by rw [one_mul]; exact hN.le
end PadicSections.G.HilbertFormsHodgeTate
