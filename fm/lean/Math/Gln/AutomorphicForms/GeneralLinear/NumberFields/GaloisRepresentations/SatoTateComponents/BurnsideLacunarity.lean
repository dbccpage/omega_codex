import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateComponents.ComponentAverages

open NumberField Filter RamanujanSelberg Matrix MeasureTheory Topology MvPolynomial
open ModelCorollaries.Statement (HasMean Equidistributed Rep)
open Subgroup (connectedComponentOfOne)
open Automorphic (IsChar)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Link.SatoTateComponents
open GeneralLinearForms.SatakeSystemBackground
open GeneralLinearForms.Link.ST (Irr traceNormSq)

namespace BurnsideLacunarity
theorem isIntegral_trace {d N : ℕ} (hN : 0 < N) {U : Matrix (Fin d) (Fin d) ℂ} (h : U ^ N = 1) : IsIntegral ℤ U.trace := by
  rw [trace_eq_sum_roots_charpoly]
  refine IsIntegral.multiset_sum fun z hz => .of_pow hN ?_
  have := spectrum.pow_mem_pow U N (mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots hz))
  rcases subsingleton_or_nontrivial (Matrix (Fin d) (Fin d) ℂ) with _ | _
  · simp at this
  rw [h, spectrum.one_eq] at this
  exact this ▸ isIntegral_one

theorem esymm_mem {ι : Type} [Fintype ι] {q : ι → ℂ} (S : Subfield ℂ) (h : ∀ k, ∑ i, q i ^ k ∈ S) (k : ℕ) : aeval q (esymm ι ℂ k) ∈ S := by
  induction k using Nat.strong_induction_on with | _ k ih =>
  rcases k.eq_zero_or_pos with rfl | hk
  · simp
  have e := congr(aeval q $(mul_esymm_eq_sum ι ℂ k))
  simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum, psum, aeval_X] at e
  rw [← (inv_mul_eq_iff_eq_mul₀ (by exact_mod_cast hk.ne')).2 e.symm]
  have n (j : ℕ) : (-1 : ℂ) ^ j ∈ S := pow_mem (neg_mem (one_mem _)) _
  exact mul_mem (inv_mem (natCast_mem _ _)) (mul_mem (n _) (sum_mem fun a ha => mul_mem (mul_mem (n _) (ih _ (Finset.mem_filter.1 ha).2)) (h _)))

theorem eq_one {ι : Type} [Fintype ι] {q : ι → ℝ} (p : ∀ i, 0 < q i) (int : ∀ i, IsIntegral ℤ (q i : ℂ)) (h : ∀ k, ∃ m : ℕ, ∑ i, (q i : ℂ) ^ k = m)
    (s : ∑ i, q i = Nat.card ι) (i : ι) : q i = 1 := by
  obtain ⟨r, e⟩ := esymm_mem (algebraMap ℚ ℂ).fieldRange (fun k => have ⟨m, e⟩ := h k; e ▸ natCast_mem _ _) (Finset.univ : Finset ι).card
  simp only [esymm, Finset.powersetCard_self, Finset.sum_singleton, map_prod, aeval_X] at e
  obtain ⟨z, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (show IsIntegral ℤ r from isIntegral_algebraMap_iff.1 (show IsIntegral ℤ (algebraMap ℚ ℂ r) from e ▸ IsIntegral.prod _ fun i _ => int i))
  have e : (z : ℝ) = ∏ i, q i := by apply Complex.ofReal_injective; simpa using e
  have one : (1 : ℝ) ≤ ∏ i, q i := by
    have : (0 : ℝ) < z := e ▸ Finset.prod_pos fun i _ => p i
    rw [← e]; exact_mod_cast (show 0 < z by exact_mod_cast this)
  by_contra ne
  have := Finset.sum_lt_sum (s := .univ) (fun i _ => Real.log_le_sub_one_of_pos (p i)) ⟨i, Finset.mem_univ i, Real.log_lt_sub_one_of_pos (p i) ne⟩
  rw [← Real.log_prod fun i _ => (p i).ne', Finset.sum_sub_distrib, s] at this
  exact (Real.log_nonneg one).not_gt (by simpa using this)
end BurnsideLacunarity

theorem burnsideZeros_forLie_holds : ForLie fun Γ _ _ _ => BurnsideZeros Γ := by
  intro Γ _ _ _ _ _ _ d ρ irr
  borelize Γ
  obtain ⟨μ, _, _⟩ := ST.exists_haar Γ
  have ch := ST.isChar_traceNormSq ρ
  obtain ⟨e, χ⟩ := isChar_avg μ ch
  have ct : Continuous fun y => ‖(ρ y).1.trace‖ ^ 2 := (ModelCorollaries.Statement.isChar_mat ρ).continuous.norm.pow 2
  have re (x : Γ) : avg μ (fun u => traceNormSq (ρ u)) x = (avg μ (fun y => ‖(ρ y).1.trace‖ ^ 2) x : ℝ) := by
    simpa [ST.traceNormSq_eq_norm_trace_sq] using avg_map μ Complex.ofRealCLM ct x
  let ρ' : Rep (connectedComponentOfOne Γ) d := ρ.comp ⟨Subgroup.subtype _, continuous_subtype_val⟩
  obtain ⟨m, _, mean, -⟩ := SteinbergRankThree.Full.Input.exists_mean (ST.isChar_traceNormSq ρ')
  obtain rfl : e = m := by exact_mod_cast χ.map_one.symm.trans (avg_of_mean μ ch.continuous mean)
  refine (irr_iff_mean (ρ := ρ') irr.1).trans ⟨fun k x => ?_, fun k => ?_⟩
  · obtain rfl : e = 1 := by exact_mod_cast mean.unique k
    by_contra! z
    simpa [avg_of_const μ (F := fun u => traceNormSq (ρ u)) (c := 0) (x := x) fun y h => by simp [traceNormSq, z y h]] using χ.norm_eq x
  obtain ⟨σ, tr⟩ := ST.exists_rep χ
  have := BurnsideLacunarity.eq_one (q := fun c : Cmp Γ => avg μ (fun y => ‖(ρ y).1.trace‖ ^ 2) c.out)
    (fun c => have ⟨y, h, ne⟩ := k c.out; avg_pos μ ct (fun _ => sq_nonneg _) h (by simpa using ne)) (fun c => ?_) (fun j => ?_) ?_ 1
  · rwa [← χ.map_one, avg_congr μ (y := (1 : Cmp Γ).out) (by simp), re, this] at mean
  · rw [← re, ← tr]
    refine BurnsideLacunarity.isIntegral_trace (Nat.card_pos (α := Cmp Γ)) ?_
    rw [← SubmonoidClass.coe_pow, ← map_pow, ST.eq_one_of_trace _ ((tr _).trans ((avg_congr μ (by simp)).trans χ.map_one))]; rfl
  · have cj := Automorphic.isChar_prod (fun _ => χ) (Finset.range j)
    obtain ⟨m, _, mj, -⟩ := SteinbergRankThree.Full.Input.exists_mean cj
    have := sum_avg μ cj.continuous
    rw [ModelCorollaries.Statement.SatoTateLaw₂.integral_of_mean μ cj.continuous mj] at this
    refine ⟨Nat.card (Cmp Γ) * m, (Finset.sum_congr rfl fun c _ => (avg_of_const μ fun y h => ?_).symm).trans (this.trans (by simp))⟩
    simp [← re, avg_congr μ (mem_component'.1 h)]
  · have := sum_avg μ ch.continuous
    rw [ModelCorollaries.Statement.SatoTateLaw₂.integral_of_mean μ ch.continuous irr.mean] at this
    apply Complex.ofReal_injective
    simpa [re] using this

theorem lacunary_iff_of_zero_density (K : Type) [Field K] [NumberField K] (z : ForLie fun Γ _ _ _ => St_zero K Γ) : LacunaryIffNotLieIrreducible K := by
  intro Γ _ _ _ _ _ _ g d ρ a eq irr ro
  have D := z Γ g eq (fun x => (ρ x).1.trace) ?_ fun x y => (ModelCorollaries.Statement.isChar_mat ρ).map_conj y x
  swap
  · rw [show (fun x => (ρ x).1.trace) = ∑ i, fun x => (ρ x).1 i i from by ext; simp [trace]]
    exact sum_mem fun i _ => Algebra.subset_adjoin ⟨d, ρ, i, i, rfl⟩
  have D : Density (fun v => (a v).sum = 0) _ := ModelCorollaries.Statement.SatoTateLaw₂.mean_congr D (ro.mono fun v e => by simp only [← e, LFunctionPoles₂.trace_eq_sum])
  rw [burnsideZeros_forLie_holds Γ d ρ irr, Lacunary, not_not]
  refine ⟨fun h => ?_, fun h x => by_contra fun n => ?_⟩
  · have : IsEmpty {c : Cmp Γ // ∀ x : Γ, ↑x = c → (ρ x).1.trace = 0} := ⟨fun c => have ⟨y, m, ne⟩ := h c.1.out; ne (c.2 y (by simpa using mem_component'.1 m))⟩
    rwa [Nat.card_of_isEmpty, Nat.cast_zero, zero_div] at D
  · have : Nonempty {c : Cmp Γ // ∀ x : Γ, ↑x = c → (ρ x).1.trace = 0} := ⟨x, fun y e => by_contra fun ne => n ⟨y, mem_component'.2 e, ne⟩⟩
    exact div_ne_zero (Nat.cast_ne_zero.2 Nat.card_pos.ne') (Nat.cast_ne_zero.2 Nat.card_pos.ne') (tendsto_nhds_unique D h)

end GeneralLinearForms.Link.SatoTateComponents
