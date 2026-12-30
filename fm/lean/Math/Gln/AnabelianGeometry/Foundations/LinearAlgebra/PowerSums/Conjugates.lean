import Gln.AnabelianGeometry.Foundations.LinearAlgebra.PowerSums.CoefficientVanishing
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.PowerSums.TopTerm
import Gln.AnabelianGeometry.Foundations.TraceFormula.MomentMethod.ExponentialSumTransport
import Gln.AnabelianGeometry.Foundations.Algebra.SymmetricFunctions.Divisibility
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.FunctionFieldLanglands
private theorem cj (x : ℂˣ) (h : ‖(x : ℂ)‖ = 1) : (starRingEnd ℂ) x = (x : ℂ)⁻¹ := (Complex.inv_eq_conj h).symm
private theorem sq_ev (g : ℂˣ →₀ ℂ) (h : ∀ x ∈ g.support, ‖(x : ℂ)‖ = 1) (n : ℕ) : ((‖ev g n‖ ^ 2 : ℝ) : ℂ) =
    ∑ q ∈ g.support ×ˢ g.support, g q.1 * (starRingEnd ℂ) (g q.2) * ((q.1 : ℂ) * (q.2 : ℂ)⁻¹) ^ n := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ev, Finsupp.sum, map_sum, Finset.sum_mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y hy => ?_
  rw [map_mul, map_pow, cj y (h y hy)]; ring
private theorem mono (g : ℂˣ →₀ ℂ) (T : Finset ℝ) (h : ∀ x ∈ g.support, ‖(x : ℂ)‖ = 1)
    (ht : ∀ x ∈ g.support, ∀ y ∈ g.support, IsOfFinOrder (x / y) → x = y) (hT : ∀ n, ∃ t : T, ‖ev g n‖ ^ 2 = t.1 ^ 2) (hn : g.support.Nonempty) :
    ∃ x ∈ g.support, ∀ y ∈ g.support, y = x := by
  choose t hT using hT
  set s := (g.support ×ˢ g.support).insertNone with hs
  obtain ⟨D, hD, b, c, hc⟩ := Combinatorics.exists_mono_homothetic_copy (Finset.range (s.card + 1)) t
  have ht' : ∀ x ∈ g.support, ∀ y ∈ g.support, IsOfFinOrder (x ^ D / y ^ D) → x = y := fun x hx y hy e =>
    ht x hx y hy (by rw [← div_pow] at e; exact e.of_pow hD.ne')
  obtain ⟨x, hx, y', hy0, H⟩ := SymmetricFunctionAlgebra.ExponentialSumDivisibility.uniq g.support (· ^ D) (g.support.image fun y => y⁻¹ ^ D) hn (hn.image _) ht'
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hy0
  refine ⟨x, hx, fun k hk => ?_⟩
  by_contra hkx
  have := e1_one s (fun q => q.elim (-((c.1 ^ 2 : ℝ) : ℂ)) fun q => g q.1 * (starRingEnd ℂ) (g q.2) * ((q.1 : ℂ) * (q.2 : ℂ)⁻¹) ^ b)
    (fun q => ((q.elim 1 fun q => q.1 ^ D * q.2⁻¹ ^ D : ℂˣ) : ℂ)) (fun n hn => by
      have e := hT (D • n + b)
      rw [hc n (Finset.mem_range.2 (Nat.lt_succ_of_le hn))] at e
      rw [hs, Finset.sum_insertNone, ← e, sq_ev g h]
      simp only [Option.elim, Units.val_one, one_pow, mul_one]
      rw [neg_add_eq_zero]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, smul_eq_mul]
      ring) (some (x, y)) (by simp only [hs, Finset.some_mem_insertNone]; exact Finset.mem_product.2 ⟨hx, hy⟩) (by
      intro q hq e
      have e := Units.ext e
      rcases q with _ | ⟨u, v⟩
      · exact absurd (H k hk _ (Finset.mem_image_of_mem _ hk) (by simpa [← mul_pow] using e)) hkx
      · simp only [hs, Finset.some_mem_insertNone, Finset.mem_product] at hq
        have e1 := H u hq.1 _ (Finset.mem_image_of_mem _ hq.2) e
        subst e1
        have e2 : v ^ D = y ^ D := by simpa using e
        rw [ht' v hq.2 y hy (by rw [e2, div_self']; exact IsOfFinOrder.one)])
  simp [Finsupp.mem_support_iff.1 hx, Finsupp.mem_support_iff.1 hy] at this
theorem e4_holds : E4 := by
  intro f T h hT
  have hev : ev f ∈ unitModulusGeometricSums := by
    have : ev f = ∑ x ∈ f.support, fun n => f x * (x : ℂ) ^ n := by funext n; simp [ev, Finsupp.sum]
    rw [this]; exact sum_mem fun x hx => mul_pow_mem_unitModulusGeometricSums _ _ (h x hx)
  obtain ⟨B, hB⟩ := bounded_of_mem_unitModulusGeometricSums hev
  have h0 : ∀ n, ∃ t : T, ‖ev f n‖ ^ 2 = t.1 ^ 2 := by
    have hs : (fun n => ((‖ev f n‖ ^ 2 : ℝ) : ℂ)) ∈ unitModulusGeometricSums := by
      have : (fun n => ((‖ev f n‖ ^ 2 : ℝ) : ℂ)) = ∑ q ∈ f.support ×ˢ f.support, fun n => f q.1 * (starRingEnd ℂ) (f q.2) * ((q.1 : ℂ) * (q.2 : ℂ)⁻¹) ^ n := by
        funext n; rw [sq_ev f h, Finset.sum_apply]
      rw [this]
      exact sum_mem fun q hq => mul_pow_mem_unitModulusGeometricSums _ _ (by simp [h _ (Finset.mem_product.1 hq).1, h _ (Finset.mem_product.1 hq).2])
    have hp := prod_mem (t := T) fun t _ => sub_mem hs (mul_pow_mem_unitModulusGeometricSums ((t ^ 2 : ℝ) : ℂ) 1 norm_one)
    have e : (∏ t ∈ T, ((fun n => ((‖ev f n‖ ^ 2 : ℝ) : ℂ)) - fun k : ℕ => ((t ^ 2 : ℝ) : ℂ) * 1 ^ k)) = fun n => ((∏ t ∈ T, (‖ev f n‖ ^ 2 - t ^ 2) : ℝ) : ℂ) := by
      funext n; simp
    rw [e] at hp
    have hz := eq_zero_of_mem_unitModulusGeometricSums_of_tendsto e3_holds hp (by
      rw [← Complex.ofReal_zero]
      refine Complex.continuous_ofReal.continuousAt.tendsto.comp ?_
      simp_rw [sq_sub_sq, Finset.prod_mul_distrib]
      refine squeeze_zero_norm (a := fun n => (∏ t ∈ T, (B + |t|)) * ‖∏ t ∈ T, (‖ev f n‖ - t)‖) (fun n => ?_) (by simpa using hT.norm.const_mul _)
      rw [norm_mul, norm_prod]
      gcongr with t
      exact (norm_add_le _ _).trans (by simpa using hB n))
    intro n
    have := congrFun hz n
    simp only [Pi.zero_apply, Complex.ofReal_eq_zero] at this
    obtain ⟨t, ht, e⟩ := Finset.prod_eq_zero_iff.1 this
    exact ⟨⟨t, ht⟩, sub_eq_zero.1 e⟩
  set d := ∏ q ∈ f.support ×ˢ f.support, max 1 (orderOf (q.1 / q.2)) with hd
  have d1 : 1 ≤ d := Finset.one_le_prod' fun _ _ => le_max_left _ _
  refine ⟨d, d1, fun a => ?_⟩
  set g : ℂˣ →₀ ℂ := ∑ x ∈ f.support, Finsupp.single (x ^ d) (f x * (x : ℂ) ^ a) with hg
  have g1 : ∀ j, ev g j = ev f (a + d * j) := fun j => by
    rw [hg, ev, ← Finsupp.sum_finsetSum_index (by simp) (by simp [add_mul]), ev, Finsupp.sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finsupp.sum_single_index (by simp), Units.val_pow_eq_pow_val]; ring
  have g2 : ∀ z ∈ g.support, ∃ x ∈ f.support, z = x ^ d := fun z hz => by
    obtain ⟨x, hx, hz⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hz)
    exact ⟨x, hx, Finset.mem_singleton.1 (Finsupp.support_single_subset hz)⟩
  obtain ⟨c, x, h1, h2⟩ : ∃ (c : ℂ) (x : ℂˣ), (c = 0 ∨ x ∈ f.support) ∧ ∀ j, ev f (a + d * j) = c * (x : ℂ) ^ (a + d * j) := by
    rcases g.support.eq_empty_or_nonempty with e | e
    · exact ⟨0, 1, .inl rfl, fun j => by rw [← g1, ev, Finsupp.sum, e]; simp⟩
    obtain ⟨z, hz, hu⟩ := mono g T (fun z hz => by obtain ⟨x, hx, rfl⟩ := g2 z hz; simp [h x hx]) (fun z hz w hw o => by
      obtain ⟨x, hx, rfl⟩ := g2 z hz
      obtain ⟨y, hy, rfl⟩ := g2 w hw
      rw [← div_pow] at o
      rw [← div_eq_one, ← div_pow, ← orderOf_dvd_iff_pow_eq_one, ← max_eq_right (show 1 ≤ orderOf (x / y) from (o.of_pow (by omega)).orderOf_pos)]
      exact Finset.dvd_prod_of_mem (fun q : ℂˣ × ℂˣ => max 1 (orderOf (q.1 / q.2))) (a := (x, y)) (Finset.mem_product.2 ⟨hx, hy⟩)) (fun n => g1 n ▸ h0 _) e
    obtain ⟨x, hx, rfl⟩ := g2 z hz
    refine ⟨g (x ^ d) / (x : ℂ) ^ a, x, .inr hx, fun j => ?_⟩
    rw [← g1, ev, Finsupp.sum, Finset.sum_eq_single_of_mem _ hz fun y hy hne => absurd (hu y hy) hne, Units.val_pow_eq_pow_val]
    field_simp
    ring
  refine ⟨c, x, h1, ?_, h2⟩
  have hn : ∀ j, ‖ev f (a + d * j)‖ = ‖c‖ := fun j => by
    rw [h2]; rcases h1 with rfl | h1
    · simp
    · simp [h x h1]
  have := hT.comp (tendsto_atTop_mono (f := fun j : ℕ => j) (g := fun j => a + d * j) (fun j => by nlinarith) tendsto_id)
  simp only [Function.comp_def, hn, tendsto_const_nhds_iff] at this
  obtain ⟨t, ht, e⟩ := Finset.prod_eq_zero_iff.1 this
  rwa [sub_eq_zero.1 e]
end PadicSections.G.FunctionFieldLanglands
