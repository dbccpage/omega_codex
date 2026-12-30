import Gln.AnabelianGeometry.Foundations.LFunctions.Dwork.Triangularization
noncomputable section
open Classical Matrix Finset
namespace PadicSections.G.FunctionFieldLanglands.DworkTheory
theorem blk_holds : Blk := by
  intro R _ _ π _ si Ψ sl D B hπ hD hs h1 hU
  obtain ⟨V, hV1, -, hV⟩ := exists_left_inverse_slope_block_diagonal π Ψ sl D h1 hU
  obtain ⟨X, T, hX, hT0, hT1, hE⟩ := triangularization_congruence π si Ψ sl D B hπ hD hs h1 hU
  have he : ∀ s : Fin B, ∃ (d : ℕ) (e : Fin d → ℕ), Function.Injective e ∧ ∀ u, sl u = s ↔ ∃ k, e k = u := by
    intro s
    refine ⟨_, ((range D).filter fun u => sl u = s).orderEmbOfFin rfl, (Finset.orderEmbOfFin _ _).injective, fun u => ?_⟩
    rw [← Set.mem_range, Finset.range_orderEmbOfFin]
    have := hs u
    have := s.2
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
    omega
  choose d e he hr using he
  have hes : ∀ s k, sl (e s k) = s := fun s k => (hr s _).2 ⟨k, rfl⟩
  have heD : ∀ s k, e s k < D := fun s k => by have := hs (e s k); have := hes s k; have := s.2; omega
  have hu : ∀ s, IsUnit (Matrix.of fun i j => T (e s i) (e s j)) := by
    intro s
    refine isUnit_matrix_of_congr_of_isAdicComplete π (X := Matrix.of fun i j => Ψ (e s i) (e s j)) ?_ fun i j => hT1 _ _ ((hes s i).trans (hes s j).symm)
    have : (Matrix.of fun i j => V (e s i) (e s j)) * (Matrix.of fun i j => Ψ (e s i) (e s j)) = 1 := by
      ext i j
      have := hV _ _ (heD s i) (heD s j)
      simp only [(he s).eq_iff] at this
      rw [Matrix.mul_apply, Matrix.one_apply, ← this]
      refine Finset.sum_of_injOn (e s) (he s).injOn (fun k _ => Finset.mem_range.2 (heD s k)) (fun u _ hu => ?_) (fun k _ => ?_)
      · rw [if_neg (fun h => hu (by simpa using (hr s u).1 (h.trans (hes s j)))), mul_zero]
      · simp [hes]
    exact IsUnit.of_mul_eq_one_right _ this
  refine ⟨B, d, fun s => s, fun s => (hu s).unit, fun c => ?_⟩
  obtain ⟨H, hH⟩ := hE c
  refine ⟨max H D, fun h hh R' _ F n hn hF => ?_⟩
  have hDh : D ≤ h := (le_max_right _ _).trans hh
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  set q := Ideal.Quotient.mk (Ideal.span {F π ^ c, F π ^ (B * n)}) with hq
  have q1 : (q.comp F) π ^ c = 0 := by
    rw [RingHom.comp_apply, ← map_pow q]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp))
  have q2 : (q.comp F) π ^ (B * n) = 0 := by
    rw [RingHom.comp_apply, ← map_pow q]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp))
  have hG : ∀ x, (q.comp F) (si^[n] x) = (q.comp F) x := fun x => congrArg q (hF x)
  simp only [map_sub, map_sum, map_mul, map_pow, map_twistedNormTrace_eq_comp]
  rw [show q (F π) = (q.comp F) π from rfl]
  generalize q.comp F = G at q1 q2 hG
  have c1 : nrm si G n (cut (fun u w => π ^ sl u * Ψ u w) h) = nrm si G n (cut (fun u w => π ^ sl u * T u w) h) := by
    refine twistedNormTrace_eq_of_twisted_conj si G n _ _ (1 + cut X h) hG (fun i u w => ?_) ?_
    · obtain ⟨y, hy⟩ := hH h ((le_max_left _ _).trans hh) u w
      have : (cut (fun u w => π ^ sl u * Ψ u w) h * (1 + cut X h).map si - (1 + cut X h) * cut (fun u w => π ^ sl u * T u w) h) u w = π ^ c * y := by
        rw [← hy, Matrix.map_add _ (map_add si), Matrix.map_one _ (map_zero si) (map_one si), mul_add, add_mul, mul_one, one_mul,
          Finset.sum_range, Finset.sum_range]
        rfl
      rw [this, ← iteratedTwistRingHom_apply, map_mul, map_pow, iteratedTwistRingHom_apply, Function.iterate_fixed hπ, q1, zero_mul]
    · have : IsUnit (1 + cut X h) := isUnit_matrix_of_congr_of_isAdicComplete π isUnit_one fun i j => by simpa [cut] using hX i j
      refine (IsUnit.map G ?_).isRegular.left
      convert (Matrix.isUnit_iff_isUnit_det _).1 this
  obtain ⟨t, ht, hb⟩ := sum_block_eq_twistedNormTrace_submatrix si G n (cut (fun u w => π ^ sl u * T u w) h) (fun u => sl u) (fun u w huw => by
    simp only [cut, Matrix.of_apply]; rw [hT0 _ _ huw, mul_zero])
  have hb' : ∀ (s : ℕ) (κ : Type) [Fintype κ] (e : κ → Fin h), Function.Injective e → (∀ u : Fin h, sl u = s ↔ ∃ k, e k = u) →
      ∑ u ∈ univ.filter (fun u : Fin h => sl u = s), t u = G π ^ (s * n) * nrm si G n (Matrix.of fun i j => T (e i) (e j)) := by
    intro s κ _ e he hr
    rw [hb s κ e he hr, pow_mul (G π), ← map_pow G π s, ← twistedNormTrace_smul si G n _ _ (by rw [map_pow, hπ])]
    congr 1
    ext i j
    simp [cut, (hr (e i)).2 ⟨i, rfl⟩]
  rw [c1, ht, ← Finset.sum_fiberwise_of_maps_to (s := univ) (t := range (B + 1)) (g := fun u : Fin h => sl u)
    (fun u _ => by have := hs u; simp only [Finset.mem_range]; omega), Finset.sum_range_succ,
    hb' B {u : Fin h // sl u = B} Subtype.val Subtype.val_injective (by simp), q2, zero_mul, add_zero, Finset.sum_range, sub_eq_zero]
  refine Finset.sum_congr rfl fun s _ => ?_
  exact hb' s _ (fun k => ⟨e s k, (heD s k).trans_le hDh⟩) (fun a b hab => he s (congrArg Fin.val hab)) (fun u => by
    rw [hr]; simp [Fin.ext_iff])
end PadicSections.G.FunctionFieldLanglands.DworkTheory
