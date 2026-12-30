import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.ProjectionFormula

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Polynomial
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.ApproximationPrimeCount
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.GodementJacquet

theorem card_nth (f : ℕ) (z : ℂ) : Multiset.card (Polynomial.nthRoots f z) = f := by
  unfold Polynomial.nthRoots
  rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_X_pow_sub_C]

theorem nth_scale (n : ℕ) (hn : 0 < n) (z c : ℂ) :
    Polynomial.nthRoots n (c ^ n * z) = (Polynomial.nthRoots n z).map (c * ·) := by
  have h0 : ∀ (s : Multiset ℂ), Multiset.card s = n → (∀ y ∈ s, y = 0) → s = Multiset.replicate n 0 :=
    fun s hs h => Multiset.eq_replicate.2 ⟨hs, h⟩
  by_cases hc : c = 0
  · subst hc
    rw [zero_pow hn.ne', zero_mul, h0 (Polynomial.nthRoots n 0) (card_nth n 0) (fun y hy =>
      (pow_eq_zero_iff hn.ne').1 ((Polynomial.mem_nthRoots hn).1 hy)), eq_comm]
    refine h0 _ (by rw [Multiset.card_map, card_nth]) (fun y hy => ?_)
    obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 hy
    exact zero_mul x
  by_cases hz : z = 0
  · subst hz
    rw [mul_zero, h0 (Polynomial.nthRoots n 0) (card_nth n 0) (fun y hy =>
      (pow_eq_zero_iff hn.ne').1 ((Polynomial.mem_nthRoots hn).1 hy))]
    simp [Multiset.map_replicate]
  · have hnd : (Polynomial.nthRoots n z).Nodup :=
      (Complex.isPrimitiveRoot_exp n hn.ne').nthRoots_nodup hz
    have hnd' : ((Polynomial.nthRoots n z).map (c * ·)).Nodup :=
      hnd.map (fun x y h => mul_left_cancel₀ hc h)
    symm
    refine Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset hnd').2 fun y hy => ?_) ?_
    · obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
      rw [Polynomial.mem_nthRoots hn, mul_pow, (Polynomial.mem_nthRoots hn).1 hx]
    · rw [Multiset.card_map, card_nth, card_nth]

theorem multisetTensor_add_right (a b c : Multiset ℂ) : ten a (b + c) = ten a b + ten a c := by
  unfold ten; simp only [Multiset.map_add]; rw [Multiset.bind_add]

theorem multisetTensor_sum_right {ι : Type*} (s : Finset ι) (X : Multiset ℂ) (Y : ι → Multiset ℂ) :
    ten X (∑ i ∈ s, Y i) = ∑ i ∈ s, ten X (Y i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [ten]
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, multisetTensor_add_right, ih]

theorem ten_bind_right (X B : Multiset ℂ) (g : ℂ → Multiset ℂ) :
    ten X (B.bind g) = B.bind fun y => ten X (g y) := by
  unfold ten; simp only [Multiset.map_bind]; rw [Multiset.bind_bind]

theorem multisetTensor_bind (A B : Multiset ℂ) (g : ℂ → Multiset ℂ) :
    (ten A B).bind g = A.bind fun x => B.bind fun y => g (x * y) := by
  unfold ten; rw [Multiset.bind_assoc]; simp only [Multiset.bind_map]

theorem key (f : ℕ) (hf : 0 < f) (A C : Multiset ℂ) :
    ten A (C.bind (nthRoots f)) = (ten (A.map (· ^ f)) C).bind (nthRoots f) := by
  rw [ten_bind_right, multisetTensor_bind, Multiset.bind_map, Multiset.bind_bind]
  congr 1; funext y
  unfold ten
  congr 1; funext z
  rw [nth_scale f hf]

theorem main : GeneralLinearForms.NumberFieldPlaces.St_up → GeneralLinearForms.ArchimedeanConverse.InducedParameterProjectionFormula := by
  intro hup F E _ _ _ _ _ a c v
  obtain ⟨h1, -, h3⟩ := hup F E
  obtain ⟨S', hS'⟩ := h1 {v}
  have hset : {w : Pl E | w.under (𝓞 F) = v} = (S' : Set (Pl E)) := by
    ext w; simp [hS' w]
  unfold ind
  rw [hset, finsum_mem_coe_finset, finsum_mem_coe_finset, multisetTensor_sum_right]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hw' : w.under (𝓞 F) = v := by simpa using (hS' w).1 hw
  beta_reduce
  rw [hw', key _ (h3 w).1]

end GeneralLinearForms.Proofs₂.ApproximationPrimeCount
