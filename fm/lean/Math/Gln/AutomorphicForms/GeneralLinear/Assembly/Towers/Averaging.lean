import Gln.AutomorphicForms.GeneralLinear.Assembly.Towers.BoundedPairings

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix Topology
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletMeans
open Pair

theorem avg_pick {A : Set ℕ} (hA : A.Infinite) {O : ℕ → ℕ → Prop} (sy : ∀ i j, O i j → O j i) (fin : ∀ i, {j | ¬ O i j}.Finite) (J : ℕ) :
    ∃ s : Finset ℕ, s.card = J ∧ (∀ j ∈ s, j ∈ A) ∧ ∀ i ∈ s, ∀ j ∈ s, i ≠ j → O i j := by
  induction J with
  | zero => exact ⟨∅, rfl, by simp, by simp⟩
  | succ J ih =>
    obtain ⟨s, hc, hs, ho⟩ := ih
    obtain ⟨a, ha, hn⟩ := (hA.diff (s.finite_toSet.union (s.finite_toSet.biUnion fun i _ => fin i))).nonempty
    have h1 : a ∉ s := fun h => hn (Or.inl h)
    have h2 : ∀ i ∈ s, O i a := fun i hi => by
      by_contra h
      exact hn (Or.inr (Set.mem_biUnion hi h))
    refine ⟨insert a s, by rw [Finset.card_insert_of_notMem h1, hc], fun j hj => ?_, fun i hi j hj hij => ?_⟩
    · rcases Finset.mem_insert.1 hj with rfl | hj
      exacts [ha, hs j hj]
    · rcases Finset.mem_insert.1 hi with rfl | hi' <;> rcases Finset.mem_insert.1 hj with rfl | hj'
      exacts [absurd rfl hij, sy _ _ (h2 j hj'), h2 i hi', ho i hi' j hj' hij]

theorem s_avg : St_avg := by
  intro mn k _ _ c e r ρ C bc hC hcc hce hee fc fe hsum hρ
  have M := mn k
  have be : ∀ j, Bd (e j) := fun j => M.bd _ C (hC j)
  have bf : ∀ j, Bd (c + e j) := fun j => bd_add bc (be j)
  choose a ha using hce
  choose m hm using hee
  choose n hn using fun t => (hρ t).2.2
  have key : ∀ j, ∃ t, 1 ≤ n t j := fun j => by
    have h1 := add_l M bc (be 0) (bf j) (add_r M bc bc (be j) hcc (ha j)) (add_r M (be 0) bc (be j) (symm M (ha 0)) (hm 0 j))
    have h2 := sum_l M Finset.univ ρ (fun t => (n t j : ℂ)) (bf j) fun t _ => ⟨(hρ t).1, hn t j⟩
    have h3 := unique (congr M (bf 0) (bf j) hsum EventuallyEq.rfl h1) h2
    by_contra h
    have h0 : ∀ t, n t j = 0 := fun t => by
      by_contra h'
      exact h ⟨t, Nat.one_le_iff_ne_zero.2 h'⟩
    simp only [h0, conj_natCast, Nat.cast_zero, Finset.sum_const_zero] at h3
    norm_cast at h3
    omega
  choose T hT using key
  obtain ⟨t, ht⟩ := Finite.exists_infinite_fiber T
  have hA := (Set.infinite_coe_iff.1 ht).diff fc
  refine ⟨t, M.zero _ fun ε hε => ?_⟩
  obtain ⟨J, hJ⟩ := exists_nat_gt (4 * C ^ 2 / ε)
  have J0 : (0 : ℝ) < J := lt_of_le_of_lt (by positivity) hJ
  obtain ⟨s, hc, hs, ho⟩ := avg_pick hA (O := fun i j => HasMeanInnerProduct (e i) (e j) 0) (fun i j h => by simpa using symm M h) fe J
  have bs := bd_sum s e fun j _ => be j
  set u : ℂ := (((J : ℝ)⁻¹ : ℝ) : ℂ) with hu
  have cu : conj u = u := conj_ofReal _
  have hxy : HasMeanInnerProduct c (u • ∑ j ∈ s, e j) 0 := by
    simpa using smul_r M u (sum_r M s e (fun _ => 0) bc fun j hj => ⟨be j, not_not.1 (hs j hj).2⟩)
  have hi : ∀ i ∈ s, HasMeanInnerProduct (e i) (∑ j ∈ s, e j) (m i i) := fun i hi => by
    have := sum_r M s e (fun j => if i = j then (m i i : ℂ) else 0) (be i) fun j hj => ⟨be j, by
      split_ifs with h
      · subst h; exact hm i i
      · exact ho i hi j hj h⟩
    simpa [hi] using this
  have hy := smul_l M u (smul_r M u (sum_l M s e _ bs fun i h => ⟨be i, hi i h⟩))
  have hN := smul_r M u (sum_r M s (fun j => c + e j) (fun j => (n t j : ℂ)) (hρ t).1 fun j _ => ⟨bf j, hn t j⟩)
  have hx : u • ∑ j ∈ s, (c + e j) = c + u • ∑ j ∈ s, e j := by
    have : u * (J : ℂ) = 1 := by
      rw [hu]; push_cast; exact inv_mul_cancel₀ (by exact_mod_cast J0.ne')
    rw [Finset.sum_add_distrib, smul_add, Finset.sum_const, hc, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, this, one_smul]
  rw [hx, cu] at hN
  rw [cu] at hy
  obtain ⟨ψ, d, bψ, h1, h2, h3⟩ := major M (hρ t).1 bc (bd_smul u bs) (hρ t).2.1 hcc hxy hy hN (by
    rw [hu, re_ofReal_mul, re_sum, le_inv_mul_iff₀ J0, ← hc, ← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun j hj => ?_
    have : T j = t := (hs j hj).1
    rw [natCast_re, ← this]
    exact_mod_cast hT j)
  refine ⟨ψ, d, bψ, Eventually.of_forall h1, h2, h3.trans ?_⟩
  have h4 : ∑ i ∈ s, (m i i : ℂ).re ≤ J * C ^ 2 := by
    rw [← hc, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun j _ => sq_le M (hC j) (hm j j)
  rw [hu, re_ofReal_mul, re_ofReal_mul, re_sum]
  rw [div_lt_iff₀ hε] at hJ
  have h5 : (J : ℝ)⁻¹ * ∑ i ∈ s, (m i i : ℂ).re ≤ C ^ 2 := (inv_mul_le_iff₀ J0).2 h4
  rw [mul_left_comm, inv_mul_le_iff₀ J0]
  linarith

end GeneralLinearForms.LanglandsGroupStatements
