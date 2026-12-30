import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.KummerKrasner.KrasnerLemma

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.KummerKrasner

open AbsoluteGrothendieck.GaussFields.HyodoTheorem Polynomial

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC]

theorem exists_approx_generator_rational_coeff (S : gaussFieldSetting p CC) (x0 : CC) (hx0 : IsIntegral S.FF0 x0) :
    ∃ (b : ℕ → CC) (x1 : CC),
      (∀ i, b i ∈ Subfield.closure ((S.C' : Set CC) ∪ Set.range S.y)) ∧
      x1 ^ (minpoly S.FF0 x0).natDegree +
        ∑ i ∈ Finset.range (minpoly S.FF0 x0).natDegree, b i * x1 ^ i = 0 ∧
      IsIntegral S.FF0 x1 ∧ (minpoly S.FF0 x1).natDegree ≤ (minpoly S.FF0 x0).natDegree ∧
      x0 ∈ Subfield.closure ((S.FF0 : Set CC) ∪ {x1}) := by
  classical
  set m := minpoly S.FF0 x0 with hm
  set n := m.natDegree with hn
  set F0 := m.map (algebraMap S.FF0 CC) with hF0
  have hmm : m.Monic := minpoly.monic hx0
  have hF0m : F0.Monic := hmm.map _
  have hF0n : F0.natDegree = n := natDegree_map _
  have hF0x : F0.eval x0 = 0 := by rw [hF0, eval_map, ← aeval_def, minpoly.aeval]
  obtain ⟨ρ, hρ, hρR⟩ := exists_separation_radius x0 (F0.roots.toFinset.erase x0) (Finset.notMem_erase x0 _)
  have hρ' : ∀ r, aeval r m = 0 → r ≠ x0 → ρ ≤ ‖x0 - r‖ := by
    intro r hr hne
    apply hρR
    refine Finset.mem_erase.2 ⟨hne, Multiset.mem_toFinset.2 ((mem_roots hF0m.ne_zero).2 ?_)⟩
    rw [IsRoot, hF0, eval_map, ← aeval_def]; exact hr
  set B := max 1 ‖x0‖ ^ n with hB
  have hB1 : 1 ≤ B := one_le_pow₀ (le_max_left _ _)
  set δ := ρ ^ n / (2 * B) with hδ
  have hδ0 : 0 < δ := by positivity
  have happ : ∀ i, ∃ bi ∈ Subfield.closure ((S.C' : Set CC) ∪ Set.range S.y),
      ‖(m.coeff i : CC) - bi‖ < δ := by
    intro i
    have hmem : (m.coeff i : CC) ∈
        closure (Subfield.closure ((S.C' : Set CC) ∪ Set.range S.y) : Set CC) := by
      rw [← S.FF0_eq]; exact (m.coeff i).2
    obtain ⟨bi, hbi, hd⟩ := Metric.mem_closure_iff.1 hmem δ hδ0
    exact ⟨bi, hbi, by rwa [dist_eq_norm] at hd⟩
  choose b hb hbd using happ
  have hbK : ∀ i, b i ∈ S.FF0 := fun i => by
    have h : b i ∈ (S.FF0 : Set CC) := by rw [S.FF0_eq]; exact subset_closure (hb i)
    exact h
  set G : Polynomial CC := X ^ n + ∑ i ∈ Finset.range n, C (b i) * X ^ i with hG
  have hGdeg : (∑ i ∈ Finset.range n, C (b i) * X ^ i).degree < (n : WithBot ℕ) := by
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    exact (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).2 fun i hi =>
      (Polynomial.degree_C_mul_X_pow_le i (b i)).trans_lt
        (WithBot.coe_lt_coe.2 (Finset.mem_range.1 hi))
  have hGm : G.Monic := monic_X_pow_add hGdeg
  have hGn : G.natDegree = n := by
    rw [hG, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  have hGev : ∀ z, G.eval z = z ^ n + ∑ i ∈ Finset.range n, b i * z ^ i := by
    intro z; simp [hG, eval_finsetSum]
  have hminpolyEval : 0 = x0 ^ n + ∑ i ∈ Finset.range n, (m.coeff i : CC) * x0 ^ i := by
    have h := congrArg (eval x0) hF0m.as_sum
    rw [hF0x, hF0n] at h
    rw [h]
    simp [eval_finsetSum, hF0, coeff_map]
    rfl
  have hsmall : ‖G.eval x0‖ < ρ ^ G.natDegree := by
    rw [hGn, hGev]
    have e : x0 ^ n + ∑ i ∈ Finset.range n, b i * x0 ^ i =
        ∑ i ∈ Finset.range n, (b i - (m.coeff i : CC)) * x0 ^ i := by
      simp only [sub_mul, Finset.sum_sub_distrib]
      linear_combination (-1 : CC) * hminpolyEval
    rw [e]
    have hle : ‖∑ i ∈ Finset.range n, (b i - (m.coeff i : CC)) * x0 ^ i‖ ≤ δ * B := by
      refine ultrametric_norm_finset_sum_le _ _ (by positivity) fun i hi => ?_
      rw [norm_mul, norm_pow, norm_sub_rev]
      refine mul_le_mul (hbd i).le ?_ (by positivity) hδ0.le
      calc ‖x0‖ ^ i ≤ max 1 ‖x0‖ ^ i := pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) i
        _ ≤ B := pow_le_pow_right₀ (le_max_left _ _) (Finset.mem_range.1 hi).le
    have hδB : δ * B = ρ ^ n / 2 := by
      rw [hδ]; field_simp
    have hρn : 0 < ρ ^ n := by positivity
    linarith
  obtain ⟨x1, hx1G, hx1⟩ := exists_root_norm_sub_lt_of_norm_eval_lt G hGm x0 hρ hsmall
  have hGl : G ∈ Polynomial.lifts (algebraMap S.FF0 CC) := by
    refine add_mem (pow_mem (X_mem_lifts _) n) (sum_mem fun i _ => ?_)
    refine mul_mem ?_ (pow_mem (X_mem_lifts _) i)
    exact Polynomial.C_mem_lifts (algebraMap S.FF0 CC) ⟨b i, hbK i⟩
  obtain ⟨G', hG'map, hG'n, hG'm⟩ := lifts_and_natDegree_eq_and_monic hGl hGm
  have hG'x : aeval x1 G' = 0 := by rw [aeval_def, ← eval_map, hG'map]; exact hx1G
  have hx1int : IsIntegral S.FF0 x1 := ⟨G', hG'm, hG'x⟩
  refine ⟨b, x1, hb, (hGev x1).symm.trans hx1G, hx1int, ?_, krasner_lemma_FF0 S x0 x1 hx1int hρ' hx1⟩
  rw [← hGn, ← hG'n]
  exact natDegree_le_natDegree (minpoly.min S.FF0 x1 hG'm hG'x)

end AbsoluteGrothendieck.GaussFieldAbelConverse.KummerKrasner

end
