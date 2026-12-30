import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.WeierstrassInvariant.RestrictionBounds
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.GaussNormSupremum

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.R

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem norm_sub_le_max_norm₆ (a b : Cp) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max a (-b)

theorem norm_eq_one_of_sub_one {v : Cp} (h : ‖v - 1‖ < 1) : ‖v‖ = 1 := by
  have hne : ‖v - 1‖ ≠ ‖(1 : Cp)‖ := by rw [norm_one]; exact h.ne
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne
  rw [sub_add_cancel, norm_one] at this
  rw [this]; exact max_eq_right h.le

theorem exists_integral_one_le_norm_sub (S : W4Base p Cp G) (T : Finset Cp) (hT : ∀ s ∈ T, s ∈ S.K' ∧ ‖s‖ ≤ 1) :
    ∃ x ∈ S.K', ‖x‖ ≤ 1 ∧ ∀ s ∈ T, 1 ≤ ‖x - s‖ := by
  classical
  set Q : Polynomial S.K' := ∏ s ∈ T.attach,
    (Polynomial.X - Polynomial.C (⟨s.1, (hT s.1 s.2).1⟩ : S.K')) with hQdef
  have hQ : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun s _ => Polynomial.monic_X_sub_C _
  have hXQ : (Polynomial.X * Q).Monic := Polynomial.monic_X.mul hQ
  have hdXQ : (Polynomial.X * Q).natDegree = Q.natDegree + 1 :=
    Polynomial.natDegree_X_mul hQ.ne_zero
  have hdeg1 : (1 : Polynomial S.K').natDegree < (Polynomial.X * Q).natDegree := by
    rw [Polynomial.natDegree_one, hdXQ]; exact Nat.succ_pos _
  set P : Polynomial S.K' := Polynomial.X * Q - 1 with hPdef
  have hPm : P.Monic := hXQ.sub_of_left (Polynomial.degree_lt_degree hdeg1)
  have hPd : 0 < P.natDegree := by
    rw [hPdef, Polynomial.natDegree_sub_eq_left_of_natDegree_lt hdeg1, hdXQ]; exact Nat.succ_pos _
  set Pc : Polynomial Cp := Polynomial.X * (∏ s ∈ T.attach, (Polynomial.X - Polynomial.C s.1)) - 1
    with hPc
  have hmap : P.map (algebraMap S.K' Cp) = Pc := by
    simp only [hPdef, hQdef, hPc, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_prod,
      Polynomial.map_X, Polynomial.map_C, Polynomial.map_one]
    rfl
  have hW : AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.weightedCoeffLeOne (1 : ℝ) (Polynomial.X * (∏ s ∈ T.attach,
      (Polynomial.X - Polynomial.C s.1)) : Polynomial Cp) := by
    refine AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.weightedCoeffLeOne_mul one_pos ?_ (AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.weightedCoeffLeOne_prod one_pos _ _ fun s _ => ?_)
    · intro k; rw [Polynomial.coeff_X]; split_ifs <;> simp
    · intro k
      rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
      rcases k with _ | _ | k
      · simpa using (hT s.1 s.2).2
      · simp
      · simp
  have hcoeff : ∀ i, ‖((P.coeff i : S.K') : Cp)‖ ≤ 1 := by
    intro i
    have e : ((P.coeff i : S.K') : Cp) = Pc.coeff i := by
      rw [← hmap, Polynomial.coeff_map]; rfl
    rw [e, hPc, Polynomial.coeff_sub]
    refine (norm_sub_le_max_norm₆ _ _).trans (max_le ?_ ?_)
    · simpa using hW i
    · rw [Polynomial.coeff_one]; split_ifs <;> simp
  obtain ⟨x, hxK, hx1, hxP⟩ := S.K'_res P hPm hPd hcoeff
  have hev : Polynomial.aeval x P = Pc.eval x := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hmap]
  rw [hev, hPc] at hxP
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_prod,
    Polynomial.eval_C, Polynomial.eval_one] at hxP
  have hv := norm_eq_one_of_sub_one hxP
  refine ⟨x, hxK, hx1, fun s hs => ?_⟩
  have hle : ∀ t ∈ T.attach, ‖x - t.1‖ ≤ 1 := fun t _ =>
    (norm_sub_le_max_norm₆ _ _).trans (max_le hx1 (hT t.1 t.2).2)
  have hsplit := Finset.mul_prod_erase T.attach (fun t => x - t.1) (Finset.mem_attach T ⟨s, hs⟩)
  rw [← hsplit, norm_mul, norm_mul, norm_prod] at hv
  have hrest : ∏ t ∈ T.attach.erase ⟨s, hs⟩, ‖x - t.1‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun t ht => hle t (Finset.mem_of_mem_erase ht)
  have h0 : 0 ≤ ‖x - s‖ := norm_nonneg _
  have h1 : 0 ≤ ∏ t ∈ T.attach.erase ⟨s, hs⟩, ‖x - t.1‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  simp only at hv
  by_contra hlt
  push Not at hlt
  have hBC : ‖x - s‖ * ∏ t ∈ T.attach.erase ⟨s, hs⟩, ‖x - t.1‖ < 1 :=
    (mul_le_of_le_one_right h0 hrest).trans_lt hlt
  have : ‖x‖ * (‖x - s‖ * ∏ t ∈ T.attach.erase ⟨s, hs⟩, ‖x - t.1‖) < 1 :=
    (mul_le_of_le_one_left (mul_nonneg h0 h1) hx1).trans_lt hBC
  linarith

theorem exists_finset_card_pairwise_one_le_norm_sub (S : W4Base p Cp G) (n : ℕ) : ∃ T : Finset Cp, T.card = n ∧
    (∀ t ∈ T, t ∈ S.K' ∧ ‖t‖ ≤ 1) ∧ ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' → 1 ≤ ‖t - t'‖ := by
  classical
  induction n with
  | zero => exact ⟨∅, by simp, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨T, hcard, hle, hsep⟩ := ih
    obtain ⟨x, hxK, hx, hxs⟩ := exists_integral_one_le_norm_sub S T hle
    have hxT : x ∉ T := by
      intro h
      have := hxs x h
      simp at this
      linarith
    refine ⟨insert x T, by rw [Finset.card_insert_of_notMem hxT, hcard], ?_, ?_⟩
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact ⟨hxK, hx⟩
      · exact hle t ht
    · intro t ht t' ht' hne
      rw [Finset.mem_insert] at ht ht'
      rcases ht with ht | ht <;> rcases ht' with ht' | ht'
      · exact absurd (ht.trans ht'.symm) hne
      · rw [ht]; exact hxs t' ht'
      · rw [ht', ← norm_neg, neg_sub]; exact hxs t ht
      · exact hsep t ht t' ht' hne

theorem eval_le_one (Q : Polynomial Cp) (hQ : ∀ k, ‖Q.coeff k‖ ≤ 1) {x : Cp} (hx : ‖x‖ ≤ 1) :
    ‖Q.eval x‖ ≤ 1 := by
  rw [Polynomial.eval_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  rw [norm_mul, norm_pow]
  exact mul_le_one₀ (hQ i) (by positivity) (pow_le_one₀ (norm_nonneg _) hx)

theorem exists_norm_polynomial_eval_eq_one (S : W4Base p Cp G) (Q : Polynomial Cp) (hQ : ∀ k, ‖Q.coeff k‖ ≤ 1)
    (k0 : ℕ) (hk0 : ‖Q.coeff k0‖ = 1) : ∃ x ∈ S.K', ‖x‖ ≤ 1 ∧ ‖Q.eval x‖ = 1 := by
  classical
  obtain ⟨T, hcard, hle, hsep⟩ := exists_finset_card_pairwise_one_le_norm_sub S (Q.natDegree + 1)
  have hinj : Set.InjOn (id : Cp → Cp) T := Function.injective_id.injOn
  have hdeg : Q.degree < T.card := by
    rw [hcard]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast Nat.lt_succ_self _)
  have hQi := Lagrange.eq_interpolate hinj hdeg
  have hWb : ∀ i ∈ T, AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.weightedCoeffLeOne (1 : ℝ) (Lagrange.basis T id i) := by
    intro i hi
    unfold Lagrange.basis
    refine AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.weightedCoeffLeOne_prod one_pos _ _ fun j hj => ?_
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have hjT : j ∈ T := Finset.mem_of_mem_erase hj
    exact AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.weightedCoeffLeOne_basisDivisor one_pos _ _ (hsep i hi j hjT (Ne.symm hji)) (hle j hjT).2
  have hTne : T.Nonempty := by rw [← Finset.card_pos, hcard]; exact Nat.succ_pos _
  have hc : Q.coeff k0 = ∑ i ∈ T, Q.eval i * (Lagrange.basis T id i).coeff k0 := by
    conv_lhs => rw [hQi]
    simp [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
  obtain ⟨i, hi, hmax⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hTne
    (fun i => Q.eval i * (Lagrange.basis T id i).coeff k0)
  rw [← hc, hk0, norm_mul] at hmax
  have hb : ‖(Lagrange.basis T id i).coeff k0‖ ≤ 1 := by simpa using hWb i hi k0
  have hev := eval_le_one Q hQ (hle i hi).2
  refine ⟨i, (hle i hi).1, (hle i hi).2, le_antisymm hev ?_⟩
  by_contra hlt
  push Not at hlt
  have : ‖Q.eval i‖ * ‖(Lagrange.basis T id i).coeff k0‖ < 1 :=
    (mul_le_of_le_one_right (norm_nonneg _) hb).trans_lt hlt
  linarith

theorem mv_eval_le_one {m : ℕ} (P : MvPolynomial (Fin m) Cp)
    (hP : ∀ I, ‖P.coeff I‖ ≤ 1) {w : Fin m → Cp} (hw : ∀ l, ‖w l‖ ≤ 1) :
    ‖MvPolynomial.eval w P‖ ≤ 1 := by
  rw [CompatibilityTheory.MvPolynomial.eval_eq]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun d _ => ?_
  rw [norm_mul, norm_prod]
  refine mul_le_one₀ (hP d) (Finset.prod_nonneg fun _ _ => norm_nonneg _) ?_
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun l _ => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hw l)

theorem exists_norm_mvPolynomial_eval_eq_one (S : W4Base p Cp G) : ∀ (m : ℕ) (P : MvPolynomial (Fin m) Cp),
    (∀ I, ‖P.coeff I‖ ≤ 1) → ∀ I0, ‖P.coeff I0‖ = 1 →
    ∃ w : Fin m → Cp, (∀ l, w l ∈ S.K' ∧ ‖w l‖ ≤ 1) ∧ ‖MvPolynomial.eval w P‖ = 1 := by
  intro m
  induction m with
  | zero =>
    intro P _ I0 hI0
    have hI : I0 = 0 := Subsingleton.elim _ _
    subst hI
    refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
    have hPC : P = MvPolynomial.C (MvPolynomial.coeff 0 P) := CompatibilityTheory.MvPolynomial.eq_C_of_isEmpty P
    rw [hPC, MvPolynomial.eval_C]
    exact hI0
  | succ m ih =>
    intro P hP I0 hI0
    set Q := MvPolynomial.finSuccEquiv Cp m P with hQ
    have hQc : ∀ k (J : Fin m →₀ ℕ), MvPolynomial.coeff J (Q.coeff k) = P.coeff (Finsupp.cons k J) := by
      intro k J; rw [hQ, CompatibilityTheory.MvPolynomial.finSuccEquiv_coeff_coeff]
    obtain ⟨w', hw', hw'1⟩ := ih (Q.coeff (I0 0)) (fun J => by rw [hQc]; exact hP _)
      (Finsupp.tail I0) (by rw [hQc, Finsupp.cons_tail]; exact hI0)
    set R : Polynomial Cp := Q.map (MvPolynomial.eval w') with hR
    have hRc : ∀ k, R.coeff k = MvPolynomial.eval w' (Q.coeff k) := fun k => by
      rw [hR, Polynomial.coeff_map]
    obtain ⟨x, hxK, hx1, hxR⟩ := exists_norm_polynomial_eval_eq_one S R
      (fun k => by
        rw [hRc]
        exact mv_eval_le_one _ (fun J => by rw [hQc]; exact hP _) fun l => (hw' l).2)
      (I0 0) (by rw [hRc]; exact hw'1)
    refine ⟨Fin.cons x w', fun l => ?_, ?_⟩
    · refine Fin.cases ?_ ?_ l
      · simpa using ⟨hxK, hx1⟩
      · intro j; simpa using hw' j
    · rw [MvPolynomial.eval_eq_eval_mv_eval']
      exact hxR

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.R
