import Mathlib

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.OrthonormalBases

noncomputable section

open Polynomial

variable {L : Type*} [Field L] [IsAlgClosed L]

theorem indep_F {K' F : Subfield L} (hKF : K' ≤ F)
    (hreg : ∀ x ∈ F, IsAlgebraic K' x → x ∈ K') {vp : L} (hint : IsIntegral K' vp) {e : ℕ}
    (hindK : ∀ a : Fin e → L, (∀ i, a i ∈ K') → ∑ i, a i * vp ^ (i : ℕ) = 0 → ∀ i, a i = 0) :
    ∀ h : Fin e → L, (∀ i, h i ∈ F) → ∑ i, h i * vp ^ (i : ℕ) = 0 → ∀ i, h i = 0 := by
  classical
  intro h hF hsum
  set incl : K' →+* F := Subfield.inclusion hKF with hincl
  set g := minpoly K' vp with hg
  have hg0 : g ≠ 0 := minpoly.ne_zero hint
  have hgv : aeval vp g = 0 := minpoly.aeval K' vp
  have hmap : ∀ P : K'[X], (P.map incl).map F.subtype = P.map K'.subtype := fun P => by
    rw [Polynomial.map_map]; rfl
  have hg'v : aeval vp (g.map incl) = 0 := by
    rw [aeval_def, eval₂_map]
    rw [aeval_def] at hgv
    exact hgv
  have hFint : IsIntegral F vp := ⟨g.map incl, (minpoly.monic hint).map incl, by
    rw [← aeval_def]; exact hg'v⟩
  set q := minpoly F vp with hq
  have hqmon : q.Monic := minpoly.monic hFint
  have hqdvd : q ∣ g.map incl := minpoly.dvd F vp hg'v
  set qL := q.map F.subtype with hqL
  have hqLdvd : qL ∣ g.map K'.subtype := by rw [← hmap]; exact Polynomial.map_dvd _ hqdvd
  have hgL0 : g.map K'.subtype ≠ 0 := Polynomial.map_ne_zero hg0
  have hroots : ∀ ρ ∈ qL.roots, IsIntegral K' ρ := by
    intro ρ hρ
    have h1 : ρ ∈ (g.map K'.subtype).roots :=
      Multiset.mem_of_le (Polynomial.roots.le_of_dvd hgL0 hqLdvd) hρ
    have h2 : aeval ρ g = 0 := by
      rw [Polynomial.mem_roots hgL0, Polynomial.IsRoot, Polynomial.eval_map] at h1
      rw [aeval_def]; exact h1
    exact (IsAlgebraic.isIntegral ⟨g, hg0, h2⟩)
  have hsplit : Multiset.card qL.roots = qL.natDegree :=
    (Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits qL))
  have hqLmon : qL.Monic := hqmon.map _
  have hcoef : ∀ n, IsIntegral K' (qL.coeff n) := by
    intro n
    by_cases hn : n ≤ qL.natDegree
    · rw [Polynomial.coeff_eq_esymm_roots_of_card hsplit hn, hqLmon.leadingCoeff, one_mul]
      refine IsIntegral.mul ((isIntegral_one.neg).pow _) ?_
      have hmem : qL.roots.esymm (qL.natDegree - n) ∈ integralClosure K' L := by
        unfold Multiset.esymm
        refine Subalgebra.multiset_sum_mem _ (fun x hx => ?_)
        obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hx
        refine Subalgebra.multiset_prod_mem _ (fun z hz => ?_)
        exact hroots z (Multiset.mem_of_le (Multiset.mem_powersetCard.mp ht).1 hz)
      exact hmem
    · push Not at hn
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hn]
      exact isIntegral_zero
  have hcoefK : ∀ n, qL.coeff n ∈ K' := fun n =>
    hreg _ (by rw [hqL, Polynomial.coeff_map]; exact (q.coeff n).2) (hcoef n).isAlgebraic
  have hdeg : e ≤ qL.natDegree := by
    by_contra hlt
    push Not at hlt
    set a : Fin e → L := fun i => qL.coeff i with ha
    have hsum0 : ∑ i, a i * vp ^ (i : ℕ) = 0 := by
      have h0 : Polynomial.eval vp qL = 0 := by
        rw [hqL, Polynomial.eval_map]
        have := minpoly.aeval F vp
        rw [aeval_def] at this
        exact this
      rw [Polynomial.eval_eq_sum_range' hlt] at h0
      rw [← h0, ← Fin.sum_univ_eq_sum_range (fun i => qL.coeff i * vp ^ i)]
    have := hindK a (fun i => hcoefK i) hsum0 ⟨qL.natDegree, hlt⟩
    rw [ha] at this
    simp only at this
    rw [hqLmon.coeff_natDegree] at this
    exact one_ne_zero this
  have hnat : qL.natDegree = q.natDegree := Polynomial.natDegree_map _
  set P : F[X] := ∑ i : Fin e, C (⟨h i, hF i⟩ : F) * X ^ (i : ℕ) with hP
  have hPv : aeval vp P = 0 := by
    rw [hP, map_sum]
    simp only [map_mul, aeval_C, map_pow, aeval_X]
    exact hsum
  have hP0 : P = 0 := by
    by_contra hPne
    have h1 := minpoly.degree_le_of_ne_zero F vp hPne hPv
    have h2 : P.degree < e := Polynomial.degree_sum_fin_lt _
    have h3 : q.degree < e := lt_of_le_of_lt h1 h2
    have h4 : q.natDegree < e := (Polynomial.natDegree_lt_iff_degree_lt (minpoly.ne_zero hFint)).mpr h3
    omega
  intro i
  have hc := congrArg (fun P => P.coeff (i : ℕ)) hP0
  simp only [hP, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single i] at hc
  · have := congrArg Subtype.val hc
    simpa using this
  · intro j _ hji
    have : (i : ℕ) ≠ j := fun hh => hji (Fin.ext hh).symm
    simp [this]
  · simp

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.OrthonormalBases
