import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.CurveStatements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.GaussNormSupremum

namespace AbsoluteGrothendieck.TiltCurvesLeaf

noncomputable section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]

theorem cl_res [IsAlgClosed K] (S : Finset K) :
    ∃ x : K, ‖x‖ ≤ 1 ∧ ∀ s ∈ S, ‖s‖ ≤ 1 → 1 ≤ ‖x - s‖ := by
  classical
  set T := S.filter fun s => ‖s‖ ≤ 1 with hT
  set R : Polynomial K := ∏ s ∈ T, (Polynomial.X - Polynomial.C s) with hR
  have hRm : R.Monic := Polynomial.monic_prod_of_monic _ _ fun s _ => Polynomial.monic_X_sub_C s
  have hd : (Polynomial.X * R).natDegree = 1 + T.card := by
    rw [Polynomial.Monic.natDegree_mul Polynomial.monic_X hRm, Polynomial.natDegree_X, hR,
      Polynomial.natDegree_prod_of_monic _ _ fun s _ => Polynomial.monic_X_sub_C s]
    simp
  have hd1 : (1 : Polynomial K).natDegree < (Polynomial.X * R).natDegree := by
    rw [hd, Polynomial.natDegree_one]; omega
  have hQ : (Polynomial.X * R - 1).degree ≠ 0 := by
    have : 0 < (Polynomial.X * R - 1).natDegree := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hd1, hd]; omega
    exact (Polynomial.natDegree_pos_iff_degree_pos.mp this).ne'
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hQ
  have hx1 : x * ∏ s ∈ T, (x - s) = 1 := by
    have := hx
    simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
      hR, Polynomial.eval_prod, Polynomial.eval_C, Polynomial.eval_one, sub_eq_zero] at this
    exact this
  have hn : ‖x‖ * ∏ s ∈ T, ‖x - s‖ = 1 := by
    rw [← norm_prod, ← norm_mul, hx1, norm_one]
  have hxle : ‖x‖ ≤ 1 := by
    by_contra hlt
    push Not at hlt
    have hge : ∀ s ∈ T, 1 ≤ ‖x - s‖ := by
      intro s hs
      have hs1 : ‖s‖ ≤ 1 := (Finset.mem_filter.mp hs).2
      have h := IsUltrametricDist.norm_add_le_max (x - s) s
      rw [sub_add_cancel] at h
      rcases le_max_iff.mp h with h | h <;> linarith
    have := Finset.one_le_prod₀ hge
    nlinarith
  refine ⟨x, hxle, fun s hs hs1 => ?_⟩
  have hsT : s ∈ T := Finset.mem_filter.mpr ⟨hs, hs1⟩
  have hle : ∀ t ∈ T, ‖x - t‖ ≤ 1 := fun t ht => by
    have h := IsUltrametricDist.norm_add_le_max x (-t)
    rw [← sub_eq_add_neg, norm_neg] at h
    exact h.trans (max_le hxle (Finset.mem_filter.mp ht).2)
  rw [← Finset.mul_prod_erase T _ hsT] at hn
  have hrest : ∏ t ∈ T.erase s, ‖x - t‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun t ht => hle t (Finset.mem_of_mem_erase ht)
  have h0 : 0 ≤ ∏ t ∈ T.erase s, ‖x - t‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  by_contra hlt
  push Not at hlt
  have h1 : ‖x - s‖ * ∏ t ∈ T.erase s, ‖x - t‖ < 1 :=
    (mul_le_of_le_one_right (norm_nonneg _) hrest).trans_lt hlt
  have h2 : ‖x‖ * (‖x - s‖ * ∏ t ∈ T.erase s, ‖x - t‖) < 1 :=
    (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) h0) hxle).trans_lt h1
  linarith

theorem cl_poly_int [IsAlgClosed K] {τ : Type} [Fintype τ] (P : MvPolynomial τ K)
    (hP : ∀ y : τ → K, (∀ t, ‖y t‖ ≤ 1) → ‖MvPolynomial.eval y P‖ ≤ 1) (I : τ →₀ ℕ) :
    ‖MvPolynomial.coeff I P‖ ≤ 1 := by
  classical
  set e := Fintype.equivFin τ
  have h := AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.norm_mvPolynomial_coeff_mul_prod_le_of_eval_le (C := K) (Φ := K) cl_res (Fintype.card τ)
    (MvPolynomial.rename e P) (fun _ => 1) (fun _ => one_ne_zero) 1 ?_ (I.mapDomain e)
  · rw [CompatibilityTheory.MvPolynomial.coeff_rename_mapDomain e e.injective] at h
    simpa using h
  · intro y hy
    rw [MvPolynomial.eval_rename]
    exact hP _ fun t => by simpa using hy (e t)

end

end AbsoluteGrothendieck.TiltCurvesLeaf
