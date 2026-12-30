import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Covers

namespace PadicSections.G.LocalCurveModels

namespace RowIndependenceSpan

variable {F : Type} [Field F]

theorem indep (u v : Fin 2 → F) (hu : u ≠ 0) (h : ∀ c : F, v ≠ c • u) :
    u 0 * v 1 - u 1 * v 0 ≠ 0 := by
  intro hD
  by_cases h0 : u 0 = 0
  · have h1 : u 1 ≠ 0 := by
      intro h1; apply hu; ext i; fin_cases i <;> simp [h0, h1]
    have hv0 : v 0 = 0 := by
      rw [h0] at hD
      have : u 1 * v 0 = 0 := by linear_combination -hD
      rcases mul_eq_zero.mp this with h' | h'
      · exact absurd h' h1
      · exact h'
    apply h (v 1 / u 1)
    ext i; fin_cases i
    · simp [hv0, h0]
    · simp; field_simp
  · apply h (v 0 / u 0)
    ext i; fin_cases i
    · simp; field_simp
    · simp; field_simp; linear_combination hD

theorem exists_eq_smul_add_smul_of_det_ne_zero₂ (u v w : Fin 2 → F) (h : u 0 * v 1 - u 1 * v 0 ≠ 0) :
    ∃ a b : F, w = a • u + b • v := by
  refine ⟨(w 0 * v 1 - w 1 * v 0) / (u 0 * v 1 - u 1 * v 0),
    (u 0 * w 1 - u 1 * w 0) / (u 0 * v 1 - u 1 * v 0), ?_⟩
  have h' : v 1 * u 0 - v 0 * u 1 ≠ 0 := by
    intro h''; apply h; linear_combination h''
  ext i; fin_cases i <;> simp <;> field_simp <;> ring

theorem mem2 (G : Set (Matrix (Fin 2) (Fin 2) F)) {g : Matrix (Fin 2) (Fin 2) F} (hg : g ∈ G) (a b : F) :
    a • (1 : Matrix (Fin 2) (Fin 2) F) + b • g ∈ Algebra.adjoin F G :=
  Subalgebra.add_mem _ (Subalgebra.smul_mem _ (Subalgebra.one_mem _) a)
    (Subalgebra.smul_mem _ (Algebra.subset_adjoin hg) b)

theorem col (G : Set (Matrix (Fin 2) (Fin 2) F))
    (hG : ∀ v ≠ 0, ∃ g ∈ G, ∀ c : F, g.mulVec v ≠ c • v)
    (u : Fin 2 → F) (hu : u ≠ 0) (w : Fin 2 → F) :
    ∃ X ∈ Algebra.adjoin F G, X.mulVec u = w := by
  obtain ⟨g, hg, hgu⟩ := hG u hu
  obtain ⟨a, b, hw⟩ := exists_eq_smul_add_smul_of_det_ne_zero₂ u (g.mulVec u) w (indep u _ hu hgu)
  refine ⟨a • 1 + b • g, mem2 G hg a b, ?_⟩
  rw [hw, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]

theorem row (G : Set (Matrix (Fin 2) (Fin 2) F))
    (hG : ∀ v ≠ 0, ∃ g ∈ G, ∀ c : F, g.mulVec v ≠ c • v)
    (w : Fin 2 → F) (hw : w ≠ 0) (z : Fin 2 → F) :
    ∃ Y ∈ Algebra.adjoin F G, Matrix.vecMul w Y = z := by
  have hv : (![-w 1, w 0] : Fin 2 → F) ≠ 0 := by
    intro h; apply hw
    have h0 := congrFun h 0; have h1 := congrFun h 1
    simp at h0 h1
    ext i; fin_cases i <;> simp [h0, h1]
  obtain ⟨g, hg, hgv⟩ := hG _ hv
  have hi : ∀ c : F, Matrix.vecMul w g ≠ c • w := by
    intro c hc
    have e0 := congrFun hc 0; have e1 := congrFun hc 1
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two] at e0 e1
    have hy0 : (g.mulVec ![-w 1, w 0]) 0 = g 0 0 * -w 1 + g 0 1 * w 0 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hy1 : (g.mulVec ![-w 1, w 0]) 1 = g 1 0 * -w 1 + g 1 1 * w 0 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hdot : w 0 * (g 0 0 * -w 1 + g 0 1 * w 0) + w 1 * (g 1 0 * -w 1 + g 1 1 * w 0) = 0 := by
      linear_combination (-(w 1)) * e0 + w 0 * e1
    by_cases h0 : w 0 = 0
    · have h1 : w 1 ≠ 0 := fun h1 => hw (by ext i; fin_cases i <;> simp [h0, h1])
      apply hgv (-(g 0 0 * -w 1 + g 0 1 * w 0) / w 1)
      ext i; fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, smul_eq_mul]
        rw [hy0]; simp; field_simp; ring
      · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul]
        rw [hy1]
        have : w 1 * (w 1 * g 1 0) = 0 := by rw [h0] at hdot; linear_combination -hdot
        have hg10 : g 1 0 = 0 := by
          rcases mul_eq_zero.mp this with h' | h'
          · exact absurd h' h1
          · rcases mul_eq_zero.mp h' with h'' | h''
            · exact absurd h'' h1
            · exact h''
        simp [h0, hg10]
    · apply hgv ((g 1 0 * -w 1 + g 1 1 * w 0) / w 0)
      ext i; fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, smul_eq_mul]
        rw [hy0]; simp; field_simp; linear_combination hdot
      · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul]
        rw [hy1]; simp; field_simp
  obtain ⟨a, b, hz⟩ := exists_eq_smul_add_smul_of_det_ne_zero₂ w (Matrix.vecMul w g) z (indep w _ hw hi)
  refine ⟨a • 1 + b • g, mem2 G hg a b, ?_⟩
  rw [hz, Matrix.vecMul_add, Matrix.vecMul_smul, Matrix.vecMul_smul, Matrix.vecMul_one]

end RowIndependenceSpan
end PadicSections.G.LocalCurveModels

namespace PadicSections.G.LocalCurveModels

open RowIndependenceSpan in
theorem rowIndependence_holds : IrreducibleMatrixSetStatement := by
  intro F _ _ G hG hC
  have he : (![1, 0] : Fin 2 → F) ≠ 0 := by
    intro h; have := congrFun h 0; simp at this
  obtain ⟨g, hg, hge⟩ := hG _ he
  have hD := indep _ _ he hge
  have key : ∃ X ∈ Algebra.adjoin F G, ∃ u : Fin 2 → F, u ≠ 0 ∧
      X = Matrix.vecMulVec u ![0, 1] := by
    by_contra hno
    push Not at hno
    have hcomm : ∀ X ∈ Algebra.adjoin F G, Commute g X := by
      intro X hX
      obtain ⟨a, b, hab⟩ := exists_eq_smul_add_smul_of_det_ne_zero₂ _ _ (X.mulVec ![1, 0]) hD
      set Y := X - (a • 1 + b • g) with hY
      have hYm : Y ∈ Algebra.adjoin F G := Subalgebra.sub_mem _ hX (mem2 G hg a b)
      have hYe : Y.mulVec ![1, 0] = 0 := by
        rw [hY, Matrix.sub_mulVec, hab, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
          Matrix.one_mulVec, sub_self]
      have hY0 : ∀ i, Y i 0 = 0 := by
        intro i
        have := congrFun hYe i
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
      have hYv : Y = Matrix.vecMulVec (fun i => Y i 1) ![0, 1] := by
        ext i j; fin_cases j <;> simp [Matrix.vecMulVec_apply, hY0]
      have hu : (fun i => Y i 1) = 0 := by
        by_contra hu; exact hno Y hYm _ hu hYv
      have hY00 : Y = 0 := by rw [hYv, hu]; ext i j; simp [Matrix.vecMulVec_apply]
      have hX' : X = a • 1 + b • g := by rw [← sub_eq_zero]; exact hY00
      rw [hX']
      exact ((Commute.one_right g).smul_right a).add_right ((Commute.refl g).smul_right b)
    obtain ⟨c, hc⟩ := hC g (fun g' hg' => hcomm g' (Algebra.subset_adjoin hg'))
    apply hge c
    rw [hc, Matrix.smul_mulVec, Matrix.one_mulVec]
  obtain ⟨X, hX, u, hu, rfl⟩ := key
  have hw : (![0, 1] : Fin 2 → F) ≠ 0 := by
    intro h; have := congrFun h 1; simp at this
  have hsingle : ∀ i j : Fin 2, Matrix.single i j (1 : F) ∈ Algebra.adjoin F G := by
    intro i j
    obtain ⟨P, hP, hPu⟩ := col G hG u hu (Pi.single i 1)
    obtain ⟨Q, hQ, hQw⟩ := row G hG _ hw (Pi.single j 1)
    have e : P * Matrix.vecMulVec u ![0, 1] * Q = Matrix.single i j 1 := by
      rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, hPu, hQw]
      ext a b
      simp only [Matrix.vecMulVec_apply, Matrix.single_apply, Pi.single_apply]
      rcases eq_or_ne a i with rfl | ha <;> rcases eq_or_ne b j with rfl | hb <;>
        simp [*, Ne.symm]
    rw [← e]
    exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ hP hX) hQ
  rw [eq_top_iff]
  intro M _
  rw [Matrix.matrix_eq_sum_single M]
  refine Subalgebra.sum_mem _ fun i _ => Subalgebra.sum_mem _ fun j _ => ?_
  have e : Matrix.single i j (M i j) = M i j • Matrix.single i j (1 : F) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [e]
  exact Subalgebra.smul_mem _ (hsingle i j) _

end PadicSections.G.LocalCurveModels
