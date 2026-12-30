import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Characters
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.CocycleTraces.RankOne

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles Polynomial
open scoped Pointwise
section
theorem exp_upper_nilpotent_fin_two (p : ℕ) [Fact p.Prime] {A : Type} [NormedCommRing A] [NormedAlgebra ℚ_[p] A] (x : A) : NormedSpace.exp (!![0, x; 0, 0] : Matrix (Fin 2) (Fin 2) A) = !![1, x; 0, 1] := by
  have N2 : (!![0, x; 0, 0] : Matrix (Fin 2) (Fin 2) A) ^ 2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two]
  rw [NormedSpace.exp_eq_tsum ℚ_[p]]
  dsimp only
  rw [tsum_eq_sum (s := Finset.range 2) fun n hn => ?_]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Finset.sum_range_succ]
  · rw [pow_eq_zero_of_le (by simp at hn; omega) N2, smul_zero]
end
theorem cz_of_w0_re_he_hu : W0 → RestrictionSmallCharts → FieldOnChart₂ → FirstAuxiliaryReduction → CornerReadOnSheet := by
  intro w re _ hu p _ X hp c M t B J V ρ b ε l g i h a β gβ q W hW hcr
  have ev := w.2.2.2.2.2.2.1
  have ck := circle_charts_with_derivation_of_base w
  have p0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨sh, hJ, -, z, r, hz, hr, e⟩ := i.1
  obtain ⟨r0, -, y, -, -⟩ := (ck p X hp t h.1).2.2 c z r g e
  have yb : c.Y ⊆ X.PP t Bᶜ := y.le.trans <| PP_mono fun x hx => (sh.2.2.2.1 x (mem_closedBall_iff_norm.2 (by
    rw [show x - X.ev V t = (x - z) + (z - X.ev V t) by ring]
    exact ultrametric_norm_add_le_of_le₁₃ (le_of_eq_of_le hx hr) hz))).1
  obtain ⟨oj, -⟩ := ((re p X hp).2.1 t B J _ _ h hJ).2 c M (Y0_subset_Y.trans yb) ⟨z, r, .inl e⟩
  obtain ⟨S, -, hS, sj⟩ := oj.2
  obtain ⟨-, -, εf⟩ := chartRing_idempotent_contracting_fixed i
  have eW : M.e W ε = 1 := (i.2 W).1 hW
  obtain ⟨x, -, hx⟩ := exists_norm_kummerCocycle_le_of_fixes ev hp c (δ := (p : ℝ)⁻¹ / (‖β‖ + 1)) (div_pos (inv_pos.2 p0) (by positivity))
  have hth := smul_higgsField_mul_eq_of_solution M hp ck hu h g e W (yb W.2) (hS.insert x) (d := ε • !![1, -a; 0, 1]) (η := !![0, β; 0, 0]) (by
    simp [Matrix.det_fin_two, eW]) fun s hs => by
    have a' : s.1 ∈ J := sj ⟨s.2, Fx_antitone (Set.union_subset_union_left _ (Set.subset_insert _ _)) hs⟩
    have cs := h.2.2.1 a'
    have sx : ‖(c.κ s : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ / (‖β‖ + 1) := hx s s.2 (mem_pointwiseFixer_iff_forall.1 hs x (Or.inl (Set.mem_insert _ _)))
    have nb : ‖(c.κ s : ℚ_[p]) • β‖ ≤ (p : ℝ)⁻¹ := by
      refine (norm_smul_le _ _).trans ((mul_le_mul_of_nonneg_right sx (norm_nonneg _)).trans ?_)
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (by linarith) (inv_pos.2 p0).le
    refine ⟨?_, fun i j => ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [gβ s cs]
    · fin_cases i <;> fin_cases j <;> simp [nb]
    · have E : (c.κ s : ℚ_[p]) • (!![0, β; 0, 0] : Matrix (Fin 2) (Fin 2) M.A) = !![0, (c.κ s : ℚ_[p]) • β; 0, 0] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [E, exp_upper_nilpotent_fin_two p]
      have qs := q s a'
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, εf s a']
      rw [← mul_smul_comm]; linear_combination qs
  have n0 : ((X.ev W t - z : Qb p) : ℂ_[p]) ≠ 0 := by
    rw [← norm_pos_iff, PadicComplex.norm_extends, (y.le W.2).2.2]; exact norm_pos_iff.2 r0
  have c0 : th X t (fun s => !![1, zC p (l s); 0, 1]) W 0 1 = 0 := hcr
  have h00 := congrFun (congrFun hth 0) 0
  have h01 := congrFun (congrFun hth 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, eW, c0, n0] at h00
  simp [Matrix.mul_apply, Fin.sum_univ_two, eW, c0, h00] at h01
  exact h01.symm
end ProPGrothendieck.SurfaceActionWeightCriterion
