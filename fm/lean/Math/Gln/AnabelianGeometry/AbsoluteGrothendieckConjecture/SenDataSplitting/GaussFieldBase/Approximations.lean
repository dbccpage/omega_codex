import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFieldBase.GroupAction

namespace AbsoluteGrothendieck.W71.GaussFieldBase

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0

noncomputable section

variable {p : ℕ} [Fact p.Prime] {g : ℕ} (G : GaussField₂ p g) {d : ℕ} (ι : Fin (d + 1) ↪ Fin g)
  (hg : d + 1 ≤ g) (K : IntermediateField (completedMaxUnramified p) ℂ_[p]) [FiniteDimensional (completedMaxUnramified p) K]

theorem gaussField_continuous_io : Continuous G.io := (AddMonoidHomClass.isometry_of_norm G.io G.io_norm).continuous

abbrev gaussRatioPoint (j : Fin (d + 1)) : G.CC := G.θ (ι j) / G.θ (ι 0)

theorem gaussPoint_zero_eq_one : gaussRatioPoint G ι 0 = 1 := div_self (gaussVariable_ne_zero₃ G _)

theorem y_cast (i : Fin d) : gaussBaseVariable G ι hg (Fin.castAdd (g - d) i) = gaussRatioPoint G ι i.succ := by
  simp only [gaussBaseVariable, gaussVariableRatio, if_pos (castAdd_mem_ratioIndexSet (g := g) i), gaussVariableOrder_castAdd, tau_d0, gaussRatioPoint,
    div_eq_mul_inv]

theorem norm_eval_gaussBaseVariable_eq_iSup (P : MvPolynomial (Fin (d + (g - d))) G.CC) (hP : ∀ I, P.coeff I ∈ G.C') :
    ‖MvPolynomial.eval (gaussBaseVariable G ι hg) P‖ = ⨆ I, ‖P.coeff I‖ * ∏ i, ‖gaussBaseVariable G ι hg i‖ ^ (I i) := by
  simp only [gaussBaseVariable, norm_gaussVariableRatio_eq_one, one_pow, Finset.prod_const_one, mul_one]
  exact norm_eval_gaussVariableRatio_eq_iSup G _ _ _ (d0_notin hg) P hP

theorem FF_le_topologicalClosure_closure_union_range_y : G.FF ≤
    (Subfield.closure ((G.C' : Set G.CC) ∪ Set.range (gaussBaseVariable G ι hg))).topologicalClosure :=
  FF_le_of_isClosed_of_y_mem G ι hg _ (Subfield.isClosed_topologicalClosure _)
    (fun x hx => Subfield.le_topologicalClosure _ (Subfield.subset_closure (Or.inl hx)))
    (fun i => Subfield.le_topologicalClosure _ (Subfield.subset_closure (Or.inr ⟨i, rfl⟩)))

theorem gaussField_y_mem_Ph (i : Fin (d + (g - d))) : gaussBaseVariable G ι hg i ∈ gaussBaseVariableField G ι hg K :=
  Subfield.le_topologicalClosure _ (Subfield.subset_closure (Or.inr ⟨i, rfl⟩))

theorem FF_le_topologicalClosure_closure_union_isAlgebraic : G.FF ≤ (Subfield.closure ((gaussBaseVariableField G ι hg K : Set G.CC) ∪
    {w | IsAlgebraic (gaussFieldBaseDef1 G K) w})).topologicalClosure := by
  refine FF_le_of_isClosed_of_y_mem G ι hg _ (Subfield.isClosed_topologicalClosure _) (fun x hx => ?_)
    (fun i => Subfield.le_topologicalClosure _ (Subfield.subset_closure (Or.inl (gaussField_y_mem_Ph G ι hg K i))))
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨y, hy, hxy⟩ := exists_isAlgebraic_norm_sub_lt₂ G K x hx ε hε
  exact ⟨y, Subfield.subset_closure (Or.inr hy), by rw [dist_eq_norm]; exact hxy⟩

theorem gaussPoint_mem_Ph (j : Fin (d + 1)) : gaussRatioPoint G ι j ∈ gaussBaseVariableField G ι hg K := by
  refine Fin.cases ?_ (fun i => ?_) j
  · rw [gaussPoint_zero_eq_one]; exact one_mem _
  · rw [← y_cast]; exact gaussField_y_mem_Ph G ι hg K _

theorem isAlgebraic_gaussPoint (j : Fin (d + 1)) : IsAlgebraic (Subfield.closure ((gaussFieldBaseDef1 G K : Set G.CC) ∪
    Set.range fun i : Fin d => gaussBaseVariable G ι hg (Fin.castAdd (g - d) i))) (gaussRatioPoint G ι j) := by
  refine Fin.cases ?_ (fun i => ?_) j
  · rw [gaussPoint_zero_eq_one]; exact isAlgebraic_one
  · have hm : gaussRatioPoint G ι i.succ ∈ Subfield.closure ((gaussFieldBaseDef1 G K : Set G.CC) ∪
        Set.range fun i : Fin d => gaussBaseVariable G ι hg (Fin.castAdd (g - d) i)) :=
      Subfield.subset_closure (Or.inr ⟨i, y_cast G ι hg i⟩)
    exact isAlgebraic_algebraMap (⟨_, hm⟩ : Subfield.closure _)

theorem eq_zero_of_sum_mul_gaussPoint_eq_zero (a : Fin (d + 1) → G.CC) (ha : ∀ j, a j ∈ gaussFieldBaseDef1 G K)
    (h0 : ∑ j, a j * gaussRatioPoint G ι j = 0) : a = 0 := by
  have h1 := norm_sum_mul_gaussRatio_eq_iSup G ι a fun j => gaussFieldBase_lemma4 G K (ha j)
  rw [h0, norm_zero] at h1
  funext j
  have h2 : ‖a j‖ ≤ ⨆ j, ‖a j‖ := le_ciSup (Set.finite_range fun j => ‖a j‖).bddAbove j
  rw [← h1] at h2
  exact norm_le_zero_iff.1 h2

end

end AbsoluteGrothendieck.W71.GaussFieldBase
