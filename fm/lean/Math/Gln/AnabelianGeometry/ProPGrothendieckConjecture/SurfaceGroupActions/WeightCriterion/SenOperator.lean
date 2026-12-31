import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ContinuousHomomorphisms

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Pointwise Matrix
section
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {Z : Ac Y} {O : Subgroup Y.Q} {h : ℕ} {x : Ix h → Y.Q}
theorem sum_smul_comp_eq_mulVec {l : Fin (h + h) → Y.Q → ℂ_[p]} {P : Matrix _ _ ℂ_[p]} (hP : ∀ i j, P i j = l j (x (finSumFinEquiv.symm i))) (a : Fin (h + h) → ℂ_[p]) :
    (∑ j, a j • l j) ∘ x ∘ finSumFinEquiv.symm = P *ᵥ a := by
  ext i; simp [Matrix.mulVec, dotProduct, hP, mul_comm]
theorem exists_comp_eq_mulVec_and_eqOn_sub_sum (sy : SystemsCocyclesSecondHomology) (y : Y.IsSurfaceSystemOf O x) {l : Fin (h + h) → _} (z : ∀ j, NodalCurveWithGroup.IsCharacterCocyclePair O 1 (l j)) {P : GL _ ℂ_[p]} (hP : ∀ i j, P.1 i j = l j (x (finSumFinEquiv.symm i)))
    {m} (zm : NodalCurveWithGroup.IsCharacterCocyclePair O 1 m) : ∃ a : Fin (h + h) → ℂ_[p], m ∘ x ∘ finSumFinEquiv.symm = P.1 *ᵥ a ∧ Set.EqOn (m - ∑ j, a j • l j) 0 O := by
  have e : m ∘ x ∘ finSumFinEquiv.symm = P.1 *ᵥ (P⁻¹.1 *ᵥ (m ∘ x ∘ finSumFinEquiv.symm)) := by rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  refine ⟨_, e, fun u hu => sub_eq_zero.2 ?_⟩
  refine (((sy p Y O).2 h x y).2.2.1 1 m 1 _ zm ((continuousHomSubmodule₂ O).sum_mem fun j _ => (continuousHomSubmodule₂ O).smul_mem _ (z j)) rfl).2 ?_ hu
  rw [← sum_smul_comp_eq_mulVec hP] at e
  ext i
  simpa only [Function.comp_apply, Equiv.symm_apply_apply] using congrFun e (finSumFinEquiv i)
theorem exists_basis_mem_weightGenerators (sy : SystemsCocyclesSecondHomology) (y : Y.IsSurfaceSystemOf O x) {A : Subgroup Z.E} (w : Z.HasWeightsZeroOneOn A O) : ∃ (l : Fin (h + h) → _) (k : Fin (h + h) → ℕ) (P : GL _ ℂ_[p]),
    (∀ j, (k j = 0 ∨ k j = 1) ∧ l j ∈ weightGenerators Z A O (k j)) ∧ ∀ i j, P.1 i j = l j (x (finSumFinEquiv.symm i)) := by
  let L := LinearMap.funLeft ℂ_[p] ℂ_[p] (x ∘ finSumFinEquiv.symm)
  have t : Submodule.span ℂ_[p] (L '' (weightGenerators Z A O 0 ∪ weightGenerators Z A O 1)) = ⊤ := by
    rw [← Submodule.map_span, Submodule.span_union, eq_top_iff]
    intro v _
    obtain ⟨l, z, e⟩ := exists_zc_one_apply_eq sy y v
    exact ⟨l, w l z, (funext e).symm⟩
  have := Submodule.exists_fun_fin_finrank_span_eq ℂ_[p] (L '' (weightGenerators Z A O 0 ∪ weightGenerators Z A O 1))
  rw [t, finrank_top, Module.finrank_fin_fun] at this
  obtain ⟨f, a, -, b⟩ := this
  have c : ∀ j, ∃ l k, ((k = 0 ∨ k = 1) ∧ l ∈ weightGenerators Z A O k) ∧ L l = f j := fun j => by
    obtain ⟨l, d | d, e⟩ := a j
    exacts [⟨l, 0, ⟨.inl rfl, d⟩, e⟩, ⟨l, 1, ⟨.inr rfl, d⟩, e⟩]
  choose l k d e using c
  obtain ⟨P, hP⟩ := (Matrix.linearIndependent_cols_iff_isUnit (A := (Matrix.of f)ᵀ)).1 b
  exact ⟨l, k, P, d, fun i j => by rw [hP]; exact (congrFun (e j) i).symm⟩
end
theorem senOperatorWeightCriterion_of_weightSpaceProperties : SenOperatorUnique → SystemsCocyclesSecondHomology → WeightSpaceProperties → DecompositionLocalConj → SenOperatorWeightCriterion := by
  intro un sy wk lo p _ Y Z W O h x U T ρ y r V hV
  obtain ⟨w1, w2, -⟩ := (wk p Y Z _ (lo p Y Z W V hV).1).2 ⟨O, y.1⟩
  have xO : ∀ i, x i ∈ O := fun i => by obtain ⟨-, w, a, -⟩ := y; rw [a]; exact (w i).2
  refine ⟨⟨fun w => ?_, fun ⟨w, a, P, b⟩ m zm => ?_⟩, fun w Θ sn => ?_⟩
  · obtain ⟨l, k, P, a, b⟩ := exists_basis_mem_weightGenerators sy y w
    exact ⟨fun j => -k j, fun j => (a j).1.imp (by simp) (by simp), P, (mem_weightGenerators_iff_eventuallyInStabilizer sy y r (fun j => (a j).2.1) k b).1 fun j => (a j).2⟩
  · choose l z e using fun j => exists_zc_one_apply_eq sy y fun i => P.1 i j
    obtain ⟨k, rfl, c⟩ : ∃ k : _ → ℕ, w = (fun j => (-k j : ℤ)) ∧ ∀ j, k j = 0 ∨ k j = 1 :=
      ⟨fun j => (w j).natAbs, funext fun j => by rcases a j with a | a <;> simp [a], fun j => by rcases a j with a | a <;> simp [a]⟩
    have g := (mem_weightGenerators_iff_eventuallyInStabilizer sy y r z k fun i j => e j i).2 b
    obtain ⟨u, -, d⟩ := exists_comp_eq_mulVec_and_eqOn_sub_sum sy y z (fun i j => e j i) zm
    rw [← sub_add_cancel m (∑ j, u j • l j)]
    refine add_mem (Submodule.mem_sup_left (w2 0 _ d)) (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_)
    have g := g j
    rcases c j with c | c <;> rw [c] at g
    exacts [Submodule.mem_sup_left (Submodule.subset_span g), Submodule.mem_sup_right (Submodule.subset_span g)]
  obtain ⟨l, k, P, a, b⟩ := exists_basis_mem_weightGenerators sy y w
  have g := (mem_weightGenerators_iff_eventuallyInStabilizer sy y r (fun j => (a j).2.1) k b).1 fun j => (a j).2
  let D : Matrix (Fin (h + h)) (Fin (h + h)) ℂ_[p] := Matrix.diagonal fun j => ((-k j : ℤ) : ℂ_[p])
  have q : P.1 * D * P⁻¹.1 * P = P * D := Units.inv_mul_cancel_right _ _
  have s2 : W.X.IsSenOperatorAt ρ V (P.1 * D * P⁻¹.1) := (Sn_iff_exists_isExponentialBasis ex_holds₂ Y.odd).2 ⟨P, integerDiagonalMatrix p fun j => -k j, q, EventuallyInStabilizer.mono g fun s c t d e => by
    rw [exp_smul_integerDiagonalMatrix ex_holds₂ Y.odd _ d e]; exact c⟩
  obtain rfl := (un p W.X Y.odd _ T ρ V r.1 ((W.plc V).1.1 hV).1).1 _ _ sn s2
  refine ⟨?_, fun m zm => ?_⟩
  · have : D * D = -D := by
      simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_neg]
      congr 1; ext j
      rcases (a j).1 with c | c <;> simp [c]
    rw [← mul_assoc, ← mul_assoc, q, mul_assoc _ D D, this, mul_neg, neg_mul]
  obtain ⟨u, c, d⟩ := exists_comp_eq_mulVec_and_eqOn_sub_sum sy y (fun j => (a j).2.1) b zm
  rw [c, Matrix.mulVec_mulVec, q, ← Matrix.mulVec_mulVec]
  have s0 : ∑ j, (u + D *ᵥ u) j • l j ∈ Z.WeightHomSpan₂ (W.De V) O 0 := Submodule.sum_mem _ fun j _ => by
    obtain ⟨e | e, f⟩ := a j <;> rw [e] at f
    · exact Submodule.smul_mem _ _ (Submodule.subset_span f)
    · simp [D, Matrix.mulVec_diagonal, e]
  have s1 : ∑ j, (D *ᵥ u) j • l j ∈ Z.WeightHomSpan₂ (W.De V) O 1 := Submodule.sum_mem _ fun j _ => by
    obtain ⟨e | e, f⟩ := a j <;> rw [e] at f
    · simp [D, Matrix.mulVec_diagonal, e]
    · exact Submodule.smul_mem _ _ (Submodule.subset_span f)
  have s3 : m + ∑ j, (D *ᵥ u) j • l j ∈ Z.WeightHomSpan₂ (W.De V) O 0 := by
    convert add_mem (w2 0 _ d) s0 using 1
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel
  constructor
  · intro f
    rw [← sum_smul_comp_eq_mulVec b]
    ext i
    exact w1 _ ⟨(Submodule.add_mem_iff_right _ f).1 s3, s1⟩ (xO _)
  · intro f
    have := congrArg (P⁻¹.1 *ᵥ ·) f
    simp only [Matrix.mulVec_zero] at this
    rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] at this
    simpa [this] using s3
end ProPGrothendieck.SurfaceActionWeightCriterion
