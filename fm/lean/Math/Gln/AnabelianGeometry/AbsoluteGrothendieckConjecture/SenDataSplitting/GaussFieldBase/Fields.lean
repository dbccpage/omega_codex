import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFieldBase.FixedFields
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFieldBase.FiniteExtensionAutomorphisms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFieldBase.Variables

namespace AbsoluteGrothendieck.W71.GaussFieldBase

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0

noncomputable section

variable {p : ℕ} [Fact p.Prime] {g : ℕ} (G : GaussField₂ p g) {d : ℕ} (ι : Fin (d + 1) ↪ Fin g)
  (hg : d + 1 ≤ g) (K : IntermediateField (completedMaxUnramified p) ℂ_[p]) [FiniteDimensional (completedMaxUnramified p) K]
  (hU : IsOpen (AbsoluteGrothendieck.SenSplittingMarkedGroup.Base.inertiaFixingSubgroup K : Set (padicInertiaSubgroup p)))

abbrev gaussFixedSubfield : Subfield G.CC := (gaussArithmeticForm G (AbsoluteGrothendieck.SenSplittingMarkedGroup.Base.inertiaFixingSubgroup K) hU).H

abbrev gaussBaseVariable : Fin (d + (g - d)) → G.CC := gaussVariableRatio G (gaussVariableOrder ι hg) (denominatorIndex hg) ratioIndexSet

theorem exists_norm_sub_lt_of_mem_topologicalClosure {T : Subfield G.CC} {x : G.CC} (hx : x ∈ T.topologicalClosure)
    (ε : ℝ) (hε : 0 < ε) : ∃ z ∈ T, ‖x - z‖ < ε := by
  obtain ⟨z, hz, hxz⟩ := Metric.mem_closure_iff.1 hx ε hε
  exact ⟨z, hz, by rw [← dist_eq_norm]; exact hxz⟩

theorem fixedClosureField_le_FF : gaussFixedSubfield G K hU ≤ G.FF := fun x hx => by
  have h := (gaussArithmeticForm G (AbsoluteGrothendieck.SenSplittingMarkedGroup.Base.inertiaFixingSubgroup K) hU).H_le hx
  have e : (gaussFieldSettingZero G).FF = G.FF := by
    show Subfield.closure ((G.FF : Set G.CC) ∪ {0}) = G.FF
    rw [Set.union_eq_left.2 (Set.singleton_subset_iff.2 (zero_mem G.FF)), Subfield.closure_eq]
  rw [e] at h
  exact h

theorem K2_le_Hf : gaussFieldBaseDef1 G K ≤ gaussFixedSubfield G K hU := by
  rintro _ ⟨k, hk, rfl⟩
  exact io_mem_arithmeticForm_H_of_mem_fixSet G _ hU k fun u hu => (AbsoluteGrothendieck.SenSplittingMarkedGroup.Base.mem_fixH K u).1 hu k hk

theorem gaussBaseVariable_mem (T : Subfield G.CC) (hT : ∀ k, G.θ k ∈ T) (i : Fin (d + (g - d))) :
    gaussBaseVariable G ι hg i ∈ T := by
  unfold gaussBaseVariable gaussVariableRatio
  refine mul_mem (hT _) ?_
  split_ifs
  · exact inv_mem (hT _)
  · exact one_mem _

theorem theta_mem_closure_gaussBaseVariable (k : Fin g) : G.θ k ∈ Subfield.closure (Set.range (gaussBaseVariable G ι hg)) := by
  have hd := d0_notin (d := d) hg
  have h0 : gaussBaseVariable G ι hg (denominatorIndex hg) = G.θ (gaussVariableOrder ι hg (denominatorIndex hg)) := by
    simp only [gaussBaseVariable, gaussVariableRatio, if_neg hd, mul_one]
  obtain ⟨m, rfl⟩ := (gaussVariableOrder ι hg).surjective k
  by_cases hm : m ∈ (ratioIndexSet : Finset (Fin (d + (g - d))))
  · have e1 : G.θ (gaussVariableOrder ι hg m) = gaussBaseVariable G ι hg m * gaussBaseVariable G ι hg (denominatorIndex hg) := by
      rw [h0]
      simp only [gaussBaseVariable, gaussVariableRatio, if_pos hm]
      rw [mul_assoc, inv_mul_cancel₀ (gaussVariable_ne_zero₃ G _), mul_one]
    rw [e1]
    exact mul_mem (Subfield.subset_closure ⟨m, rfl⟩) (Subfield.subset_closure ⟨_, rfl⟩)
  · have e1 : G.θ (gaussVariableOrder ι hg m) = gaussBaseVariable G ι hg m := by
      simp only [gaussBaseVariable, gaussVariableRatio, if_neg hm, mul_one]
    rw [e1]
    exact Subfield.subset_closure ⟨m, rfl⟩

theorem FF_le_of_isClosed_of_y_mem (T : Subfield G.CC) (hT : IsClosed (T : Set G.CC)) (hC : G.C' ≤ T)
    (hy : ∀ i, gaussBaseVariable G ι hg i ∈ T) : G.FF ≤ T := by
  intro x hx
  change x ∈ (G.FF : Set G.CC) at hx
  rw [G.FF_eq] at hx
  refine closure_minimal (Subfield.closure_le.2 ?_) hT hx
  rintro _ (h | ⟨k, rfl⟩)
  · exact hC h
  · exact (Subfield.closure_le.2 (by rintro _ ⟨i, rfl⟩; exact hy i) : _ ≤ T) (theta_mem_closure_gaussBaseVariable G ι hg k)

def gaussBaseVariableField : Subfield G.CC :=
  (Subfield.closure ((gaussFieldBaseDef1 G K : Set G.CC) ∪ Set.range (gaussBaseVariable G ι hg))).topologicalClosure

theorem Ph_le_fixedClosureField_of_isClosed (hHc : IsClosed (gaussFixedSubfield G K hU : Set G.CC)) : gaussBaseVariableField G ι hg K ≤ gaussFixedSubfield G K hU := by
  refine Subfield.topologicalClosure_minimal _ (Subfield.closure_le.2 ?_) hHc
  rintro _ (h | ⟨i, rfl⟩)
  · exact K2_le_Hf G K hU h
  · exact gaussBaseVariable_mem G ι hg _ (fun k => gaussVariable_mem_gaussArithmeticForm G _ hU k) i

theorem isAlgebraic_io_of_isAlgebraic_completedMaxUnramified {y : ℂ_[p]} (hy : IsAlgebraic (completedMaxUnramified p) y) : IsAlgebraic (gaussFieldBaseDef1 G K) (G.io y) := by
  obtain ⟨q, hq0, hq⟩ := hy
  let φ : completedMaxUnramified p →+* gaussFieldBaseDef1 G K :=
    (G.io.comp (completedMaxUnramified p).subtype).codRestrict _
      (fun k => gaussFieldBase_lemma7 G K k (AbsoluteGrothendieck.SenSplittingMarkedGroup.Base.mem_intermediateField_of_mem_completedMaxUnramified K k.2))
  have hφ : Function.Injective φ := fun a b h => Subtype.ext (gaussFieldBase_lemma6 G (congrArg Subtype.val h))
  refine ⟨q.map φ, (Polynomial.map_ne_zero_iff hφ).2 hq0, ?_⟩
  have hc : (algebraMap (gaussFieldBaseDef1 G K) G.CC).comp φ = G.io.comp (algebraMap (completedMaxUnramified p) ℂ_[p]) := by
    ext c; rfl
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hc, ← Polynomial.hom_eval₂,
    ← Polynomial.aeval_def, hq, map_zero]

theorem exists_isAlgebraic_norm_sub_lt₂ : ∀ x ∈ G.C', ∀ ε : ℝ, 0 < ε →
    ∃ y : G.CC, IsAlgebraic (gaussFieldBaseDef1 G K) y ∧ ‖x - y‖ < ε := by
  intro x hx ε hε
  obtain ⟨z, rfl⟩ := (G.memIffMemRangeEmbedding x).1 hx
  obtain ⟨y, hy, hzy⟩ := completedMaxUnramified_dense z ε hε
  exact ⟨G.io y, isAlgebraic_io_of_isAlgebraic_completedMaxUnramified G K hy, by rw [← map_sub, G.io_norm]; exact hzy⟩

end

end AbsoluteGrothendieck.W71.GaussFieldBase
