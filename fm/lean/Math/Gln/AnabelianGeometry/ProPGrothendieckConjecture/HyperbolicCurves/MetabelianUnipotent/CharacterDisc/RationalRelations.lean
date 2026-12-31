import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.CommutatorTraces
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Genericity.GenericDeterminant
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.FieldMaps.Lemmas.Part05

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles Polynomial
open scoped Matrix
theorem t8_ext {K W Z : Type} [Field K] [CharZero K] [AddCommGroup W] [Module K W] [FiniteDimensional K W] [AddCommGroup Z] [Module K Z] {ι M : W →ₗ[K] Z}
    (i1 : Function.Injective ι) (i2 : Function.Injective M) (ne : ι ≠ M) : ∃ T : W →ₗ[K] W, Function.Injective T ∧ T ≠ .id ∧ ∀ a b, ι a = M b → a = T b := by
  let B := (LinearMap.range ι).comap M
  by_cases h : ∀ a b, ι a = M b → a = b
  · obtain ⟨f, f0, f1⟩ := B.exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 fun e => ne (LinearMap.ext fun b => by
      obtain ⟨a, q⟩ : b ∈ B := e.ge trivial
      rw [← q, h a b q]))
    obtain ⟨v, hv⟩ := LinearMap.surjective f0 1
    refine ⟨.id + f.smulRight v, (injective_iff_map_eq_zero _).2 fun w e => ?_, fun e => ?_, fun a b e => ?_⟩
    · have : f w = 0 := by simpa [hv] using congrArg f e
      simpa [this] using e
    · simpa [hv] using congrArg (fun g : W →ₗ[K] W => f (g v)) e
    · simpa [show f b = 0 from f1 ⟨a, e⟩] using h a b e
  let T₀ : B →ₗ[K] W := (LinearEquiv.ofInjective ι i1).symm.toLinearMap ∘ₗ (M.domRestrict B).codRestrict _ fun b => b.2
  have e : ∀ b : B, ι (T₀ b) = M b := fun b => congrArg Subtype.val ((LinearEquiv.ofInjective ι i1).apply_symm_apply ⟨M b, b.2⟩)
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq (LinearEquiv.ofInjective T₀ fun a b q => Subtype.ext (i2 (by rw [← e, ← e, q])))
  have k : ∀ a b, ι a = M b → a = g b := fun a b q => (i1 (q.trans (e ⟨b, a, q⟩).symm)).trans (hg ⟨b, a, q⟩)
  exact ⟨g, g.injective, fun q => h fun a b o => (k a b o).trans (LinearMap.congr_fun q b), k⟩
variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I] (U : Matrix I I ℂ_[p])
theorem t8_lin (d : U.det ≠ 0) (ne : U ≠ 1) : ∃ α β : (I → ℤ_[p]) →ₗ[ℤ_[p]] I → ℤ_[p], Function.Injective α ∧ Function.Injective β ∧ α ≠ β ∧
    ∀ a b, zC p ∘ a + U *ᵥ (zC p ∘ b) = 0 → α a + β b = 0 := by
  let ι : (I → ℚ_[p]) →ₗ[ℚ_[p]] I → ℂ_[p] := (Algebra.linearMap ℚ_[p] ℂ_[p]).compLeft I
  have i1 : Function.Injective ι := (algebraMap ℚ_[p] ℂ_[p]).injective.comp_left
  obtain ⟨T, t1, t2, t3⟩ := t8_ext (M := U.mulVecLin.restrictScalars ℚ_[p] ∘ₗ ι) i1 ((Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det U).2 d.isUnit)).comp i1) fun e =>
    ne (Matrix.ext fun j i => by
      have : ι (Pi.single i 1) = Pi.single i 1 := funext fun k => by by_cases o : k = i <;> simp [ι, o]
      have q := congrFun (LinearMap.congr_fun e (Pi.single i 1)) j
      simp only [LinearMap.comp_apply, this, LinearMap.restrictScalars_apply, Matrix.mulVecLin_apply, Matrix.mulVec_single_one] at q
      rw [Matrix.one_apply, ← Pi.single_apply, q]; rfl)
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ_[p]) fun k : I × I => T (Pi.single k.2 1) k.1
  choose B hB using hc
  have c0 : (c.1 : ℚ_[p]) ≠ 0 := by simpa using nonZeroDivisors.ne_zero c.2
  let j : (I → ℤ_[p]) →ₗ[ℤ_[p]] I → ℚ_[p] := (Algebra.linearMap ℤ_[p] ℚ_[p]).compLeft I
  have j1 : Function.Injective j := Subtype.val_injective.comp_left
  have js : ∀ i, j (Pi.single i 1) = Pi.single i 1 := fun i => funext fun k => by by_cases o : k = i <;> simp [j, o]
  have k : j ∘ₗ (Matrix.of B.curry).mulVecLin = c.1 • (T.restrictScalars ℤ_[p] ∘ₗ j) := (Pi.basisFun ℤ_[p] I).ext fun i => funext fun m => by
    simp only [Pi.basisFun_apply, LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec_single_one, LinearMap.smul_apply, js, LinearMap.restrictScalars_apply]
    exact hB (m, i)
  replace k : ∀ b, j ((Matrix.of B.curry).mulVecLin b) = (c.1 : ℚ_[p]) • T (j b) := LinearMap.congr_fun k
  have k' : ∀ b, j ((c.1 • LinearMap.id : _ →ₗ[ℤ_[p]] _) b) = (c.1 : ℚ_[p]) • j b := fun b => map_smul j _ _
  refine ⟨c.1 • .id, (Matrix.of B.curry).mulVecLin, fun a b e => j1 (smul_right_injective _ c0 (by simp only [← k', e])), fun a b e => j1 (t1 (smul_right_injective _ c0 (by simp only [← k, e]))),
    fun e => t2 ((Pi.basisFun ℚ_[p] I).ext fun i => smul_right_injective _ c0 (by simp only [Pi.basisFun_apply, ← js, ← k, ← e, k']; rfl)), fun a b e => j1 ?_⟩
  rw [map_add, k, k', ← t3 (-j a) (j b) (by rw [map_neg]; exact neg_eq_of_add_eq_zero_right e), smul_neg, add_neg_cancel, map_zero]
theorem t8_gen : ∃ y : I → ℂ_[p], ∀ a b : I → ℤ_[p], y ⬝ᵥ (zC p ∘ a + U *ᵥ (zC p ∘ b)) = 0 → zC p ∘ a + U *ᵥ (zC p ∘ b) = 0 := by
  classical
  let T := Finset.univ.image fun k : I × I => U k.1 k.2
  obtain ⟨z, hz⟩ := (infinite_algebraic_of_large_degree p T (Fintype.card I)).nonempty
  let e := Fintype.equivFin I
  refine ⟨fun i => (z : ℂ_[p]) ^ (e i).1, fun a b h => ?_⟩
  have m : ∀ i, (zC p ∘ a + U *ᵥ (zC p ∘ b)) i ∈ IntermediateField.adjoin ℚ_[p] (T : Set ℂ_[p]) := fun i => add_mem (IntermediateField.algebraMap_mem _ _)
    (sum_mem fun k _ => mul_mem (IntermediateField.subset_adjoin _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, k)))) (IntermediateField.algebraMap_mem _ _))
  generalize zC p ∘ a + U *ᵥ (zC p ∘ b) = w at h m
  have := mt (fun n => hz (∑ i, monomial (e i).1 ⟨_, m i⟩) n (natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_monomial_le _).trans (e i).2.le)) (not_not.2 (by
    simpa [dotProduct, mul_comm] using h))
  funext i
  have := congrArg (fun P => (coeff P (e i).1).1) (not_not.1 this)
  simpa [coeff_monomial, Fin.val_inj] using this
end ProPGrothendieck.HyperbolicCurves
