import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.GaloisTheory.GaussChainRule
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.ArithmeticForms.GeneratorChange

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.R.TowerGaloisTheory
open AbsoluteGrothendieck.CrossedProductTowers (algClosureRootOfUnity IsPadicPower₃ LogFormPullbackAt)
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Polynomial
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ} (G : GaussField₂ p n)

theorem genOver_gaussField_self₂ : GaussFieldAbelConverse.GenOver G.FF G.FF 0 Polynomial.X := by
  refine ⟨monic_X, fun k => ?_, eval_X, fun q hq _ h0 => ?_, ?_⟩
  · rw [coeff_X]
    split_ifs
    · exact ⟨G.FF.one_mem, by simp⟩
    · exact ⟨G.FF.zero_mem, by simp⟩
  · rw [natDegree_X]
    refine Nat.pos_of_ne_zero fun hd => hq ?_
    rw [eq_C_of_natDegree_eq_zero hd, eval_C] at h0
    rw [eq_C_of_natDegree_eq_zero hd, h0, map_zero]
  · have h1 : (G.FF : Set G.CC) ⊆ Subfield.closure ((G.FF : Set G.CC) ∪ {0}) :=
      Set.subset_union_left.trans Subfield.subset_closure
    refine le_antisymm h1 (Subfield.closure_le.mpr ?_)
    rintro a (ha | rfl)
    · exact ha
    · exact G.FF.zero_mem

theorem exists_genOver_forall_mem₂ (S : Finset G.CC) (hS : ∀ s ∈ S, isAlgebraicOverSubfield G.FF s) :
    ∃ (L : Subfield G.CC) (x : G.CC) (F : Polynomial G.CC), GaussFieldAbelConverse.GenOver G.FF L x F ∧ ∀ s ∈ S, s ∈ L := by
  let E : IntermediateField G.FF G.CC := IntermediateField.adjoin G.FF (S : Set G.CC)
  have : FiniteDimensional G.FF E :=
    IntermediateField.finiteDimensional_adjoin fun s hs => isAlgebraicOverSubfield_iff_isIntegral.mp (hS s hs)
  obtain ⟨α, hα⟩ := Field.exists_primitive_element G.FF E
  have hE : IntermediateField.adjoin G.FF {(α : G.CC)} = E := by
    rw [← IntermediateField.lift_adjoin_simple, hα, IntermediateField.lift_top]
  have hαi : IsIntegral G.FF (α : G.CC) := IntermediateField.isIntegral_iff.mp (IsIntegral.of_finite _ α)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ‖(α : G.CC)‖ hp1
  have hp0 : (p : G.CC) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpF : (p : G.CC) ^ m ∈ G.FF := pow_mem (natCast_mem _ p) m
  have hx : isAlgebraicOverSubfield G.FF ((p : G.CC) ^ m * α) := isAlgebraicOverSubfield_mul (isAlgebraicOverSubfield_of_mem hpF) (isAlgebraicOverSubfield_iff_isIntegral.mpr hαi)
  have h1 : ‖(p : G.CC) ^ m * α‖ ≤ 1 := by
    rw [norm_mul, norm_pow, G.norm_p, inv_pow, inv_mul_le_iff₀ (by positivity), mul_one]
    exact hm.le
  refine ⟨_, _, _, GaussFieldAbelConverse.KummerKrasner.genOver_FF0_FF (GaussFieldAbelConverse.ArithmeticForms₂.settingWithGenerator (G.ext (genOver_gaussField_self₂ G)) G.FF.zero_mem _ hx h1), fun s hs => ?_⟩
  show s ∈ Subfield.closure ((G.FF : Set G.CC) ∪ {(p : G.CC) ^ m * α})
  rw [← GaussFieldAbelConverse.KummerKrasner.adjoin_simple_toSubfield_eq_closure, IntermediateField.mem_toSubfield]
  have hle : E ≤ IntermediateField.adjoin G.FF {(p : G.CC) ^ m * α} := by
    refine hE.symm.le.trans (IntermediateField.adjoin_simple_le_iff.mpr ?_)
    have h2 := mul_mem ((IntermediateField.adjoin G.FF {(p : G.CC) ^ m * α}).algebraMap_mem ⟨_, inv_mem hpF⟩)
      (IntermediateField.mem_adjoin_simple_self G.FF ((p : G.CC) ^ m * α))
    have h3 : algebraMap G.FF G.CC ⟨_, inv_mem hpF⟩ * ((p : G.CC) ^ m * α) = α :=
      inv_mul_cancel_left₀ (pow_ne_zero m hp0) _
    rwa [h3] at h2
  exact hle (IntermediateField.subset_adjoin _ _ hs)

theorem theta_not_mem_constants₂ (j : Fin n) : G.θ j ∉ G.C' := by
  classical
  intro h
  have h1 := G.gauss (MvPolynomial.X j - MvPolynomial.C ⟨_, h⟩)
  rw [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X, MvPolynomial.eval₂_C] at h1
  have hc : (MvPolynomial.X j - MvPolynomial.C ⟨_, h⟩ : MvPolynomial (Fin n) G.C').coeff (Finsupp.single j 1) = 1 := by
    have hX : (MvPolynomial.X j : MvPolynomial (Fin n) G.C').coeff (Finsupp.single j 1) = 1 := by simp
    rw [CompatibilityTheory.MvPolynomial.coeff_sub, hX, CompatibilityTheory.MvPolynomial.coeff_C, if_neg, sub_zero]
    exact fun e => one_ne_zero (Finsupp.single_eq_zero.mp e.symm)
  have hs : Finsupp.single j 1 ∈ (MvPolynomial.X j - MvPolynomial.C ⟨_, h⟩ : MvPolynomial (Fin n) G.C').support := by
    rw [CompatibilityTheory.MvPolynomial.mem_support_iff, hc]; exact one_ne_zero
  have h2 := Finset.le_sup (f := fun m => ‖(((MvPolynomial.X j - MvPolynomial.C ⟨_, h⟩ :
    MvPolynomial (Fin n) G.C').coeff m : G.C') : G.CC)‖₊) hs
  have h3 : (0 : ℝ) = _ := (by simp : (0 : ℝ) = _).trans h1
  unfold mvPolynomialGaussNorm at h3
  have h4 := NNReal.coe_le_coe.mpr h2
  rw [← h3] at h4
  simp only [hc] at h4
  norm_num at h4

theorem exists_ratFunc_hom_of_not_mem_constants {t : G.CC} (ht : t ∉ G.C') : ∃ j : RatFunc ℂ_[p] →+* G.CC,
    (∀ c, j (algebraMap ℂ_[p] (RatFunc ℂ_[p]) c) = G.io c) ∧ j RatFunc.X = t := by
  have hinj : Function.Injective (eval₂RingHom G.io t) := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    by_contra h0
    have h1 : (q.map G.io).IsRoot t := by rw [IsRoot, eval_map]; exact hq
    obtain ⟨a, ha⟩ := (IsAlgClosed.splits q).mem_range_of_isRoot h0 h1
    exact ht ((G.memIffMemRangeEmbedding t).mpr ⟨a, ha⟩)
  refine ⟨IsFractionRing.lift hinj, fun c => ?_, ?_⟩
  · rw [IsScalarTower.algebraMap_apply ℂ_[p] ℂ_[p][X] (RatFunc ℂ_[p]), IsFractionRing.lift_algebraMap]
    simp
  · rw [← RatFunc.algebraMap_X, IsFractionRing.lift_algebraMap]
    simp

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.R.TowerGaloisTheory
