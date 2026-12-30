import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CoordinateOnTheLine.FiniteDimension

namespace AbsoluteGrothendieck.CrossedProductTowers.CoordinateOnTheLine
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CrossedProductTowers.LN AbsoluteGrothendieck.CrossedProductTowers.GA AbsoluteGrothendieck.CrossedProductTowers.E3
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}

section
variable (hG : GaloisTheoryStatement p) (hO : DifferentialOfCharacter p) (T : Pre A) [FiniteDimensional (RatFunc (Qb p)) (T.M ⊤)]
  (hF : T.Full)

include hO in
theorem resF_cuspBasePlace_eq_mul_apply_cusp {la : ℤ_[p]} (hla : ∀ c, IsPadicPower₃ p (X.x c) la (canonicalCuspGenerator hG T.toPre0 hF c)) {w : X.F → ℂ_[p]}
    (hw : w ∈ WeightOneHomomorphisms A ⊤) (g : T.M ⊤) (hg : T.IsFormOfHomomorphism ⊤ w g) (c : Fin X.n) :
    algebraMap (Qb p) ℂ_[p] (placeResidue (cuspBasePlace T.toPre0 hF c) g) = GaussFieldAbelConverse.zc p la * w (X.x c) := by
  obtain ⟨g1, h1, hres⟩ := (((hO X A T ⊤ isOpen_coe_top_subgroup).1 w hw).2 _ hg).2.1
  have he : g1 = g := Subtype.ext h1
  subst he
  rw [(hres (cuspBasePlace T.toPre0 hF c) (cuspGroupPlace T.toPre0 hF c) (canonicalCuspGenerator hG T.toPre0 hF c) rfl (canonicalCuspGenerator_gen hG T.toPre0 hF c)).2]
  obtain ⟨e, he, he1, hel⟩ := hla c
  have hwa : ∀ a b, w (a * b) = w a + w b := fun a b => hw.2.1 a (Subgroup.mem_top a) b (Subgroup.mem_top b)
  have hwc : Continuous w := by
    have := hw.1
    rw [Subgroup.coe_top] at this
    exact continuousOn_univ.1 this
  have := padicInt_additive_apply_eq_mul_apply_one (GaussFieldAbelConverse.zc p) continuous_zc_lineCoordinate (fun u => w (e (Multiplicative.ofAdd u)))
    (hwc.comp (he.comp continuous_ofAdd)) (fun a b => by simp only [ofAdd_add, map_mul, hwa]) la
  simp only [he1, hel] at this
  exact this

theorem exists_mem_WK_cusp_value_single_sub_single (hC : Cus_Cut p) (c c0 : Fin X.n) : ∃ w ∈ WeightOneHomomorphisms A ⊤,
    ∀ c', w (X.x c') = GaussFieldAbelConverse.zc p ((Pi.single c (1 : ℤ_[p]) - Pi.single c0 1 : Fin X.n → ℤ_[p]) c') :=
  (exists_hom_and_form_with_cusp_values hC _ (sum_single_sub_single_eq_zero c c0)).2

def twoCuspResidueForm (hC : Cus_Cut p) (c0 : Fin X.n) (c : Fin X.n) : T.M ⊤ :=
  ⟨formOfWeightFunction₂ T.toPre0 ⊤ (exists_mem_WK_cusp_value_single_sub_single (A := A) hC c c0).choose,
    mem_fixedField_top_of_mem_frm hO T ⟨_, (exists_mem_WK_cusp_value_single_sub_single hC c c0).choose_spec.1,
      om_formOfWeightFunction hG hO T isOpen_coe_top_subgroup (exists_mem_WK_cusp_value_single_sub_single hC c c0).choose_spec.1⟩⟩

theorem om_top_lineCoord_wc (hC : Cus_Cut p) (c0 c : Fin X.n) :
    T.IsFormOfHomomorphism ⊤ (exists_mem_WK_cusp_value_single_sub_single (A := A) hC c c0).choose (twoCuspResidueForm hG hO T hC c0 c) :=
  om_formOfWeightFunction hG hO T isOpen_coe_top_subgroup (exists_mem_WK_cusp_value_single_sub_single hC c c0).choose_spec.1

theorem twoCuspResidueForm_mem (hC : Cus_Cut p) (c0 c : Fin X.n) : twoCuspResidueForm hG hO T hC c0 c ∈ weightOneFormSubspace hO T :=
  ⟨_, (exists_mem_WK_cusp_value_single_sub_single hC c c0).choose_spec.1, om_top_lineCoord_wc hG hO T hC c0 c⟩

theorem coeff_eq_zero_of_sum_smul_eq_zero_of_apply_ite {M : Type} [AddCommGroup M] [Module (Qb p) M] {ι : Type} [Fintype ι] [DecidableEq ι]
    (φ : M →ₗ[Qb p] ℂ_[p]) (G : ι → M) (a : ι → Qb p) (c : ι) {z : ℂ_[p]}
    (hφ : ∀ i, φ (G i) = if i = c then z else 0) (hz : z ≠ 0) (h : ∑ i, a i • G i = 0) : a c = 0 := by
  have h2 := congrArg φ h
  rw [map_sum, map_zero] at h2
  simp only [LinearMap.map_smul, hφ, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h2
  rw [Algebra.smul_def] at h2
  have := (mul_eq_zero.1 h2).resolve_right hz
  exact (map_eq_zero_iff _ (algebraMap (Qb p) ℂ_[p]).injective).1 this

theorem linearMap_comp_residueLinearForm_apply {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M] (b : Place (Qb p) M) (z : M) :
    ((Algebra.linearMap (Qb p) ℂ_[p]).comp (residueLinearForm b)) z = algebraMap (Qb p) ℂ_[p] (placeResidue b z) := rfl

theorem residue_twoCuspResidueForm_eq (hC : Cus_Cut p) (la : ℤ_[p]ˣ) (hla : ∀ c, IsPadicPower₃ p (X.x c) la (canonicalCuspGenerator hG T.toPre0 hF c))
    (c0 i c : Fin X.n) : algebraMap (Qb p) ℂ_[p] (placeResidue (cuspBasePlace T.toPre0 hF c) (twoCuspResidueForm hG hO T hC c0 i)) =
      GaussFieldAbelConverse.zc p la * GaussFieldAbelConverse.zc p ((Pi.single i (1 : ℤ_[p]) - Pi.single c0 1 : Fin X.n → ℤ_[p]) c) := by
  have h := resF_cuspBasePlace_eq_mul_apply_cusp hG hO T hF hla (exists_mem_WK_cusp_value_single_sub_single hC i c0).choose_spec.1 (twoCuspResidueForm hG hO T hC c0 i) (om_top_lineCoord_wc hG hO T hC c0 i) c
  rw [h, (exists_mem_WK_cusp_value_single_sub_single hC i c0).choose_spec.2 c]

theorem linearIndependent_twoCuspResidueForm (hC : Cus_Cut p) (la : ℤ_[p]ˣ) (hla : ∀ c, IsPadicPower₃ p (X.x c) la (canonicalCuspGenerator hG T.toPre0 hF c))
    (c0 : Fin X.n) :
    LinearIndependent (Qb p) (fun c : {c // c ≠ c0} => (⟨twoCuspResidueForm hG hO T hC c0 c, twoCuspResidueForm_mem hG hO T hC c0 c⟩ : weightOneFormSubspace hO T)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha c
  have h1 : ∑ i, a i • twoCuspResidueForm hG hO T hC c0 i = 0 := by
    have := congrArg (fun z : weightOneFormSubspace hO T => (z : T.M ⊤)) ha
    simpa using this
  have hz : GaussFieldAbelConverse.zc p (la : ℤ_[p]) ≠ 0 := by
    intro h
    have := GaussFieldAbelConverse.GaloisRestriction.norm_zc₂ (la : ℤ_[p])
    rw [h, norm_zero, PadicInt.isUnit_iff.1 la.isUnit] at this
    exact zero_ne_one this
  refine coeff_eq_zero_of_sum_smul_eq_zero_of_apply_ite ((Algebra.linearMap (Qb p) ℂ_[p]).comp (residueLinearForm (cuspBasePlace T.toPre0 hF c)))
    (fun i : {c // c ≠ c0} => twoCuspResidueForm hG hO T hC c0 i) a c (fun i => ?_) hz h1
  have h3 := residue_twoCuspResidueForm_eq hG hO T hF hC la hla c0 i c
  rw [linearMap_comp_residueLinearForm_apply, h3]
  have hc0 : (c : Fin X.n) ≠ c0 := c.2
  by_cases hic : i = c
  · subst hic
    rw [if_pos rfl, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hc0, sub_zero, map_one, mul_one]
  · have hic' : (c : Fin X.n) ≠ i := fun h => hic (Subtype.ext h.symm)
    rw [if_neg hic, Pi.sub_apply, Pi.single_eq_of_ne hic', Pi.single_eq_of_ne hc0, sub_zero, map_zero, mul_zero]

theorem sub_one_le_finrank_weightOneFormSubspace (hC : Cus_Cut p) (la : ℤ_[p]ˣ) (hla : ∀ c, IsPadicPower₃ p (X.x c) la (canonicalCuspGenerator hG T.toPre0 hF c))
    (c0 : Fin X.n) [FiniteDimensional (Qb p) (weightOneFormSubspace hO T)] :
    X.n - 1 ≤ Module.finrank (Qb p) (weightOneFormSubspace hO T) := by
  have := (linearIndependent_twoCuspResidueForm hG hO T hF hC la hla c0).fintype_card_le_finrank
  simpa [Fintype.card_subtype_compl] using this

end
end
end AbsoluteGrothendieck.CrossedProductTowers.CoordinateOnTheLine
