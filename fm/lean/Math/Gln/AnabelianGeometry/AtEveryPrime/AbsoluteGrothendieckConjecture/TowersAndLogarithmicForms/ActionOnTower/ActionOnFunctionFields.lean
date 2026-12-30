import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ActionOnTower.ActionOnFunctionFields
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ActionOnTower.RatioRelations
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ActionOnTower.Transport
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.LogarithmicFormStatements

namespace AbsoluteGrothendieck.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

def e3_Good_atEveryPrime (T : Pre0AtEveryPrime A) (f : ArithSemidirectProduct₂AtEveryPrime A) (ψ : T.KK →+* T.KK) : Prop :=
  (∀ s : Qb p, ψ (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T.KK (galoisComponent₂AtEveryPrime f s)) ∧
  ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → ∀ w ∈ WeightOneHomomorphismsAtEveryPrime A V, ∀ w' ∈ WeightOneHomomorphismsAtEveryPrime A V,
    ψ (formRatio₂AtEveryPrime T V w w') = formRatio₂AtEveryPrime T (conjugateSubgroup₄AtEveryPrime f V) (e3_tr_atEveryPrime f w) (e3_tr_atEveryPrime f w')

theorem e3_S_le_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (hOm : DifferentialOfCharacterAtEveryPrime p) (T : PreAtEveryPrime A) {V : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) :
    e3_S_atEveryPrime T.toPre0AtEveryPrime V ⊆ IntermediateField.adjoin (Qb p) (Set.range (e3_ι_atEveryPrime T.toPre0AtEveryPrime T.toPre0AtEveryPrime)) := by
  rintro _ ⟨w, hw, w', hw', rfl⟩
  by_cases h : formOfWeightFunction₂AtEveryPrime T.toPre0AtEveryPrime V w' = 0
  · rw [formRatio₂AtEveryPrime, h, div_zero]; exact zero_mem _
  · exact IntermediateField.subset_adjoin _ _ ⟨⟨(V, w, w'), hV, hw, hw', h⟩, rfl⟩

theorem e3_top_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (hOm : DifferentialOfCharacterAtEveryPrime p) (T : PreAtEveryPrime A) (hT : T.Tower) :
    IntermediateField.adjoin (Qb p) (Set.range (e3_ι_atEveryPrime T.toPre0AtEveryPrime T.toPre0AtEveryPrime)) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  obtain ⟨V, hV, hz⟩ := hT z
  rw [KY_eq_adjoin_atEveryPrime hGal hOm T hV] at hz
  exact (IntermediateField.adjoin_le_iff.2 (e3_S_le_atEveryPrime hGal hOm T hV)) hz

theorem e3_theta_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (hOm : DifferentialOfCharacterAtEveryPrime p) (T T' : PreAtEveryPrime A) (hT : T.Tower)
    (hgood : ∀ N : Subgroup X.F, IsOpen (N : Set X.F) →
      ∃ W : Subgroup X.F, IsOpen (W : Set X.F) ∧ W ≤ N ∧ T.SameQuotientCurve T'.toPre0AtEveryPrime W) :
    ∃ θ : T.KK →+* T'.KK, (∀ s : Qb p, θ (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T'.KK s) ∧
      ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → ∀ u ∈ WeightOneHomomorphismsAtEveryPrime A V, ∀ u' ∈ WeightOneHomomorphismsAtEveryPrime A V,
        θ (formRatio₂AtEveryPrime T.toPre0AtEveryPrime V u u') = formRatio₂AtEveryPrime T'.toPre0AtEveryPrime V u u' := by
  obtain ⟨θ, h1, h2⟩ := e3_gl (K := Qb p) (e3_ι_atEveryPrime T.toPre0AtEveryPrime T.toPre0AtEveryPrime) (e3_ι_atEveryPrime T.toPre0AtEveryPrime T'.toPre0AtEveryPrime)
    (fun P => (e3_rel_atEveryPrime hGal hOm T T' hgood P).1) (fun P => (e3_rel_atEveryPrime hGal hOm T T' hgood P).2)
    (e3_top_atEveryPrime hGal hOm T hT)
  refine ⟨θ, h1, fun V hV u hu u' hu' => ?_⟩
  by_cases h : formOfWeightFunction₂AtEveryPrime T.toPre0AtEveryPrime V u' = 0
  · obtain ⟨W, hW, hWV, hS⟩ := hgood V hV
    have r1 := e3_res_atEveryPrime hGal hOm T hV hW hWV hu'
    have r2 := e3_res_atEveryPrime hGal hOm T' hV hW hWV hu'
    have h' : formOfWeightFunction₂AtEveryPrime T'.toPre0AtEveryPrime V u' = 0 := by
      rw [← r2.2]; exact (e3_zero_iff_atEveryPrime hGal hOm T T' hW hS r1.1).1 (by rw [r1.2]; exact h)
    rw [formRatio₂AtEveryPrime, formRatio₂AtEveryPrime, h, h', div_zero, div_zero, map_zero]
  · exact h2 ⟨(V, u, u'), hV, hu, hu', h⟩

theorem isOpen_conj_and_conj_form_mem_atEveryPrime (hConj : ConjugationStatementAtEveryPrime p) (T : PreAtEveryPrime A) (f : ArithSemidirectProduct₂AtEveryPrime A) {V : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHomomorphismsAtEveryPrime A V) :
    IsOpen (conjugateSubgroup₄AtEveryPrime f V : Set X.F) ∧ e3_tr_atEveryPrime f w ∈ WeightOneHomomorphismsAtEveryPrime A (conjugateSubgroup₄AtEveryPrime f V) := by
  obtain ⟨T', φ, -, -, -, -, hφOm, -, -⟩ := hConj X A T f
  have h := hφOm V (conjugateSubgroup₄AtEveryPrime f V) w (e3_tr_atEveryPrime f w) hV (fun v v' hv => e3_tr_cond_atEveryPrime f V w v v' hv)
  exact ⟨h.1, h.2.1.2 hw⟩

theorem e3_ex_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (hOm : DifferentialOfCharacterAtEveryPrime p) (hConj : ConjugationStatementAtEveryPrime p) (T : PreAtEveryPrime A) (hT : T.Tower)
    (hB : T.Br) (h82 : BranchedTowersHaveSameCurvesAtEveryPrime A) (f : ArithSemidirectProduct₂AtEveryPrime A) : ∃ ψ : T.KK →+* T.KK, e3_Good_atEveryPrime T.toPre0AtEveryPrime f ψ := by
  obtain ⟨T', φ, hφs, -, -, -, hφOm, hT', hB'⟩ := hConj X A T f⁻¹
  obtain ⟨θ, hθs, hθ⟩ := e3_theta_atEveryPrime hGal hOm T T' hT (h82 T T' hT hB (hT' hT) (hB' hB))
  have key : ∀ {V : Subgroup X.F}, IsOpen (V : Set X.F) → ∀ u ∈ WeightOneHomomorphismsAtEveryPrime A V,
      formOfWeightFunction₂AtEveryPrime T'.toPre0AtEveryPrime V u = φ (formOfWeightFunction₂AtEveryPrime T.toPre0AtEveryPrime (conjugateSubgroup₄AtEveryPrime f V) (e3_tr_atEveryPrime f u)) := by
    intro V hV u hu
    obtain ⟨hV0, hu0⟩ := isOpen_conj_and_conj_form_mem_atEveryPrime hConj T f hV hu
    have h := hφOm (conjugateSubgroup₄AtEveryPrime f V) V (e3_tr_atEveryPrime f u) u hV0 (fun v v' hv => by
      have k := e3_tr_cond_atEveryPrime f⁻¹ (conjugateSubgroup₄AtEveryPrime f V) (e3_tr_atEveryPrime f u) v v' hv
      rwa [conjugateSubgroup_inv_conjugateSubgroup₂_atEveryPrime, e3_tr_inv_atEveryPrime] at k)
    exact formOfWeightFunction_eq_of_om_atEveryPrime hGal hOm T' hV hu ((h.2.2 _).2 (om_formOfWeightFunction_atEveryPrime hGal hOm T hV0 hu0))
  refine ⟨φ.symm.toRingHom.comp θ, fun s => ?_, fun V hV w hw w' hw' => ?_⟩
  · simp only [RingHom.comp_apply, hθs, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    rw [RingEquiv.symm_apply_eq, hφs]
    show _ = algebraMap (Qb p) T'.KK (galoisComponent₂AtEveryPrime f⁻¹ (galoisComponent₂AtEveryPrime f s))
    rw [galoisComponent_inv₄_atEveryPrime]
    congr 1
    rw [AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
  · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    rw [hθ V hV w hw w' hw', formRatio₂AtEveryPrime, key hV w hw, key hV w' hw', ← map_div₀, RingEquiv.symm_apply_apply]
    rfl

end

end AbsoluteGrothendieck.CrossedProductTowers.E3
