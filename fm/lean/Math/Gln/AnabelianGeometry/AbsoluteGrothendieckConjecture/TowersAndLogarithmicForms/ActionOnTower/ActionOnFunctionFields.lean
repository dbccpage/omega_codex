import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ActionOnTower.RatioRelations
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ActionOnTower.GeneratedFieldIsomorphism
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ActionOnTower.Transport

namespace AbsoluteGrothendieck.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}

def e3_Good (T : Pre0 A) (f : ArithSemidirectProduct₂ A) (ψ : T.KK →+* T.KK) : Prop :=
  (∀ s : Qb p, ψ (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T.KK (galoisComponent₂ f s)) ∧
  ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → ∀ w ∈ WeightOneHomomorphisms A V, ∀ w' ∈ WeightOneHomomorphisms A V,
    ψ (formRatio₂ T V w w') = formRatio₂ T (conjugateSubgroup₄ f V) (e3_tr f w) (e3_tr f w')

theorem e3_S_le (hGal : GaloisTheoryStatement p) (hOm : DifferentialOfCharacter p) (T : Pre A) {V : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) :
    e3_S T.toPre0 V ⊆ IntermediateField.adjoin (Qb p) (Set.range (e3_ι T.toPre0 T.toPre0)) := by
  rintro _ ⟨w, hw, w', hw', rfl⟩
  by_cases h : formOfWeightFunction₂ T.toPre0 V w' = 0
  · rw [formRatio₂, h, div_zero]; exact zero_mem _
  · exact IntermediateField.subset_adjoin _ _ ⟨⟨(V, w, w'), hV, hw, hw', h⟩, rfl⟩

theorem e3_top (hGal : GaloisTheoryStatement p) (hOm : DifferentialOfCharacter p) (T : Pre A) (hT : T.Tower) :
    IntermediateField.adjoin (Qb p) (Set.range (e3_ι T.toPre0 T.toPre0)) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  obtain ⟨V, hV, hz⟩ := hT z
  rw [KY_eq_adjoin hGal hOm T hV] at hz
  exact (IntermediateField.adjoin_le_iff.2 (e3_S_le hGal hOm T hV)) hz

theorem e3_theta (hGal : GaloisTheoryStatement p) (hOm : DifferentialOfCharacter p) (T T' : Pre A) (hT : T.Tower)
    (hgood : ∀ N : Subgroup X.F, IsOpen (N : Set X.F) →
      ∃ W : Subgroup X.F, IsOpen (W : Set X.F) ∧ W ≤ N ∧ T.SameQuotientCurve T'.toPre0 W) :
    ∃ θ : T.KK →+* T'.KK, (∀ s : Qb p, θ (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T'.KK s) ∧
      ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → ∀ u ∈ WeightOneHomomorphisms A V, ∀ u' ∈ WeightOneHomomorphisms A V,
        θ (formRatio₂ T.toPre0 V u u') = formRatio₂ T'.toPre0 V u u' := by
  obtain ⟨θ, h1, h2⟩ := e3_gl (K := Qb p) (e3_ι T.toPre0 T.toPre0) (e3_ι T.toPre0 T'.toPre0)
    (fun P => (e3_rel hGal hOm T T' hgood P).1) (fun P => (e3_rel hGal hOm T T' hgood P).2)
    (e3_top hGal hOm T hT)
  refine ⟨θ, h1, fun V hV u hu u' hu' => ?_⟩
  by_cases h : formOfWeightFunction₂ T.toPre0 V u' = 0
  · obtain ⟨W, hW, hWV, hS⟩ := hgood V hV
    have r1 := e3_res hGal hOm T hV hW hWV hu'
    have r2 := e3_res hGal hOm T' hV hW hWV hu'
    have h' : formOfWeightFunction₂ T'.toPre0 V u' = 0 := by
      rw [← r2.2]; exact (e3_zero_iff hGal hOm T T' hW hS r1.1).1 (by rw [r1.2]; exact h)
    rw [formRatio₂, formRatio₂, h, h', div_zero, div_zero, map_zero]
  · exact h2 ⟨(V, u, u'), hV, hu, hu', h⟩

theorem isOpen_conj_and_conj_form_mem (hConj : ConjugationStatement p) (T : Pre A) (f : ArithSemidirectProduct₂ A) {V : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHomomorphisms A V) :
    IsOpen (conjugateSubgroup₄ f V : Set X.F) ∧ e3_tr f w ∈ WeightOneHomomorphisms A (conjugateSubgroup₄ f V) := by
  obtain ⟨T', φ, -, -, -, -, hφOm, -, -⟩ := hConj X A T f
  have h := hφOm V (conjugateSubgroup₄ f V) w (e3_tr f w) hV (fun v v' hv => e3_tr_cond f V w v v' hv)
  exact ⟨h.1, h.2.1.2 hw⟩

theorem e3_ex (hGal : GaloisTheoryStatement p) (hOm : DifferentialOfCharacter p) (hConj : ConjugationStatement p) (T : Pre A) (hT : T.Tower)
    (hB : T.Br) (h82 : BranchedTowersHaveSameCurves A) (f : ArithSemidirectProduct₂ A) : ∃ ψ : T.KK →+* T.KK, e3_Good T.toPre0 f ψ := by
  obtain ⟨T', φ, hφs, -, -, -, hφOm, hT', hB'⟩ := hConj X A T f⁻¹
  obtain ⟨θ, hθs, hθ⟩ := e3_theta hGal hOm T T' hT (h82 T T' hT hB (hT' hT) (hB' hB))
  have key : ∀ {V : Subgroup X.F}, IsOpen (V : Set X.F) → ∀ u ∈ WeightOneHomomorphisms A V,
      formOfWeightFunction₂ T'.toPre0 V u = φ (formOfWeightFunction₂ T.toPre0 (conjugateSubgroup₄ f V) (e3_tr f u)) := by
    intro V hV u hu
    obtain ⟨hV0, hu0⟩ := isOpen_conj_and_conj_form_mem hConj T f hV hu
    have h := hφOm (conjugateSubgroup₄ f V) V (e3_tr f u) u hV0 (fun v v' hv => by
      have k := e3_tr_cond f⁻¹ (conjugateSubgroup₄ f V) (e3_tr f u) v v' hv
      rwa [conjugateSubgroup_inv_conjugateSubgroup₂, e3_tr_inv] at k)
    exact formOfWeightFunction_eq_of_om hGal hOm T' hV hu ((h.2.2 _).2 (om_formOfWeightFunction hGal hOm T hV0 hu0))
  refine ⟨φ.symm.toRingHom.comp θ, fun s => ?_, fun V hV w hw w' hw' => ?_⟩
  · simp only [RingHom.comp_apply, hθs, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    rw [RingEquiv.symm_apply_eq, hφs]
    show _ = algebraMap (Qb p) T'.KK (galoisComponent₂ f⁻¹ (galoisComponent₂ f s))
    rw [galoisComponent_inv₄]
    congr 1
    rw [AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
  · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    rw [hθ V hV w hw w' hw', formRatio₂, key hV w hw, key hV w' hw', ← map_div₀, RingEquiv.symm_apply_apply]
    rfl

end
end AbsoluteGrothendieck.CrossedProductTowers.E3
