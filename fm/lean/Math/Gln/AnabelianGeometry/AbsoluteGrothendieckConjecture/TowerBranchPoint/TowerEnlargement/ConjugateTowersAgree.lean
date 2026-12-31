import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.TowerEnlargement.ConjugateCuspidalPlace

namespace AbsoluteGrothendieck.W82.En
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.CrossedProductTowers.E3 AbsoluteGrothendieck.TowerFormsPoints
  AbsoluteGrothendieck.TowerFormsPoints.KY Filter Topology
set_option autoImplicit false
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}

theorem semidirect_conj_inl_apply (a v : X.F) : kernelConj₂ (SemidirectProduct.inl a : ArithSemidirectProduct₂ A) v = a * v * a⁻¹ := by
  apply e3_inl_inj (A := A)
  rw [inl_kernelConj]; simp

theorem galoisComponent_inl_eq_one (a : X.F) : galoisComponent₂ (SemidirectProduct.inl a : ArithSemidirectProduct₂ A) = 1 := by
  simp [galoisComponent₂]

theorem good_inl_inv_of_conjugateTower (H : towerEnlargementHypotheses X A) {T T' : Pre A} {f : X.F} {φ : T.KK ≃+* T'.KK} (hc : IsConjugateTower₂ T T' f φ)
    (θ : T.KK →+* T'.KK) (hθs : ∀ s : Qb p, θ (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T'.KK s)
    (hθ : ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → ∀ u ∈ WeightOneHomomorphisms A V, ∀ u' ∈ WeightOneHomomorphisms A V,
      θ (formRatio₂ T.toPre0 V u u') = formRatio₂ T'.toPre0 V u u') :
    e3_Good T.toPre0 (SemidirectProduct.inl f⁻¹) (φ.symm.toRingHom.comp θ) := by
  have key : ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → ∀ u ∈ WeightOneHomomorphisms A V,
      formOfWeightFunction₂ T'.toPre0 V u = φ (formOfWeightFunction₂ T.toPre0 (conjugateSubgroup₄ (SemidirectProduct.inl f⁻¹ : ArithSemidirectProduct₂ A) V)
        (e3_tr (SemidirectProduct.inl f⁻¹ : ArithSemidirectProduct₂ A) u)) := by
    intro V hV u hu
    obtain ⟨hV0, hw0⟩ := isOpen_conj_and_conj_form_mem H.conj T (SemidirectProduct.inl f⁻¹ : ArithSemidirectProduct₂ A) hV hu
    have hcond : ∀ v, (f * v * f⁻¹ ∈ V ↔ v ∈ conjugateSubgroup₄ (SemidirectProduct.inl f⁻¹ : ArithSemidirectProduct₂ A) V) ∧
        u (f * v * f⁻¹) = e3_tr (SemidirectProduct.inl f⁻¹ : ArithSemidirectProduct₂ A) u v := fun v => by
      rw [mem_conjugateSubgroup_iff₅, e3_tr, ← map_inv, inv_inv, semidirect_conj_inl_apply, galoisComponent_inl_eq_one]
      simp [chi]
      exact (one_smul (padicAbsGaloisGroup p) _).symm
    have t := hc.2.2.2.2 _ V _ u hV0 hcond
    exact formOfWeightFunction_eq_of_om H.gal H.om T' hV hu ((t.2.2 _).2 (om_formOfWeightFunction H.gal H.om T hV0 hw0))
  refine ⟨fun s => ?_, fun V hV u hu u' hu' => ?_⟩
  · simp only [RingHom.comp_apply, hθs, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    rw [RingEquiv.symm_apply_eq, galoisComponent_inl_eq_one]
    exact (hc.1 s).symm
  · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    rw [hθ V hV u hu u' hu', formRatio₂, key V hV u hu, key V hV u' hu', ← map_div₀, RingEquiv.symm_apply_apply]
    rfl

theorem embeddings_agree_on_curveField (H : towerEnlargementHypotheses X A) {T T' : Pre A} {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
    (θ : T.KK →+* T'.KK) (hθs : ∀ s : Qb p, θ (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T'.KK s)
    (hθ : ∀ u ∈ WeightOneHomomorphisms A V, ∀ u' ∈ WeightOneHomomorphisms A V, θ (formRatio₂ T.toPre0 V u u') = formRatio₂ T'.toPre0 V u u')
    {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC) (io' : T'.KK →+* G.CC) (hio : IsEmbeddingOverAlgClosure₃ T.toPre0 G io)
    (hio' : IsEmbeddingOverAlgClosure₃ T'.toPre0 G io') (α β : G.CC) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hpr : ∀ (w : X.F → ℂ_[p]) (g : T.KK) (g' : T'.KK), w ∈ WeightOneHomomorphisms A V → T.IsFormOfHomomorphism V w g → T'.IsFormOfHomomorphism V w g' →
      io g * α = io' g' * β) : ∀ a ∈ T.CoverFunctionField V, io a = io' (θ a) := by
  have key : ∀ w ∈ WeightOneHomomorphisms A V, io (formOfWeightFunction₂ T.toPre0 V w) = io' (formOfWeightFunction₂ T'.toPre0 V w) * (β / α) := fun w hw => by
    rw [← mul_div_assoc, eq_div_iff hα]
    exact hpr w _ _ hw (om_formOfWeightFunction H.gal H.om T hV hw) (om_formOfWeightFunction H.gal H.om T' hV hw)
  let S : IntermediateField (Qb p) T.KK :=
    (RingHom.eqLocusField io (io'.comp θ)).toIntermediateField fun s => by
      show io _ = io' (θ _)
      rw [hθs, hio s, hio' s]
  have hS : T.CoverFunctionField V ≤ S := by
    rw [KY_eq_adjoin H.gal H.om T hV]
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro z ⟨w, hw, w', hw', rfl⟩
    show io _ = io' (θ _)
    rw [hθ w hw w' hw', formRatio₂, formRatio₂, map_div₀, map_div₀, key w hw, key w' hw',
      mul_div_mul_right _ _ (div_ne_zero hβ hα)]
  intro a ha
  exact hS ha

end
end AbsoluteGrothendieck.W82.En
