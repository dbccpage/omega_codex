import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.TowerEnlargement.ConjugateTowersAgree
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.TowerEnlargement.EnlargedGroup


namespace AbsoluteGrothendieck.W82.En
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.CrossedProductTowers.E3 AbsoluteGrothendieck.TowerFormsPoints
  AbsoluteGrothendieck.TowerFormsPoints.KY Filter Topology
set_option autoImplicit false

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem semidirect_conj_inl_apply_atEveryPrime (a v : X.F) : kernelConj₂AtEveryPrime (SemidirectProduct.inl a : ArithSemidirectProduct₂AtEveryPrime A) v = a * v * a⁻¹ := by
  apply e3_inl_inj_atEveryPrime (A := A)
  rw [inl_kernelConj_atEveryPrime]; simp

theorem galoisComponent_inl_eq_one_atEveryPrime (a : X.F) : galoisComponent₂AtEveryPrime (SemidirectProduct.inl a : ArithSemidirectProduct₂AtEveryPrime A) = 1 := by
  simp [galoisComponent₂AtEveryPrime]

theorem good_inl_inv_of_conjugateTower_atEveryPrime (H : towerEnlargementHypothesesAtEveryPrime X A) {T T' : PreAtEveryPrime A} {f : X.F} {φ : T.KK ≃+* T'.KK} (hc : IsConjugateTower₂AtEveryPrime T T' f φ)
    (θ : T.KK →+* T'.KK) (hθs : ∀ s : Qb p, θ (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T'.KK s)
    (hθ : ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → ∀ u ∈ WeightOneHomomorphismsAtEveryPrime A V, ∀ u' ∈ WeightOneHomomorphismsAtEveryPrime A V,
      θ (formRatio₂AtEveryPrime T.toPre0AtEveryPrime V u u') = formRatio₂AtEveryPrime T'.toPre0AtEveryPrime V u u') :
    e3_Good_atEveryPrime T.toPre0AtEveryPrime (SemidirectProduct.inl f⁻¹) (φ.symm.toRingHom.comp θ) := by
  have key : ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → ∀ u ∈ WeightOneHomomorphismsAtEveryPrime A V,
      formOfWeightFunction₂AtEveryPrime T'.toPre0AtEveryPrime V u = φ (formOfWeightFunction₂AtEveryPrime T.toPre0AtEveryPrime (conjugateSubgroup₄AtEveryPrime (SemidirectProduct.inl f⁻¹ : ArithSemidirectProduct₂AtEveryPrime A) V)
        (e3_tr_atEveryPrime (SemidirectProduct.inl f⁻¹ : ArithSemidirectProduct₂AtEveryPrime A) u)) := by
    intro V hV u hu
    obtain ⟨hV0, hw0⟩ := isOpen_conj_and_conj_form_mem_atEveryPrime H.conj T (SemidirectProduct.inl f⁻¹ : ArithSemidirectProduct₂AtEveryPrime A) hV hu
    have hcond : ∀ v, (f * v * f⁻¹ ∈ V ↔ v ∈ conjugateSubgroup₄AtEveryPrime (SemidirectProduct.inl f⁻¹ : ArithSemidirectProduct₂AtEveryPrime A) V) ∧
        u (f * v * f⁻¹) = e3_tr_atEveryPrime (SemidirectProduct.inl f⁻¹ : ArithSemidirectProduct₂AtEveryPrime A) u v := fun v => by
      rw [mem_conjugateSubgroup_iff₅_atEveryPrime, e3_tr_atEveryPrime, ← map_inv, inv_inv, semidirect_conj_inl_apply_atEveryPrime, galoisComponent_inl_eq_one_atEveryPrime]
      simp [chi]
      exact (one_smul (padicAbsGaloisGroup p) _).symm
    have t := hc.2.2.2.2 _ V _ u hV0 hcond
    exact formOfWeightFunction_eq_of_om_atEveryPrime H.gal H.om T' hV hu ((t.2.2 _).2 (om_formOfWeightFunction_atEveryPrime H.gal H.om T hV0 hw0))
  refine ⟨fun s => ?_, fun V hV u hu u' hu' => ?_⟩
  · simp only [RingHom.comp_apply, hθs, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    rw [RingEquiv.symm_apply_eq, galoisComponent_inl_eq_one_atEveryPrime]
    exact (hc.1 s).symm
  · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    rw [hθ V hV u hu u' hu', formRatio₂AtEveryPrime, key V hV u hu, key V hV u' hu', ← map_div₀, RingEquiv.symm_apply_apply]
    rfl

theorem embeddings_agree_on_curveField_atEveryPrime (H : towerEnlargementHypothesesAtEveryPrime X A) {T T' : PreAtEveryPrime A} {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
    (θ : T.KK →+* T'.KK) (hθs : ∀ s : Qb p, θ (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T'.KK s)
    (hθ : ∀ u ∈ WeightOneHomomorphismsAtEveryPrime A V, ∀ u' ∈ WeightOneHomomorphismsAtEveryPrime A V, θ (formRatio₂AtEveryPrime T.toPre0AtEveryPrime V u u') = formRatio₂AtEveryPrime T'.toPre0AtEveryPrime V u u')
    {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC) (io' : T'.KK →+* G.CC) (hio : IsEmbeddingOverAlgClosure₃AtEveryPrime T.toPre0AtEveryPrime G io)
    (hio' : IsEmbeddingOverAlgClosure₃AtEveryPrime T'.toPre0AtEveryPrime G io') (α β : G.CC) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hpr : ∀ (w : X.F → ℂ_[p]) (g : T.KK) (g' : T'.KK), w ∈ WeightOneHomomorphismsAtEveryPrime A V → T.IsFormOfHomomorphism V w g → T'.IsFormOfHomomorphism V w g' →
      io g * α = io' g' * β) : ∀ a ∈ T.CoverFunctionField V, io a = io' (θ a) := by
  have key : ∀ w ∈ WeightOneHomomorphismsAtEveryPrime A V, io (formOfWeightFunction₂AtEveryPrime T.toPre0AtEveryPrime V w) = io' (formOfWeightFunction₂AtEveryPrime T'.toPre0AtEveryPrime V w) * (β / α) := fun w hw => by
    rw [← mul_div_assoc, eq_div_iff hα]
    exact hpr w _ _ hw (om_formOfWeightFunction_atEveryPrime H.gal H.om T hV hw) (om_formOfWeightFunction_atEveryPrime H.gal H.om T' hV hw)
  let S : IntermediateField (Qb p) T.KK :=
    (RingHom.eqLocusField io (io'.comp θ)).toIntermediateField fun s => by
      show io _ = io' (θ _)
      rw [hθs, hio s, hio' s]
  have hS : T.CoverFunctionField V ≤ S := by
    rw [KY_eq_adjoin_atEveryPrime H.gal H.om T hV]
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro z ⟨w, hw, w', hw', rfl⟩
    show io _ = io' (θ _)
    rw [hθ w hw w' hw', formRatio₂AtEveryPrime, formRatio₂AtEveryPrime, map_div₀, map_div₀, key w hw, key w' hw',
      mul_div_mul_right _ _ (div_ne_zero hβ hα)]
  intro a ha
  exact hS ha

end

end AbsoluteGrothendieck.W82.En
