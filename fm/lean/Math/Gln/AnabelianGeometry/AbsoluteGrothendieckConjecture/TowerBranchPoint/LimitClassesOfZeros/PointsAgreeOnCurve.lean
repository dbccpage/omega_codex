import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.LimitClassesOfZeros.RelationPreservingElements

namespace AbsoluteGrothendieck.W82.Ls
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY Filter Topology
set_option autoImplicit false
noncomputable section
variable {p : ℕ} [Fact p.Prime]

open AbsoluteGrothendieck.CrossedProductTowers.E3 AbsoluteGrothendieck.W82.En
variable {X : Ctx p} {A : Arith X}

theorem galois_exists_algEquiv_of_embeddings_agree₂ {F K C : Type} [Field F] [Field K] [Field C] [Algebra F K] [Normal F K] (io io' : K →+* C)
    (h : ∀ a : F, io (algebraMap F K a) = io' (algebraMap F K a)) : ∃ σ : K ≃ₐ[F] K, ∀ x, io (σ x) = io' x := by
  let _ : Algebra K C := io.toAlgebra
  let _ : Algebra F C := (io.comp (algebraMap F K)).toAlgebra
  have : IsScalarTower F K C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let ϕ : K →ₐ[F] C := { io' with commutes' := fun a => (h a).symm }
  refine ⟨ϕ.restrictNormal' K, fun x => ?_⟩
  exact ϕ.restrictNormal_commutes K x

theorem formRatio_restrict (H : towerEnlargementHypotheses X A) (T : Pre A) {V V' : Subgroup X.F} (hV : IsOpen (V : Set X.F))
    (hV' : IsOpen (V' : Set X.F)) (hle : V' ≤ V) {u u' : X.F → ℂ_[p]} (hu : u ∈ WeightOneHomomorphisms A V) (hu' : u' ∈ WeightOneHomomorphisms A V) :
    formRatio₂ T.toPre0 V' u u' = formRatio₂ T.toPre0 V u u' := by
  rw [formRatio₂, formRatio₂, (e3_res H.gal H.om T hV hV' hle hu).2, (e3_res H.gal H.om T hV hV' hle hu').2]

theorem embedding_eq_comp_action_on_curve (H : towerEnlargementHypotheses X A) (T : Pre A) (hT : T.Tower) {W0 W : Subgroup X.F} (hW0 : IsOpen (W0 : Set X.F))
    (hW : IsOpen (W : Set X.F)) (hWW0 : W ≤ W0) {d y : X.F} (hd : d ∈ T.D) (hy : y ∈ W0)
    (hcV : conjugateSubgroup₄ (SemidirectProduct.inl (d * y) : ArithSemidirectProduct₂ A) W = W) {CC : Type} [Field CC] (io io' : T.KK →+* CC)
    (hQ : ∀ s, io (algebraMap (Qb p) T.KK s) = io' (algebraMap (Qb p) T.KK s))
    (hr : ∀ u ∈ WeightOneHomomorphisms A W, ∀ u' ∈ WeightOneHomomorphisms A W, io (formRatio₂ T.toPre0 W u u') =
      io' (formRatio₂ T.toPre0 W (e3_tr (SemidirectProduct.inl (d * y) : ArithSemidirectProduct₂ A) u)
        (e3_tr (SemidirectProduct.inl (d * y) : ArithSemidirectProduct₂ A) u'))) :
    ∀ z ∈ T.CoverFunctionField W0, io z = io' (T.a d z) := by
  let δ : T.E := ⟨SemidirectProduct.inl d, hd⟩
  have hδ : ∀ z, T.a d z = T.act δ z := geometricAction_eq_act_inl T.toPre0 hd
  let S : IntermediateField (Qb p) T.KK := (RingHom.eqLocusField io (io'.comp (T.act δ : T.KK →+* T.KK))).toIntermediateField
    fun s => by
      change io _ = io' (T.act δ _)
      rw [act_algebraMap_of_right_eq_one₂ T.toPre0 δ (by simp [δ]) s]; exact hQ s
  have hS : T.CoverFunctionField W0 ≤ S := by
    rw [KY_eq_adjoin H.gal H.om T hW0, IntermediateField.adjoin_le_iff]
    rintro _ ⟨u, hu, u', hu', rfl⟩
    change io _ = io' (T.act δ _)
    obtain ⟨o1, c1⟩ := isOpen_conj_and_conj_form_mem H.conj T (SemidirectProduct.inl (d * y)) hW0 hu
    obtain ⟨-, c1'⟩ := isOpen_conj_and_conj_form_mem H.conj T (SemidirectProduct.inl (d * y)) hW0 hu'
    obtain ⟨o2, -⟩ := isOpen_conj_and_conj_form_mem H.conj T (SemidirectProduct.inl (d * y)) hW (e3_res H.gal H.om T hW0 hW hWW0 hu).1
    have hc : conjugateSubgroup₄ (SemidirectProduct.inl (d * y) : ArithSemidirectProduct₂ A) W ≤ conjugateSubgroup₄ (SemidirectProduct.inl (d * y) : ArithSemidirectProduct₂ A) W0 :=
      fun v hv => (mem_conj_subgroup_inl_iff₂ _ v W0).mpr (hWW0 ((mem_conj_subgroup_inl_iff₂ _ v W).mp hv))
    have k1 := formRatio_restrict H T o1 o2 hc c1 c1'
    rw [hcV] at k1
    have k3 : formRatio₂ T.toPre0 (conjugateSubgroup₄ (SemidirectProduct.inl (d * y) : ArithSemidirectProduct₂ A) W0)
        (e3_tr (SemidirectProduct.inl (d * y) : ArithSemidirectProduct₂ A) u) (e3_tr (SemidirectProduct.inl (d * y) : ArithSemidirectProduct₂ A) u') =
        formRatio₂ T.toPre0 (conjugateSubgroup₄ (SemidirectProduct.inl d : ArithSemidirectProduct₂ A) W0) (e3_tr (SemidirectProduct.inl d : ArithSemidirectProduct₂ A) u)
          (e3_tr (SemidirectProduct.inl d : ArithSemidirectProduct₂ A) u') := by
      rw [formRatio₂, formRatio₂, (form_transport_inl_mul T.toPre0 hu d hy).2, (form_transport_inl_mul T.toPre0 hu' d hy).2]
    have k2 := (good_tower_act H T hT δ).2 W0 hW0 u hu u' hu'
    refine (congrArg io (formRatio_restrict H T hW0 hW hWW0 hu hu').symm).trans ?_
    rw [hr u (e3_res H.gal H.om T hW0 hW hWW0 hu).1 u'
      (e3_res H.gal H.om T hW0 hW hWW0 hu').1, k1, k3]
    exact congrArg io' k2.symm
  intro z hz
  rw [hδ]
  exact hS hz

end
end AbsoluteGrothendieck.W82.Ls
