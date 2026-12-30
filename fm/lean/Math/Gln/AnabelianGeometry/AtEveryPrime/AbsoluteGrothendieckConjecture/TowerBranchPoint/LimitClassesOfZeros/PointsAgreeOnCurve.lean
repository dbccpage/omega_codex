import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.LimitClassesOfZeros.PointsAgreeOnCurve
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.LimitPlace
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.TowerEnlargement.Action
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.LimitClassesOfZeros.RelationPreservingElements

namespace AbsoluteGrothendieck.W82.Ls
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY Filter Topology
set_option autoImplicit false

noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.CrossedProductTowers.E3 AbsoluteGrothendieck.W82.En
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem formRatio_restrict_atEveryPrime (H : towerEnlargementHypothesesAtEveryPrime X A) (T : PreAtEveryPrime A) {V V' : Subgroup X.F} (hV : IsOpen (V : Set X.F))
    (hV' : IsOpen (V' : Set X.F)) (hle : V' ≤ V) {u u' : X.F → ℂ_[p]} (hu : u ∈ WeightOneHomomorphismsAtEveryPrime A V) (hu' : u' ∈ WeightOneHomomorphismsAtEveryPrime A V) :
    formRatio₂AtEveryPrime T.toPre0AtEveryPrime V' u u' = formRatio₂AtEveryPrime T.toPre0AtEveryPrime V u u' := by
  rw [formRatio₂AtEveryPrime, formRatio₂AtEveryPrime, (e3_res_atEveryPrime H.gal H.om T hV hV' hle hu).2, (e3_res_atEveryPrime H.gal H.om T hV hV' hle hu').2]

theorem embedding_eq_comp_action_on_curve_atEveryPrime (H : towerEnlargementHypothesesAtEveryPrime X A) (T : PreAtEveryPrime A) (hT : T.Tower) {W0 W : Subgroup X.F} (hW0 : IsOpen (W0 : Set X.F))
    (hW : IsOpen (W : Set X.F)) (hWW0 : W ≤ W0) {d y : X.F} (hd : d ∈ T.D) (hy : y ∈ W0)
    (hcV : conjugateSubgroup₄AtEveryPrime (SemidirectProduct.inl (d * y) : ArithSemidirectProduct₂AtEveryPrime A) W = W) {CC : Type} [Field CC] (io io' : T.KK →+* CC)
    (hQ : ∀ s, io (algebraMap (Qb p) T.KK s) = io' (algebraMap (Qb p) T.KK s))
    (hr : ∀ u ∈ WeightOneHomomorphismsAtEveryPrime A W, ∀ u' ∈ WeightOneHomomorphismsAtEveryPrime A W, io (formRatio₂AtEveryPrime T.toPre0AtEveryPrime W u u') =
      io' (formRatio₂AtEveryPrime T.toPre0AtEveryPrime W (e3_tr_atEveryPrime (SemidirectProduct.inl (d * y) : ArithSemidirectProduct₂AtEveryPrime A) u)
        (e3_tr_atEveryPrime (SemidirectProduct.inl (d * y) : ArithSemidirectProduct₂AtEveryPrime A) u'))) :
    ∀ z ∈ T.CoverFunctionField W0, io z = io' (T.a d z) := by
  let δ : T.E := ⟨SemidirectProduct.inl d, hd⟩
  have hδ : ∀ z, T.a d z = T.act δ z := geometricAction_eq_act_inl_atEveryPrime T.toPre0AtEveryPrime hd
  let S : IntermediateField (Qb p) T.KK := (RingHom.eqLocusField io (io'.comp (T.act δ : T.KK →+* T.KK))).toIntermediateField
    fun s => by
      change io _ = io' (T.act δ _)
      rw [act_algebraMap_of_right_eq_one₂_atEveryPrime T.toPre0AtEveryPrime δ (by simp [δ]) s]; exact hQ s
  have hS : T.CoverFunctionField W0 ≤ S := by
    rw [KY_eq_adjoin_atEveryPrime H.gal H.om T hW0, IntermediateField.adjoin_le_iff]
    rintro _ ⟨u, hu, u', hu', rfl⟩
    change io _ = io' (T.act δ _)
    obtain ⟨o1, c1⟩ := isOpen_conj_and_conj_form_mem_atEveryPrime H.conj T (SemidirectProduct.inl (d * y)) hW0 hu
    obtain ⟨-, c1'⟩ := isOpen_conj_and_conj_form_mem_atEveryPrime H.conj T (SemidirectProduct.inl (d * y)) hW0 hu'
    obtain ⟨o2, -⟩ := isOpen_conj_and_conj_form_mem_atEveryPrime H.conj T (SemidirectProduct.inl (d * y)) hW (e3_res_atEveryPrime H.gal H.om T hW0 hW hWW0 hu).1
    have hc : conjugateSubgroup₄AtEveryPrime (SemidirectProduct.inl (d * y) : ArithSemidirectProduct₂AtEveryPrime A) W ≤ conjugateSubgroup₄AtEveryPrime (SemidirectProduct.inl (d * y) : ArithSemidirectProduct₂AtEveryPrime A) W0 :=
      fun v hv => (mem_conj_subgroup_inl_iff₂_atEveryPrime _ v W0).mpr (hWW0 ((mem_conj_subgroup_inl_iff₂_atEveryPrime _ v W).mp hv))
    have k1 := formRatio_restrict_atEveryPrime H T o1 o2 hc c1 c1'
    rw [hcV] at k1
    have k3 : formRatio₂AtEveryPrime T.toPre0AtEveryPrime (conjugateSubgroup₄AtEveryPrime (SemidirectProduct.inl (d * y) : ArithSemidirectProduct₂AtEveryPrime A) W0)
        (e3_tr_atEveryPrime (SemidirectProduct.inl (d * y) : ArithSemidirectProduct₂AtEveryPrime A) u) (e3_tr_atEveryPrime (SemidirectProduct.inl (d * y) : ArithSemidirectProduct₂AtEveryPrime A) u') =
        formRatio₂AtEveryPrime T.toPre0AtEveryPrime (conjugateSubgroup₄AtEveryPrime (SemidirectProduct.inl d : ArithSemidirectProduct₂AtEveryPrime A) W0) (e3_tr_atEveryPrime (SemidirectProduct.inl d : ArithSemidirectProduct₂AtEveryPrime A) u)
          (e3_tr_atEveryPrime (SemidirectProduct.inl d : ArithSemidirectProduct₂AtEveryPrime A) u') := by
      rw [formRatio₂AtEveryPrime, formRatio₂AtEveryPrime, (form_transport_inl_mul_atEveryPrime T.toPre0AtEveryPrime hu d hy).2, (form_transport_inl_mul_atEveryPrime T.toPre0AtEveryPrime hu' d hy).2]
    have k2 := (good_tower_act_atEveryPrime H T hT δ).2 W0 hW0 u hu u' hu'
    refine (congrArg io (formRatio_restrict_atEveryPrime H T hW0 hW hWW0 hu hu').symm).trans ?_
    rw [hr u (e3_res_atEveryPrime H.gal H.om T hW0 hW hWW0 hu).1 u'
      (e3_res_atEveryPrime H.gal H.om T hW0 hW hWW0 hu').1, k1, k3]
    exact congrArg io' k2.symm
  intro z hz
  rw [hδ]
  exact hS hz

end

end AbsoluteGrothendieck.W82.Ls
