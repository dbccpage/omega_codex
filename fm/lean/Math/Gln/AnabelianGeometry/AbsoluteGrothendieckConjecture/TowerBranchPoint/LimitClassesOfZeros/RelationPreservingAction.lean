import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.TowerEnlargement.Action
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.MultiplicityOneClass

namespace AbsoluteGrothendieck.W82.Ls
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY Filter Topology
set_option autoImplicit false
noncomputable section
variable {p : ℕ} [Fact p.Prime]

open AbsoluteGrothendieck.CrossedProductTowers.E3 AbsoluteGrothendieck.W82.En
variable {X : Ctx p} {A : Arith X}

def preservesFormRelations₂ (T : Pre0 A) (W : Subgroup X.F) (s : X.F) : Prop :=
  ∀ (m : ℕ) (w : Fin m → X.F → ℂ_[p]), (∀ j, w j ∈ WeightOneHomomorphisms A W) → ∀ (k : ℕ) (P : MvPolynomial (Fin m) (Qb p)),
    P.IsHomogeneous k → (MvPolynomial.aeval (fun j => formOfWeightFunction₂ T W (w j)) P = 0 ↔
      MvPolynomial.aeval (fun j => formOfWeightFunction₂ T (conjugateSubgroup₄ (SemidirectProduct.inl s : ArithSemidirectProduct₂ A) W)
        (e3_tr (SemidirectProduct.inl s : ArithSemidirectProduct₂ A) (w j))) P = 0)

theorem aeval_comp_eq_map_aeval {K L : Type} [Field K] [Field L] [Algebra (Qb p) K] [Algebra (Qb p) L] (φ : K ≃+* L)
    (hφ : ∀ s, φ (algebraMap (Qb p) K s) = algebraMap (Qb p) L s) {m : ℕ} (v : Fin m → K)
    (P : MvPolynomial (Fin m) (Qb p)) : MvPolynomial.aeval (fun j => φ (v j)) P = φ (MvPolynomial.aeval v P) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def]
  have h1 := MvPolynomial.eval₂_comp_left (φ : K →+* L) (algebraMap (Qb p) K) v P
  have h2 : (φ : K →+* L).comp (algebraMap (Qb p) K) = algebraMap (Qb p) L := RingHom.ext hφ
  rw [h2] at h1
  exact h1.symm

theorem exists_good_action_of_sameY (H : towerEnlargementHypotheses X A) (T : Pre A) (hT : T.Tower) (f : ArithSemidirectProduct₂ A) (T' : Pre A) (φ : T.KK ≃+* T'.KK)
    (hφs : ∀ s : Qb p, φ (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T'.KK (galoisComponent₂ f⁻¹ s))
    (hφOm : ∀ (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p]), IsOpen (V : Set X.F) →
      (∀ v v', SemidirectProduct.inl v' = f⁻¹ * SemidirectProduct.inl v * f⁻¹⁻¹ →
        (v' ∈ V' ↔ v ∈ V) ∧ w' v' = chi p (f⁻¹).right * (((f⁻¹).right : A.G1) : padicAbsGaloisGroup p) • w v) →
      IsOpen (V' : Set X.F) ∧ (w' ∈ WeightOneHomomorphisms A V' ↔ w ∈ WeightOneHomomorphisms A V) ∧ ∀ g, T'.IsFormOfHomomorphism V' w' (φ g) ↔ T.IsFormOfHomomorphism V w g)
    (hgood : ∀ N : Subgroup X.F, IsOpen (N : Set X.F) →
      ∃ W : Subgroup X.F, IsOpen (W : Set X.F) ∧ W ≤ N ∧ T.SameQuotientCurve T'.toPre0 W) :
    ∃ ψ : T.KK →+* T.KK, e3_Good T.toPre0 f ψ := by
  obtain ⟨θ, hθs, hθ⟩ := e3_theta H.gal H.om T T' hT hgood
  have key : ∀ {V : Subgroup X.F}, IsOpen (V : Set X.F) → ∀ u ∈ WeightOneHomomorphisms A V,
      formOfWeightFunction₂ T'.toPre0 V u = φ (formOfWeightFunction₂ T.toPre0 (conjugateSubgroup₄ f V) (e3_tr f u)) := by
    intro V hV u hu
    obtain ⟨hV0, hu0⟩ := isOpen_conj_and_conj_form_mem H.conj T f hV hu
    have h := hφOm (conjugateSubgroup₄ f V) V (e3_tr f u) u hV0 (fun v v' hv => by
      have k := e3_tr_cond f⁻¹ (conjugateSubgroup₄ f V) (e3_tr f u) v v' hv
      rwa [conjugateSubgroup_inv_conjugateSubgroup₂, e3_tr_inv] at k)
    exact formOfWeightFunction_eq_of_om H.gal H.om T' hV hu ((h.2.2 _).2 (om_formOfWeightFunction H.gal H.om T hV0 hu0))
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

theorem galois_image_inl_eq_one (s : X.F) : galoisComponent₂ (SemidirectProduct.inl s : ArithSemidirectProduct₂ A) = 1 := by simp [galoisComponent₂]

theorem exists_good_action_of_preservesFormRelations (H : towerEnlargementHypotheses X A) (T : Pre A) (hT : T.Tower) (s : X.F)
    (h : ∀ N : Subgroup X.F, IsOpen (N : Set X.F) → ∃ W : Subgroup X.F, IsOpen (W : Set X.F) ∧ W ≤ N ∧
      preservesFormRelations₂ T.toPre0 W s) : ∃ ψ : T.KK →+* T.KK, e3_Good T.toPre0 (SemidirectProduct.inl s) ψ := by
  set f : ArithSemidirectProduct₂ A := SemidirectProduct.inl s
  obtain ⟨T', φ, hφs, -, -, -, hφOm, -, -⟩ := H.conj X A T f⁻¹
  have hφ1 : ∀ c : Qb p, φ (algebraMap (Qb p) T.KK c) = algebraMap (Qb p) T'.KK c := fun c => by
    rw [hφs]
    have : ((f⁻¹.right : A.G1) : padicAbsGaloisGroup p) = 1 := by simp [f]
    rw [this]; rfl
  refine exists_good_action_of_sameY H T hT f T' φ hφs hφOm fun N hN => ?_
  obtain ⟨W, hW, hWN, hR⟩ := h N hN
  refine ⟨W, hW, hWN, fun m w g g' hj k P hP => ?_⟩
  have hg : g = fun j => formOfWeightFunction₂ T.toPre0 W (w j) :=
    funext fun j => (formOfWeightFunction_eq_of_om H.gal H.om T hW (hj j).1 (hj j).2.1).symm
  have hg' : g' = fun j => φ (formOfWeightFunction₂ T.toPre0 (conjugateSubgroup₄ f W) (e3_tr f (w j))) := funext fun j => by
    obtain ⟨hV0, hu0⟩ := isOpen_conj_and_conj_form_mem H.conj T f hW (hj j).1
    have h1 := hφOm (conjugateSubgroup₄ f W) W (e3_tr f (w j)) (w j) hV0 (fun v v' hv => by
      have k := e3_tr_cond f⁻¹ (conjugateSubgroup₄ f W) (e3_tr f (w j)) v v' hv
      rwa [conjugateSubgroup_inv_conjugateSubgroup₂, e3_tr_inv] at k)
    have h2 := (h1.2.2 _).2 (om_formOfWeightFunction H.gal H.om T hV0 hu0)
    have := e3_fd H.gal T'.toPre0 hW
    exact (((H.om X A T' W hW).1 (w j) (hj j).1).1.unique (hj j).2.2 h2)
  rw [hg, hg', aeval_comp_eq_map_aeval φ hφ1]
  exact (hR m w (fun j => (hj j).1) k P hP).trans φ.map_eq_zero_iff.symm

end
end AbsoluteGrothendieck.W82.Ls
