import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.LimitClassesOfZeros.RelationPreservingAction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.TowerEnlargement.EnlargedGroup

namespace AbsoluteGrothendieck.W82.Ls
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY Filter Topology
set_option autoImplicit false

noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.CrossedProductTowers.E3 AbsoluteGrothendieck.W82.En
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

def preservesFormRelations₂AtEveryPrime (T : Pre0AtEveryPrime A) (W : Subgroup X.F) (s : X.F) : Prop :=
  ∀ (m : ℕ) (w : Fin m → X.F → ℂ_[p]), (∀ j, w j ∈ WeightOneHomomorphismsAtEveryPrime A W) → ∀ (k : ℕ) (P : MvPolynomial (Fin m) (Qb p)),
    P.IsHomogeneous k → (MvPolynomial.aeval (fun j => formOfWeightFunction₂AtEveryPrime T W (w j)) P = 0 ↔
      MvPolynomial.aeval (fun j => formOfWeightFunction₂AtEveryPrime T (conjugateSubgroup₄AtEveryPrime (SemidirectProduct.inl s : ArithSemidirectProduct₂AtEveryPrime A) W)
        (e3_tr_atEveryPrime (SemidirectProduct.inl s : ArithSemidirectProduct₂AtEveryPrime A) (w j))) P = 0)

theorem exists_good_action_of_sameY_atEveryPrime (H : towerEnlargementHypothesesAtEveryPrime X A) (T : PreAtEveryPrime A) (hT : T.Tower) (f : ArithSemidirectProduct₂AtEveryPrime A) (T' : PreAtEveryPrime A) (φ : T.KK ≃+* T'.KK)
    (hφs : ∀ s : Qb p, φ (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T'.KK (galoisComponent₂AtEveryPrime f⁻¹ s))
    (hφOm : ∀ (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p]), IsOpen (V : Set X.F) →
      (∀ v v', SemidirectProduct.inl v' = f⁻¹ * SemidirectProduct.inl v * f⁻¹⁻¹ →
        (v' ∈ V' ↔ v ∈ V) ∧ w' v' = chi p (f⁻¹).right * (((f⁻¹).right : A.G1) : padicAbsGaloisGroup p) • w v) →
      IsOpen (V' : Set X.F) ∧ (w' ∈ WeightOneHomomorphismsAtEveryPrime A V' ↔ w ∈ WeightOneHomomorphismsAtEveryPrime A V) ∧ ∀ g, T'.IsFormOfHomomorphism V' w' (φ g) ↔ T.IsFormOfHomomorphism V w g)
    (hgood : ∀ N : Subgroup X.F, IsOpen (N : Set X.F) →
      ∃ W : Subgroup X.F, IsOpen (W : Set X.F) ∧ W ≤ N ∧ T.SameQuotientCurve T'.toPre0AtEveryPrime W) :
    ∃ ψ : T.KK →+* T.KK, e3_Good_atEveryPrime T.toPre0AtEveryPrime f ψ := by
  obtain ⟨θ, hθs, hθ⟩ := e3_theta_atEveryPrime H.gal H.om T T' hT hgood
  have key : ∀ {V : Subgroup X.F}, IsOpen (V : Set X.F) → ∀ u ∈ WeightOneHomomorphismsAtEveryPrime A V,
      formOfWeightFunction₂AtEveryPrime T'.toPre0AtEveryPrime V u = φ (formOfWeightFunction₂AtEveryPrime T.toPre0AtEveryPrime (conjugateSubgroup₄AtEveryPrime f V) (e3_tr_atEveryPrime f u)) := by
    intro V hV u hu
    obtain ⟨hV0, hu0⟩ := isOpen_conj_and_conj_form_mem_atEveryPrime H.conj T f hV hu
    have h := hφOm (conjugateSubgroup₄AtEveryPrime f V) V (e3_tr_atEveryPrime f u) u hV0 (fun v v' hv => by
      have k := e3_tr_cond_atEveryPrime f⁻¹ (conjugateSubgroup₄AtEveryPrime f V) (e3_tr_atEveryPrime f u) v v' hv
      rwa [conjugateSubgroup_inv_conjugateSubgroup₂_atEveryPrime, e3_tr_inv_atEveryPrime] at k)
    exact formOfWeightFunction_eq_of_om_atEveryPrime H.gal H.om T' hV hu ((h.2.2 _).2 (om_formOfWeightFunction_atEveryPrime H.gal H.om T hV0 hu0))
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

theorem galois_image_inl_eq_one_atEveryPrime (s : X.F) : galoisComponent₂AtEveryPrime (SemidirectProduct.inl s : ArithSemidirectProduct₂AtEveryPrime A) = 1 := by simp [galoisComponent₂AtEveryPrime]

theorem exists_good_action_of_preservesFormRelations_atEveryPrime (H : towerEnlargementHypothesesAtEveryPrime X A) (T : PreAtEveryPrime A) (hT : T.Tower) (s : X.F)
    (h : ∀ N : Subgroup X.F, IsOpen (N : Set X.F) → ∃ W : Subgroup X.F, IsOpen (W : Set X.F) ∧ W ≤ N ∧
      preservesFormRelations₂AtEveryPrime T.toPre0AtEveryPrime W s) : ∃ ψ : T.KK →+* T.KK, e3_Good_atEveryPrime T.toPre0AtEveryPrime (SemidirectProduct.inl s) ψ := by
  set f : ArithSemidirectProduct₂AtEveryPrime A := SemidirectProduct.inl s
  obtain ⟨T', φ, hφs, -, -, -, hφOm, -, -⟩ := H.conj X A T f⁻¹
  have hφ1 : ∀ c : Qb p, φ (algebraMap (Qb p) T.KK c) = algebraMap (Qb p) T'.KK c := fun c => by
    rw [hφs]
    have : ((f⁻¹.right : A.G1) : padicAbsGaloisGroup p) = 1 := by simp [f]
    rw [this]; rfl
  refine exists_good_action_of_sameY_atEveryPrime H T hT f T' φ hφs hφOm fun N hN => ?_
  obtain ⟨W, hW, hWN, hR⟩ := h N hN
  refine ⟨W, hW, hWN, fun m w g g' hj k P hP => ?_⟩
  have hg : g = fun j => formOfWeightFunction₂AtEveryPrime T.toPre0AtEveryPrime W (w j) :=
    funext fun j => (formOfWeightFunction_eq_of_om_atEveryPrime H.gal H.om T hW (hj j).1 (hj j).2.1).symm
  have hg' : g' = fun j => φ (formOfWeightFunction₂AtEveryPrime T.toPre0AtEveryPrime (conjugateSubgroup₄AtEveryPrime f W) (e3_tr_atEveryPrime f (w j))) := funext fun j => by
    obtain ⟨hV0, hu0⟩ := isOpen_conj_and_conj_form_mem_atEveryPrime H.conj T f hW (hj j).1
    have h1 := hφOm (conjugateSubgroup₄AtEveryPrime f W) W (e3_tr_atEveryPrime f (w j)) (w j) hV0 (fun v v' hv => by
      have k := e3_tr_cond_atEveryPrime f⁻¹ (conjugateSubgroup₄AtEveryPrime f W) (e3_tr_atEveryPrime f (w j)) v v' hv
      rwa [conjugateSubgroup_inv_conjugateSubgroup₂_atEveryPrime, e3_tr_inv_atEveryPrime] at k)
    have h2 := (h1.2.2 _).2 (om_formOfWeightFunction_atEveryPrime H.gal H.om T hV0 hu0)
    have := e3_fd_atEveryPrime H.gal T'.toPre0AtEveryPrime hW
    exact (((H.om X A T' W hW).1 (w j) (hj j).1).1.unique (hj j).2.2 h2)
  rw [hg, hg', aeval_comp_eq_map_aeval φ hφ1]
  exact (hR m w (fun j => (hj j).1) k P hP).trans φ.map_eq_zero_iff.symm

end

end AbsoluteGrothendieck.W82.Ls
