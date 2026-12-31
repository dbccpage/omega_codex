import Gln.ArtinConjecture.GaloisFields.Families.FiniteModel.TwistedLatticeReduction
import Gln.ArtinConjecture.GaloisFields.Families.FiniteModel.OperatorExistence
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.FiniteCosets
import Gln.ArtinConjecture.GaloisFields.Families.HomotopyActions.HeckeConvolution
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SphericalCommutativity.RightInvariance
import Gln.ArtinConjecture.GaloisFields.Families.RestrictionCorestriction.DoubleCosetOperators
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain CategoryTheory ArtinGalois.Fam
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CochainReductionModIdeal
open ArtinGalois.Fam.UniformLevelHeckeOperators
open DworkFamily.St (Ql)
variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ} (W0 : BasicWeightData D)
  {R : Type} [CommRing R] [Algebra c.O R] {R' : Type} [CommRing R'] [Algebra c.O R']

theorem twIsAct_map (σ : R →ₐ[c.O] R') {U : Type} [Monoid U] (act : U → PadicGeneralLinearProduct D) (ε : U → Rˣ) (ε' : U → R'ˣ)
    (he : ∀ u, (ε' u : R') = σ (ε u)) (h : TwIsAct (DescendedBasicLattice c W0) R act ε) : TwIsAct (DescendedBasicLattice c W0) R' act ε' := by
  have hext : ∀ L L' : BasicLatticeBaseChange W0 (c := c) R' →ₗ[R'] BasicLatticeBaseChange W0 (c := c) R', (∀ x, L (jR W0 σ x) = L' (jR W0 σ x)) → L = L' :=
    fun L L' hL => LinearMap.ext fun y => by
      induction y using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero]
      | tmul r v =>
        have e : (r ⊗ₜ v : BasicLatticeBaseChange W0 (c := c) R') = r • jR W0 σ ((1 : R) ⊗ₜ v) := by
          show _ = r • (σ (1 : R) ⊗ₜ v)
          rw [map_one, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [e, map_smul, map_smul, hL]
      | add a b ha hb => rw [map_add, map_add, ha, hb]
  refine ⟨h.1, hext _ _ fun x => ?_, fun u v => hext _ _ fun x => ?_⟩
  · rw [← twAct_change W0 σ act ε ε' he 1 (h.1 1), h.2.1]; rfl
  · rw [Module.End.mul_apply, ← twAct_change W0 σ act ε ε' he _ (h.1 _), ← twAct_change W0 σ act ε ε' he _ (h.1 v),
      ← twAct_change W0 σ act ε ε' he _ (h.1 u), h.2.2]
    rfl

theorem twRep_change (σ : R →ₐ[c.O] R') {U : Type} [Monoid U] (act : U → PadicGeneralLinearProduct D) (ε : U → Rˣ) (ε' : U → R'ˣ)
    (he : ∀ u, (ε' u : R') = σ (ε u)) (h : TwIsAct (DescendedBasicLattice c W0) R act ε) (u : U) (x : BasicLatticeBaseChange W0 (c := c) R) :
    jR W0 σ (twRep (DescendedBasicLattice c W0) R act ε u x) = twRep (DescendedBasicLattice c W0) R' act ε' u (jR W0 σ x) := by
  simp only [twRep, dif_pos h.2, dif_pos (twIsAct_map W0 σ act ε ε' he h).2]
  exact twAct_change W0 σ act ε ε' he u (h.1 u) x

variable {φ : LevelWeightDiamondAlgebra D c n →+* R} {φ' : LevelWeightDiamondAlgebra D c n →+* R'} {cc : ℕ}

theorem coefficientAction_ringChange (σ : R →ₐ[c.O] R') (hφ : ∀ s, φ' s = σ (φ s))
    (h : TwIsAct (DescendedBasicLattice c W0) R (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => invNebentypusInRing φ u.1)) (u : LevelSubgroup D n cc)
    (x : BasicLatticeBaseChange W0 (c := c) R) : jR W0 σ (baseChangeTwistedRep W0 φ cc u x) = baseChangeTwistedRep W0 φ' cc u (jR W0 σ x) :=
  twRep_change W0 σ _ _ _ (fun _ => hφ _) h u x

theorem scAct_change (σ : R →ₐ[c.O] R') (r : Ql B.p) (g : PadicGeneralLinearProduct D) (x : BasicLatticeBaseChange W0 (c := c) R) :
    jR W0 σ (scAct D (DescendedBasicLattice c W0) R r g x) = scAct D (DescendedBasicLattice c W0) R' r g (jR W0 σ x) := by
  unfold scAct
  split_ifs with h
  · induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a v => rfl
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  · simp

theorem normalizedAction_ringChange (σ : R →ₐ[c.O] R') (w : RamanujanSelberg.Pl D.K) (π : w.adicCompletion D.K) (x : BasicLatticeBaseChange W0 (c := c) R) :
    jR W0 σ (centralElementAction W0 R w π x) = centralElementAction W0 R' w π (jR W0 σ x) := by
  unfold centralElementAction
  split_ifs with h
  · exact scAct_change W0 σ _ _ x
  · simp

theorem monoidActionOverRing_change (σ : R →ₐ[c.O] R') (hφ : ∀ s, φ' s = σ (φ s)) (g : FiniteAdelicGL₁₁ D) (x : BasicLatticeBaseChange W0 (c := c) R) :
    jR W0 σ (monoidActionOverRing W0 φ g x) = monoidActionOverRing W0 φ' g (jR W0 σ x) := by
  unfold monoidActionOverRing
  rw [LinearMap.smul_apply, LinearMap.smul_apply, latticeReduction_smul, hφ, scAct_change]

theorem doubleCoset_ringChange (σ : R →ₐ[c.O] R') (hφ : ∀ s, φ' s = σ (φ s))
    (H : TwIsAct (DescendedBasicLattice c W0) R (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => invNebentypusInRing φ u.1))
    (t x : FiniteAdelicGL₁₁ D) (A : BasicLatticeBaseChange W0 (c := c) R →ₗ[R] BasicLatticeBaseChange W0 (c := c) R) (A' : BasicLatticeBaseChange W0 (c := c) R' →ₗ[R'] BasicLatticeBaseChange W0 (c := c) R')
    (hA : ∀ v, jR W0 σ (A v) = A' (jR W0 σ v)) (v : BasicLatticeBaseChange W0 (c := c) R) :
    jR W0 σ ((if h : x * t⁻¹ ∈ LevelSubgroup D n cc then baseChangeTwistedRep W0 φ cc ⟨_, h⟩ ∘ₗ A else 0) v) =
      (if h : x * t⁻¹ ∈ LevelSubgroup D n cc then baseChangeTwistedRep W0 φ' cc ⟨_, h⟩ ∘ₗ A' else 0) (jR W0 σ v) := by
  split_ifs with h
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, coefficientAction_ringChange W0 σ hφ H, hA]
  · simp

theorem unif_ne' {w : RamanujanSelberg.Pl D.K} {π : w.adicCompletion D.K} (hπ : IsUnif π) : π ≠ 0 := by
  intro h
  unfold IsUnif at hπ
  rw [h] at hπ
  simp only [map_zero] at hπ
  exact WithZero.exp_ne_zero hπ.symm

theorem loc_diag (w : RamanujanSelberg.Pl D.K) (d : Fin D.N → w.adicCompletion D.K) (hd : ∀ i, d i ≠ 0) :
    ∃ t, IsLocAt D w (Matrix.diagonal d) t :=
  ArtinGalois.Fam.locEx_holds B D w (Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal d)
    (by rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun i _ => hd i))

theorem rn_data (w : RPl D n) : ∃ (j : Fin D.r) (e : (D.q j n).adicCompletion D.F →+* w.1.adicCompletion D.K),
    PlaceLiesAbove w.1 (D.q j n) ∧ ∀ x : D.F, e (algebraMap D.F _ x) = baseToCompletion (D := D) w.1 x := by
  obtain ⟨i, hi⟩ := ArtinGaloisProofs.AuxiliaryPlaceOperator.rn_above w.2
  obtain ⟨e, he⟩ := (ArtinGalois.Fam.eUnif_holds B D i n w.1 hi).1
  exact ⟨i, e, hi, he⟩

theorem intertwines_of_isPosK (σ : R →ₐ[c.O] R') (hφ : ∀ s, φ' s = σ (φ s)) (hcc : 1 ≤ cc) (w : RPl D n) (k : ℕ)
    {ψ : LevelFunctionRep W0 φ cc ⟶ LevelFunctionRep W0 φ cc} {ψ' : LevelFunctionRep W0 φ' cc ⟶ LevelFunctionRep W0 φ' cc}
    (h : IsPosK D (LevelSubgroup D n cc) (baseChangeTwistedRep W0 φ cc) w.1 k (monoidActionOverRing W0 φ) ψ)
    (h' : IsPosK D (LevelSubgroup D n cc) (baseChangeTwistedRep W0 φ' cc) w.1 k (monoidActionOverRing W0 φ') ψ') : InterR W0 σ ψ ψ' := by
  obtain ⟨-, hop, hcp⟩ := ArtinGalois.Fam.levelSubgroupOpenCompactAllBases_holds B D n cc hcc
  intro F F' hF g
  obtain ⟨j, e, hj, he⟩ := rn_data w
  have hu := ArtinGaloisProofs.AuxiliaryPlaceOperator.unif_ne (j := j) (n := n) e
  obtain ⟨t, ht⟩ := loc_diag w.1
      (fun l : Fin D.N => if l.val < k then (if Str D w.1 then e (D.unif j n) else (e (D.unif j n))⁻¹) else 1) fun l => by
    split_ifs
    exacts [hu, inv_ne_zero hu, one_ne_zero]
  obtain ⟨Rs, hR, -⟩ := ArtinGalois.Fam.repsEx_holds B D _ hop hcp t
  rw [h n j hj e he t ht Rs hR F g, h' n j hj e he t ht Rs hR F' g, map_sum]
  exact Finset.sum_congr rfl fun y _ => by rw [hF, monoidActionOverRing_change W0 σ hφ]

theorem inter (σ : R →ₐ[c.O] R') (hφ : ∀ s, φ' s = σ (φ s))
    (H : TwIsAct (DescendedBasicLattice c W0) R (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => invNebentypusInRing φ u.1)) (hcc : 1 ≤ cc)
    (πU : ∀ w : PPl D, w.1.adicCompletion D.K) (x : AllOperatorIndex D c W0 n) {ψ : LevelFunctionRep W0 φ cc ⟶ LevelFunctionRep W0 φ cc}
    {ψ' : LevelFunctionRep W0 φ' cc ⟶ LevelFunctionRep W0 φ' cc} (h : IsIndexedOperatorOverRing W0 φ cc πU x ψ) (h' : IsIndexedOperatorOverRing W0 φ' cc πU x ψ') :
    InterR W0 σ ψ ψ' := by
  obtain ⟨-, hop, hcp⟩ := ArtinGalois.Fam.levelSubgroupOpenCompactAllBases_holds B D n cc hcc
  intro F F' hF g
  rcases x with (w | ⟨w, i⟩ | ⟨w, i⟩) | ⟨w, i⟩ | hh
  · obtain ⟨hπ, h2⟩ := h
    obtain ⟨t, ht⟩ := loc_diag w.1 (fun j => if j = lastIndex₂ D then 1 else if Str D w.1 then πU w else (πU w)⁻¹) fun j => by
      split_ifs
      exacts [one_ne_zero, unif_ne' hπ, inv_ne_zero (unif_ne' hπ)]
    obtain ⟨Rs, hR, hT⟩ := ArtinGalois.Fam.repsEx_holds B D _ hop hcp t
    rw [h2 t ht Rs hR hT F g, h'.2 t ht Rs hR hT F' g, map_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [hF, doubleCoset_ringChange W0 σ hφ H _ _ _ _ (normalizedAction_ringChange W0 σ _ _)]
  · exact intertwines_of_isPosK W0 σ hφ hcc w _ h.2 h'.2 F F' hF g
  · exact intertwines_of_isPosK W0 σ hφ hcc w _ h.2 h'.2 F F' hF g
  swap
  · obtain ⟨Rs, h1, h2⟩ := ArtinGaloisProofs.HeckeConvolutionHomotopy.exists_valid (ArtinGalois.Fam.levelSubgroupOpenCompactAllBases_holds B) hh
    rw [h Rs h1 h2 F g, h' Rs h1 h2 F' g, map_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [hF, scAct_change]
  obtain ⟨π, hπ⟩ := ArtinGaloisProofs.DoubleCosetLeftReps.exists_unif w.1
  obtain ⟨t, ht⟩ := loc_diag w.1 (fun j => if j.val < i.val + 1 then π else 1) fun j => by
    split_ifs
    exacts [unif_ne' hπ, one_ne_zero]
  obtain ⟨Rs, hR, hT⟩ := ArtinGalois.Fam.repsEx_holds B D _ hop hcp t
  rw [h π hπ t ht Rs hR hT F g, h' π hπ t ht Rs hR hT F' g, map_sum]
  exact Finset.sum_congr rfl fun y _ => by rw [hF, doubleCoset_ringChange W0 σ hφ H _ _ LinearMap.id LinearMap.id (fun _ => rfl)]

end ArtinGaloisProofs.CochainReductionModIdeal
