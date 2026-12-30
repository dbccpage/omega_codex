import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.LevelZeroOperators
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.UniformizerRatio
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorsAtP.DiagonalCommutation
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TwistedOperatorsExist
open ArtinGalois.Fam
open DworkFamily.St (Ql)
open NumberField IsDedekindDomain
variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ} (W0 : BasicWeightData D) (f : LevelWeightDiamondAlgebra D c n →+* Ql B.p) (cc : ℕ)

lemma invNebentypusAtPoint_congr₂ (x y : FiniteAdelicGL₁₁ D)
    (h : ∀ (w' : RamanujanSelberg.Pl D.K) (k : ℕ), lowerBlockDet D k (atW D w' x) = lowerBlockDet D k (atW D w' y)) :
    invNebentypusAtWeightPoint f x = invNebentypusAtWeightPoint f y := by
  unfold invNebentypusAtWeightPoint normDetCharacter logLowerBlockDet
  simp only [h]

lemma rho_triv {w : RamanujanSelberg.Pl D.K} (hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w) :
    ∀ u : LevelSubgroup D n cc, u.1 ∈ ArtinGaloisProofs.DoubleCosetSumOperator.SupportedAtPlaceSubgroup D w → twistedLevelRepAtPoint W0 f cc u = 1 := by
  intro u hu
  have hp : pPart D u.1 = pPart D 1 := ArtinGaloisProofs.DoubleCosetSumOperator.pPart_eq hw hu
  have hn : invNebentypusAtWeightPoint f u.1 = invNebentypusAtWeightPoint f 1 := by
    simp only [invNebentypusAtWeightPoint, ArtinGaloisProofs.DoubleCosetSumOperator.normDetCharacter_eq hw hu, ArtinGaloisProofs.DoubleCosetSumOperator.logD_eq_logD_one_of_supportedAtPlace hw hu]
  exact ArtinGaloisProofs.DoubleCosetSumOperator.twRep_triv _ _ _ _ hp hn

lemma exists_top {w : RamanujanSelberg.Pl D.K} (hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w) (i : ℕ) :
    ∃ ψ, IsTop D (LevelSubgroup D n cc) (twistedLevelRepAtPoint W0 f cc) w i ψ := by
  obtain ⟨ψ, hψ⟩ := ArtinGaloisProofs.DoubleCosetSumOperator.exists_isDoubleCosetOperatorOnReps (U := LevelSubgroup D n cc) (ρ := twistedLevelRepAtPoint W0 f cc)
      (Good := fun t => ∃ π, IsUnif π ∧ IsLocAt D w (Matrix.diagonal fun j => if j.val < i then π else 1) t)
      (ArtinGaloisProofs.DoubleCosetSumOperator.SupportedAtPlaceSubgroup D w) (rho_triv W0 f cc hw) (fun t ⟨_, _, ht⟩ => ArtinGaloisProofs.DoubleCosetSumOperator.mem_supportedAtPlaceSubgroup_iff.2 ht.2)
      (fun t t' ⟨π, hπ, ht⟩ ⟨π', hπ', ht'⟩ =>
        ArtinGaloisProofs.DoubleCosetSumOperator.ratio_mem hw (fun π (j : Fin D.N) => if j.val < i then π else 1)
        (fun π π' h h' j => by
          by_cases hj : j.val < i
          · simp only [hj, if_true]; exact ⟨ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne h, ArtinGaloisProofs.DoubleCosetSumOperator.unif_ratio h h'⟩
          · simp [hj])
        hπ hπ' ht ht')
  exact ⟨ψ, fun π hπ t ht => hψ t ⟨π, hπ, ht⟩⟩

lemma tw_comm {lam : RegularWeightTuple D} {W : LowestWeightDataChoice D lam} {O : Subring (Ql B.p)} (Lt : Submodule O (AmbientWeightTensorSpace W)) (A : Type)
    [CommRing A] [Algebra O A] {U : Type} [Group U] (act : U → PadicGeneralLinearProduct D) (ε : U → Aˣ) (u u' : U) (r : Ql B.p)
    (g : PadicGeneralLinearProduct D) (hε : ε u' = ε u) (hact : act u' = g * act u * g⁻¹) (v : TensorProduct O A Lt) :
    scAct D Lt A r g (twRep Lt A act ε u v) = twRep Lt A act ε u' (scAct D Lt A r g v) := by
  unfold twRep
  split_ifs with h
  · show scAct D Lt A r g (twAct Lt A act ε u v) = twAct Lt A act ε u' (scAct D Lt A r g v)
    rcases subsingleton_or_nontrivial (TensorProduct O A Lt) with hs | hs
    · exact Subsingleton.elim _ _
    · have hpres : ∀ u, ∀ x ∈ Lt, WeylModulePadicRepresentation W (act u) x ∈ Lt := by
        intro u0
        by_contra hu
        have h0 : twAct Lt A act ε u0 = 0 := dif_neg hu
        have h1 := h.2 u0 u0⁻¹
        rw [mul_inv_cancel, h.1, h0, zero_mul] at h1
        exact one_ne_zero h1
      exact ArtinGaloisProofs.UOperatorCommutation.comm_abs Lt A act ε u u' r g hpres hε hact v
  · rfl

lemma comm_twistedLevelRepAtPoint (w : RamanujanSelberg.Pl D.K) (π : w.adicCompletion D.K) (hπ : π ≠ 0) (t : FiniteAdelicGL₁₁ D)
    (ht : IsLocAt D w (Matrix.diagonal (ArtinGaloisProofs.UOperatorCommutation.zd w π)) t) :
    ArtinGaloisProofs.UOperatorCommutation.Comm D (LevelSubgroup D n cc) (twistedLevelRepAtPoint W0 f cc) t (zF W0 w π) := by
  intro u hu v
  unfold zF
  split_ifs with hp
  swap
  · simp
  have hε : invNebentypusAtWeightPoint f (t * u * t⁻¹) = invNebentypusAtWeightPoint f u :=
    invNebentypusAtPoint_congr₂ f _ _ (ArtinGaloisProofs.UOperatorCommutation.blockDet_localComponent_conj_diagonal hπ ht u)
  have hz : Classical.epsilon (IsUniformiserDiagonalElement ⟨w, hp⟩ π) = pPart D t :=
    ArtinGaloisProofs.UOperatorCommutation.isZ_unique (Classical.epsilon_spec ⟨_, ArtinGaloisProofs.UOperatorCommutation.isZ_pPart hp ht⟩)
      (ArtinGaloisProofs.UOperatorCommutation.isZ_pPart hp ht)
  exact tw_comm _ _ (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => invNebentypusAtWeightPoint f u.1) u ⟨_, hu⟩ _ _ hε
    (by show pPart D (t * u * t⁻¹) = _; rw [hz]; exact ArtinGaloisProofs.UOperatorCommutation.pPart_conj _ _) v

lemma exists_isUpOperator_twistedLevelRepAtPoint (w : RamanujanSelberg.Pl D.K) (π : w.adicCompletion D.K) (hπ : IsUnif π) :
    ∃ ψ, IsUpOperator D (LevelSubgroup D n cc) (twistedLevelRepAtPoint W0 f cc) w π (zF W0 w π) ψ := by
  by_cases ht : ∃ t, IsLocAt D w (Matrix.diagonal (ArtinGaloisProofs.UOperatorCommutation.zd w π)) t
  · refine ⟨ArtinGaloisProofs.UOperatorCommutation.doubleCosetOperatorBy D _ _ ht.choose (zF W0 w π), hπ, fun t ht' => ?_⟩
    have e : t = ht.choose := ArtinGaloisProofs.UOperatorCommutation.locAt_unique ht' ht.choose_spec
    rw [e]
    exact ArtinGaloisProofs.UOperatorCommutation.isDoubleCosetOperatorOnReps_dop (comm_twistedLevelRepAtPoint W0 f cc w π (ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne hπ) _ ht.choose_spec)
  · exact ⟨0, hπ, fun t ht' => absurd ⟨t, ht'⟩ ht⟩

lemma not_in_rn0 (w : RamanujanSelberg.Pl D.K) : ¬ D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ 0) w := by
  rintro ⟨v, hv, -⟩
  simp [Datum.AuxiliaryPlaceSet₂] at hv

end ArtinGaloisProofs.TwistedOperatorsExist

open ArtinGalois.Fam in
theorem ArtinGalois.Fam.opsEx0c_holds : ArtinGalois.Fam.OpsEx0c := by
  unfold ArtinGalois.Fam.OpsEx0c
  intro B D c W0 C χ f0 πU _ hπ
  refine ⟨0, fun cc _ => ⟨{
    T := fun w i => (ArtinGaloisProofs.TwistedOperatorsExist.exists_top W0 f0 cc w.2 (i.val + 1)).choose
    U := fun w => (ArtinGaloisProofs.TwistedOperatorsExist.exists_isUpOperator_twistedLevelRepAtPoint W0 f0 cc w.1 (πU w) (hπ w)).choose
    P := fun _ _ => 0
    M := fun _ _ => 0
    hT := fun w i => (ArtinGaloisProofs.TwistedOperatorsExist.exists_top W0 f0 cc w.2 (i.val + 1)).choose_spec
    hU := fun w => (ArtinGaloisProofs.TwistedOperatorsExist.exists_isUpOperator_twistedLevelRepAtPoint W0 f0 cc w.1 (πU w) (hπ w)).choose_spec
    hP := fun w _ _ => absurd w.2 (ArtinGaloisProofs.TwistedOperatorsExist.not_in_rn0 w.1)
    hM := fun w _ _ => absurd w.2 (ArtinGaloisProofs.TwistedOperatorsExist.not_in_rn0 w.1) }⟩⟩
