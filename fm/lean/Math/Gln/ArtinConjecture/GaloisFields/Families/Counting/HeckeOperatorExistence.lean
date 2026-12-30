import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.ComparisonAndCount
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.UniformizerRatio
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorsAtP.DiagonalCommutation
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CommutingOperatorsNebentypus
open ArtinGalois.Fam
open DworkFamily.St (Ql)

variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n : ℕ} (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (cc : ℕ)

lemma invNebentypusAtPoint_congr₃ (x y : FiniteAdelicGL₁₁ D)
    (h : ∀ (w' : RamanujanSelberg.Pl D.K) (k : ℕ), lowerBlockDet D k (atW D w' x) = lowerBlockDet D k (atW D w' y)) :
    invNebentypusAtPoint f x = invNebentypusAtPoint f y := by
  unfold invNebentypusAtPoint normDetCharacter logLowerBlockDet
  simp only [h]

lemma coefficientRep_eq_one_of_not_in {w : RamanujanSelberg.Pl D.K} (hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w) :
    ∀ u : LevelSubgroup D n cc, u.1 ∈ ArtinGaloisProofs.DoubleCosetSumOperator.SupportedAtPlaceSubgroup D w → twistedLevelRepAtPoint₂ W0 f cc u = 1 := by
  intro u hu
  have hp : pPart D u.1 = pPart D 1 := ArtinGaloisProofs.DoubleCosetSumOperator.pPart_eq hw hu
  have hn : invNebentypusAtPoint f u.1 = invNebentypusAtPoint f 1 := by
    simp only [invNebentypusAtPoint, ArtinGaloisProofs.DoubleCosetSumOperator.normDetCharacter_eq hw hu, ArtinGaloisProofs.DoubleCosetSumOperator.logD_eq_logD_one_of_supportedAtPlace hw hu]
  unfold twistedLevelRepAtPoint₂
  exact ArtinGaloisProofs.DoubleCosetSumOperator.twRep_triv _ _ _ _ hp hn

theorem exT (w : PlaceOutsideLevel D n) (i : Fin D.N) :
    ∃ ψ, IsTop D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) w.1 (i.val + 1) ψ := by
  have hw := w.2
  obtain ⟨ψ, hψ⟩ := ArtinGaloisProofs.DoubleCosetSumOperator.exists_isDoubleCosetOperatorOnReps (U := LevelSubgroup D n cc) (ρ := twistedLevelRepAtPoint₂ W0 f cc)
    (Good := fun t => ∃ π, IsUnif π ∧
      IsLocAt D w.1 (Matrix.diagonal fun j => if j.val < i.val + 1 then π else 1) t)
    (ArtinGaloisProofs.DoubleCosetSumOperator.SupportedAtPlaceSubgroup D w.1) (coefficientRep_eq_one_of_not_in f cc hw) (fun t ⟨_, _, ht⟩ => ArtinGaloisProofs.DoubleCosetSumOperator.mem_supportedAtPlaceSubgroup_iff.2 ht.2)
    (fun t t' ⟨π, hπ, ht⟩ ⟨π', hπ', ht'⟩ => ArtinGaloisProofs.DoubleCosetSumOperator.ratio_mem hw
      (fun π (j : Fin D.N) => if j.val < i.val + 1 then π else 1)
      (fun π π' h h' j => by
        by_cases hj : j.val < i.val + 1
        · simp only [hj, if_true]; exact ⟨ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne h, ArtinGaloisProofs.DoubleCosetSumOperator.unif_ratio h h'⟩
        · simp [hj])
      hπ hπ' ht ht')
  exact ⟨ψ, fun π hπ t ht => hψ t ⟨π, hπ, ht⟩⟩

theorem coefficientRep_comm_uOperator (w : RamanujanSelberg.Pl D.K) (π : w.adicCompletion D.K) (hπ : π ≠ 0) (t : FiniteAdelicGL₁₁ D)
    (ht : IsLocAt D w (Matrix.diagonal (ArtinGaloisProofs.UOperatorCommutation.zd w π)) t) :
    ArtinGaloisProofs.UOperatorCommutation.Comm D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) t (zF W0 w π) := by
  intro u hu v
  unfold twistedLevelRepAtPoint₂ twRep
  split_ifs with hact
  · show zF W0 w π (twAct (DescendedBasicLattice c W0) (Ql B.p) (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => invNebentypusAtPoint f u.1) u v) =
      twAct (DescendedBasicLattice c W0) (Ql B.p) (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => invNebentypusAtPoint f u.1) ⟨_, hu⟩ (zF W0 w π v)
    unfold zF
    split_ifs with hp
    swap
    · simp
    by_cases hpres : ∀ u : LevelSubgroup D n cc, ∀ x ∈ DescendedBasicLattice c W0, WeylModulePadicRepresentation (WFb W0) (pPart D u.1) x ∈ DescendedBasicLattice c W0
    · have hε : invNebentypusAtPoint f (t * u * t⁻¹) = invNebentypusAtPoint f u := invNebentypusAtPoint_congr₃ f _ _ (ArtinGaloisProofs.UOperatorCommutation.blockDet_localComponent_conj_diagonal hπ ht u)
      have hz : Classical.epsilon (IsUniformiserDiagonalElement ⟨w, hp⟩ π) = pPart D t :=
        ArtinGaloisProofs.UOperatorCommutation.isZ_unique (Classical.epsilon_spec ⟨_, ArtinGaloisProofs.UOperatorCommutation.isZ_pPart hp ht⟩) (ArtinGaloisProofs.UOperatorCommutation.isZ_pPart hp ht)
      exact ArtinGaloisProofs.UOperatorCommutation.comm_abs _ _ (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => invNebentypusAtPoint f u.1) u ⟨_, hu⟩ _ _ hpres hε
        (by show pPart D (t * u * t⁻¹) = _; rw [hz]; exact ArtinGaloisProofs.UOperatorCommutation.pPart_conj _ _) v
    · push Not at hpres
      obtain ⟨u0, x0, hx0, hnot⟩ := hpres
      have h0 : twAct (DescendedBasicLattice c W0) (Ql B.p) (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => invNebentypusAtPoint f u.1) u0 = 0 := by
        unfold twAct
        rw [dif_neg]
        exact fun h => hnot (h x0 hx0)
      have hall : ∀ m : LatticeScalarExtension W0 (c := c), m = 0 := fun m => by
        have := congrArg (fun F => F m) (hact.2 u0 u0⁻¹)
        simp only [mul_inv_cancel, hact.1, h0, zero_mul] at this
        simpa using this
      exact (hall _).trans (hall _).symm
  · rfl

theorem exU (w : RamanujanSelberg.Pl D.K) (π : w.adicCompletion D.K) (hπ : IsUnif π) :
    ∃ ψ, IsUpOperator D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) w π (zF W0 w π) ψ := by
  have hπ0 : π ≠ 0 := by
    intro h
    unfold IsUnif at hπ
    rw [h] at hπ
    simp only [map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  by_cases ht : ∃ t, IsLocAt D w (Matrix.diagonal (ArtinGaloisProofs.UOperatorCommutation.zd w π)) t
  · refine ⟨ArtinGaloisProofs.UOperatorCommutation.doubleCosetOperatorBy D _ _ ht.choose (zF W0 w π), hπ, fun t ht' => ?_⟩
    have e : t = ht.choose := ArtinGaloisProofs.UOperatorCommutation.locAt_unique ht' ht.choose_spec
    rw [e]
    exact ArtinGaloisProofs.UOperatorCommutation.isDoubleCosetOperatorOnReps_dop (coefficientRep_comm_uOperator f cc w π hπ0 _ ht.choose_spec)
  · exact ⟨0, hπ, fun t ht' => absurd ⟨t, ht'⟩ ht⟩

end ArtinGaloisProofs.CommutingOperatorsNebentypus
