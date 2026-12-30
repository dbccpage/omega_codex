import Gln.ArtinConjecture.GaloisFields.Families.HidaControl.IntegralFormControl
import Gln.ArtinConjecture.GaloisFields.Families.ControlTheorem.RestrictionLeftInverse
import Gln.ArtinConjecture.GaloisFields.Families.ControlTheorem.FiniteIndexLevels
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.DoubleCosetOperator
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ControlRestrictionClassicalLevel
open ArtinGalois.Fam
open DworkFamily.St (Ql)

variable {B : Base} {D : Datum B} {c : Coef B} {cc : ℕ} {lam : RegularWeightTuple D} {W : LowestWeightDataChoice D lam} {Lt : Submodule c.O (AmbientWeightTensorSpace W)}
  {ε : FiniteAdelicGL₁₁ D → (Ql B.p)ˣ} {U' : Subgroup (FiniteAdelicGL₁₁ D)}

lemma twAct_res (hle : U' ≤ LevelSubgroup D 0 cc) (hε : ∀ u ∈ U', ε u = 1) (u : U') :
    twAct Lt (Ql B.p) (fun u : U' => pPart D u.1) (fun _ => 1) u =
      twAct Lt (Ql B.p) (fun u : LevelSubgroup D 0 cc => pPart D u.1) (fun u => ε u.1) ⟨u.1, hle u.2⟩ := by
  unfold twAct
  simp only [hε u.1 u.2]

lemma isAct_res (hle : U' ≤ LevelSubgroup D 0 cc) (hε : ∀ u ∈ U', ε u = 1)
    (h : TwIsAct Lt (Ql B.p) (fun u : LevelSubgroup D 0 cc => pPart D u.1) (fun u => ε u.1)) :
    TwIsAct Lt (Ql B.p) (fun u : U' => pPart D u.1) (fun _ => 1) :=
  ⟨fun u => h.1 ⟨u.1, hle u.2⟩,
    (twAct_res hle hε 1).trans h.2.1,
    fun u v => (twAct_res hle hε (u * v)).trans ((h.2.2 ⟨u.1, hle u.2⟩ ⟨v.1, hle v.2⟩).trans
      (congrArg₂ (· * ·) (twAct_res hle hε u).symm (twAct_res hle hε v).symm))⟩

lemma rep_res (hle : U' ≤ LevelSubgroup D 0 cc) (hε : ∀ u ∈ U', ε u = 1)
    (h : TwIsAct Lt (Ql B.p) (fun u : LevelSubgroup D 0 cc => pPart D u.1) (fun u => ε u.1)) (u : U') :
    algebraicCoeffRepPadic D c U' Lt u = repCc D c cc Lt ε ⟨u.1, hle u.2⟩ := by
  show twRep Lt (Ql B.p) (fun u : U' => pPart D u.1) (fun _ => 1) u =
    twRep Lt (Ql B.p) (fun u : LevelSubgroup D 0 cc => pPart D u.1) (fun u => ε u.1) ⟨u.1, hle u.2⟩
  unfold twRep
  rw [dif_pos (isAct_res hle hε h).2, dif_pos h.2]
  exact twAct_res hle hε u

lemma top_commutes {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
    (hL : ArtinGalois.CuspidalCohomologyInputs.Lev D U' Uw {w | D.LiesAbovePlaceSet₂ D.S0 w}) (hle : U' ≤ LevelSubgroup D 0 cc)
    (he : ∀ u : U', algebraicCoeffRepPadic D c U' Lt u = repCc D c cc Lt ε ⟨u.1, hle u.2⟩) {w : RamanujanSelberg.Pl D.K}
    (hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ 0) w) (i : ℕ)
    (T : FuR D (LevelSubgroup D 0 cc) (repCc D c cc Lt ε) ⟶ FuR D (LevelSubgroup D 0 cc) (repCc D c cc Lt ε))
    (hT : IsTop D (LevelSubgroup D 0 cc) (repCc D c cc Lt ε) w i T) :
    ∃ T' : FuR D U' (algebraicCoeffRepPadic D c U' Lt) ⟶ FuR D U' (algebraicCoeffRepPadic D c U' Lt),
      IsTop D U' (algebraicCoeffRepPadic D c U' Lt) w i T' ∧ T ≫ incl hle he = incl hle he ≫ T' := by
  obtain ⟨T', hT'⟩ := ArtinGaloisProofs.DoubleCosetSumOperator.exists_isDoubleCosetOperatorOnReps (U := U') (ρ := algebraicCoeffRepPadic D c U' Lt)
      (Good := fun t => ∃ π, IsUnif π ∧ IsLocAt D w (Matrix.diagonal fun j => if j.val < i then π else 1) t)
      (ArtinGaloisProofs.DoubleCosetSumOperator.SupportedAtPlaceSubgroup D w)
      (fun u hu => ArtinGaloisProofs.DoubleCosetSumOperator.twRep_triv Lt (Ql B.p) (fun u : U' => pPart D u.1) (fun _ => 1)
        (ArtinGaloisProofs.DoubleCosetSumOperator.pPart_eq hw hu) rfl)
      (fun t ⟨_, _, ht⟩ => ArtinGaloisProofs.DoubleCosetSumOperator.mem_supportedAtPlaceSubgroup_iff.2 ht.2)
      (fun t t' ⟨π, hπ, ht⟩ ⟨π', hπ', ht'⟩ =>
        mem_of_local (cc := cc) hL hw
          (ArtinGaloisProofs.DoubleCosetSumOperator.ratio_mem hw (fun π (j : Fin D.N) => if j.val < i then π else 1)
            (fun π π' h h' j => by
              by_cases hj : j.val < i
              · simp only [hj, if_true]; exact ⟨ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne h, ArtinGaloisProofs.DoubleCosetSumOperator.unif_ratio h h'⟩
              · simp [hj])
            hπ hπ' ht ht')
          (fun w' hne => by
            rw [map_mul, map_inv, ht.2 w' hne, ht'.2 w' hne, inv_one, mul_one]; exact (Uw w').one_mem))
  refine ⟨T', fun π hπ t ht => hT' t ⟨π, hπ, ht⟩, ?_⟩
  obtain ⟨π, hπ⟩ := ArtinGaloisProofs.DoubleCosetLeftReps.exists_unif (D := D) w
  let e : Fin D.N → w.adicCompletion D.K := fun j => if j.val < i then π else 1
  have hd : IsUnit (Matrix.diagonal e) := by
    rw [Matrix.isUnit_diagonal, Pi.isUnit_iff]
    intro j
    by_cases hj : j.val < i <;> simp [e, hj, ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne hπ]
  have ht : IsLocAt D w (Matrix.diagonal e) (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N hd.unit) :=
    ⟨by rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self]; rfl, fun w' hne => ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne hne _⟩
  obtain ⟨Rs, hR', hR, hm⟩ := common_reps hL hle hw ht.2
  apply Rep.hom_ext
  ext f g
  change (Rep.fn D T f).1 g = (Rep.fn D T' ((incl hle he).hom.toLinearMap f)).1 g
  rw [hT π hπ _ ht Rs hR (fun x hx => hle (hm x hx)) f g, hT' _ ⟨π, hπ, ht⟩ Rs hR' hm]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [dif_pos (hle (hm x hx)), dif_pos (hm x hx), he ⟨_, hm x hx⟩]
  rfl

end ArtinGaloisProofs.ControlRestrictionClassicalLevel

open ArtinGalois.Fam in
theorem ArtinGalois.Fam.productLevelRestriction_holds : ArtinGalois.Fam.ProductLevelRestriction := by
  unfold ArtinGalois.Fam.ProductLevelRestriction
  rintro B D c cc lam W Lt ε U' Uw ⟨-, hact, hL, hle, hε⟩
  have hfin := ArtinGaloisProofs.ControlRestrictionClassicalLevel.quot_finite (cc := cc) hL
  have he := ArtinGaloisProofs.ControlRestrictionClassicalLevel.rep_res hle hε hact
  refine ⟨ArtinGaloisProofs.ControlRestrictionClassicalLevel.isAct_res hle hε hact, fun i => ⟨ArtinGaloisProofs.ControlRestrictionClassicalLevel.hMap (ArtinGaloisProofs.ControlRestrictionClassicalLevel.incl hle he) i,
    ArtinGaloisProofs.ControlRestrictionClassicalLevel.hMap_inj hle he i, fun w j T hT => ?_⟩⟩
  obtain ⟨T', h1, h2⟩ := ArtinGaloisProofs.ControlRestrictionClassicalLevel.top_commutes hL hle he w.2 (j.val + 1) T hT
  exact ⟨T', h1, fun x => ArtinGaloisProofs.ControlRestrictionClassicalLevel.hMap_comm h2 i x⟩
