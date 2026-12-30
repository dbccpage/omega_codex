import Gln.ArtinConjecture.GaloisFields.Families.NaturalModels.TwistedBaseChange
set_option autoImplicit false
open CategoryTheory Matrix NumberField TensorProduct
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeightModuleCoefficientChange
open ArtinGalois.Fam
open DworkFamily.St (Ql)

theorem locAt {B : Base} {D : Datum B} (w : RamanujanSelberg.Pl D.K) (e : Fin D.N → w.adicCompletion D.K) (he : ∀ i, e i ≠ 0) :
    IsLocAt D w (Matrix.diagonal e) (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N (ArtinGaloisProofs.DoubleCosetLeftReps.dg e he)) :=
  ⟨by rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self, ArtinGaloisProofs.DoubleCosetLeftReps.diagonalUnit_val_eq_diagonal], fun _ h => ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne h _⟩

set_option maxHeartbeats 1600000 in
theorem twistedWeightOperatorsBaseChange_holds : TwistedWeightOperatorsBaseChange := by
  unfold TwistedWeightOperatorsBaseChange
  intro _ _ _ _ B D c W0 C _ _ χ f0 _ _ _ _ _ I _ _ _ W ε εA cc U Uw hD πU hπ
  letI := rangeCoefficientAlgebra f0
  intro ψTA ψUA hA R _ _ φR hφ ψT ψU hR
  obtain ⟨hT, -, -, -, hεA, -⟩ := hD
  rcases eps_mul_or_bot W f0 ε εA cc hT hεA with hm | hb
  swap
  · have hz : ∀ z : MaW D c (WeylModuleLattice (CoeffIntegerSubring c) W) R, z = 0 := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => rfl
      | tmul a v =>
        have hv : v = 0 := Subtype.ext ((Submodule.eq_bot_iff _).1 hb v v.2)
        rw [hv, TensorProduct.tmul_zero]
      | add x y hx hy => rw [hx, hy, add_zero]
    exact ⟨fun t y' y _ g => (hz _).trans (hz _).symm, fun w y' y _ g => (hz _).trans (hz _).symm⟩
  let act : LevelSubgroup D 0 cc → PadicGeneralLinearProduct D := fun u => pPart D u.1
  have h1 : εA (1 : LevelSubgroup D 0 cc).1 = 1 := by
    have e := hm 1 1
    simp only [mul_one] at e
    exact (mul_eq_left.1 e.symm)
  have HA := ArtinGaloisProofs.TwistedLevelAction.twIsAct_of (WeylModuleLattice (CoeffIntegerSubring c) W) f0.range act
    (fun u : LevelSubgroup D 0 cc => Units.map (RingHom.id f0.range).toMonoidHom (εA u.1)) hT.1
    (by funext w; simp [act, pPart]) (fun u v => pPart_mul u.1 v.1)
    (by rw [h1, map_one]) (fun u v => by rw [hm u v, map_mul])
  have hbc := twistedRep_latticeBaseChange W f0 φR hφ act (fun u : LevelSubgroup D 0 cc => Units.map (RingHom.id f0.range).toMonoidHom (εA u.1))
    (fun u : LevelSubgroup D 0 cc => Units.map φR.toMonoidHom (εA u.1)) (fun u => rfl) ⟨HA.2.1, HA.2.2⟩
  have h6 := ArtinGaloisProofs.LevelSubgroupCompactOpen.main D 0 cc
  have dct : ∀ (t : FiniteAdelicGL₁₁ D) (AA : Module.End f0.range (MaW D c (WeylModuleLattice (CoeffIntegerSubring c) W) f0.range))
      (AR : Module.End R (MaW D c (WeylModuleLattice (CoeffIntegerSubring c) W) R)), (∀ z, bcW W f0 φR hφ (AA z) = AR (bcW W f0 φR hφ z)) →
      ∀ ψA' ψR', IsDoubleCosetOperatorOnReps D (LevelSubgroup D 0 cc) (twistedLatticeRep W εA f0.range (RingHom.id f0.range) cc) t AA ψA' →
        IsDoubleCosetOperatorOnReps D (LevelSubgroup D 0 cc) (twistedLatticeRep W εA R φR cc) t AR ψR' →
        ∀ y' y, IsFunctionCoefficientChange W f0 εA cc φR hφ y' y →
          IsFunctionCoefficientChange W f0 εA cc φR hφ (ArtinGalois.Fam.Rep.fn D ψR' y') (ArtinGalois.Fam.Rep.fn D ψA' y) := by
    intro t AA AR hAA ψA' ψR' hA' hR' y' y hy g
    obtain ⟨Rs, hRs, hRt⟩ := ArtinGalois.Fam.repsEx_holds B D (LevelSubgroup D 0 cc) h6.2.1 h6.2.2 t
    rw [hR' Rs hRs hRt y' g, hA' Rs hRs hRt y g, latticeBaseChange_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hy (g * x)]
    split_ifs with h
    · simp only [LinearMap.comp_apply]
      rw [← hAA]
      exact (hbc ⟨_, h⟩ (AA (y.1 (g * x)))).symm
    · rw [LinearMap.zero_apply, LinearMap.zero_apply, latticeBaseChange_zero]
  refine ⟨fun t => ?_, fun w => ?_⟩
  · obtain ⟨π, hπ'⟩ := ArtinGaloisProofs.DoubleCosetLeftReps.exists_unif (D := D) t.1.1
    have hπ0 : π ≠ 0 := ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne hπ'
    have he : ∀ j : Fin D.N, (if j.val < t.2.val + 1 then π else 1) ≠ 0 := fun j => by
      split_ifs
      · exact hπ0
      · exact one_ne_zero
    have ht := locAt t.1.1 _ he
    exact dct _ LinearMap.id LinearMap.id (fun z => rfl) _ _ (hA.1 t.1 t.2 π hπ' _ ht) (hR.1 t.1 t.2 π hπ' _ ht)
  · have hπ0 : πU w ≠ 0 := ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne (hπ w)
    have he : ∀ i : Fin D.N, (if i = lastIndex₂ D then 1 else if Str D w.1 then πU w else (πU w)⁻¹) ≠ 0 := fun i => by
      split_ifs
      · exact one_ne_zero
      · exact hπ0
      · exact inv_ne_zero hπ0
    have ht := locAt w.1 _ he
    exact dct _ _ _ (fun z => latticeBaseChange_weightDiagonalAction W f0 φR hφ w.1 (πU w) z) _ _ ((hA.2 w).2 _ ht) ((hR.2 w).2 _ ht)

end ArtinGaloisProofs.WeightModuleCoefficientChange
