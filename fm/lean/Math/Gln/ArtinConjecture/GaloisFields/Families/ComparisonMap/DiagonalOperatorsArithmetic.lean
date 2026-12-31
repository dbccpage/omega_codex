import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.HeckeOperators
import Gln.ArtinConjecture.GaloisFields.Families.ComparisonMap.DiagonalOperators
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain CategoryTheory
open scoped Classical
noncomputable section
open ArtinGalois.Fam
open DworkFamily.St (Ql)
open ArtinGalois.CohomologicalHeckeSystems (comp IsLoc IsProd)

open ArtinGaloisProofs.OperatorTransferNebentypus in
theorem ArtinGalois.Fam.phiMatchesTOperatorsAtPoint_holds : ArtinGalois.Fam.PhiMatchesTOperatorsAtPoint := by
  unfold ArtinGalois.Fam.PhiMatchesTOperatorsAtPoint
  intro B D c W0 n χ f hyp cc U' Uw hlev Mp _ _ σp k hk Φ hΦ
  obtain ⟨hP, hU, hle, -, -⟩ := hlev
  refine ⟨fun w j ϖ t ψ0 ψ hϖ hloc hψ0 hψ => ?_, fun w hwR kk plus ψ0 hψ0 j m hj emb hemb t ψ ht2 ht1 hψ => ?_⟩
  · obtain ⟨w, hw⟩ := w
    have ht : IsLocAt D w (Matrix.diagonal fun a : Fin D.N => if a.val < j.val + 1 then (ϖ : w.adicCompletion D.K) else 1) t := by
      refine locAt_of_comp ?_ fun w' hne => ?_
      · ext a b; rw [hloc a b w, Matrix.diagonal_apply]; simp
      · ext a b; rw [hloc a b w', dif_neg (fun h => hne h.1), Matrix.one_apply]
    have hP' : ¬ D.LiesAbovePlaceSet₂ D.P w := ArtinGaloisProofs.DoubleCosetSumOperator.notP hw
    have hR' : ¬ D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w := ArtinGaloisProofs.DoubleCosetSumOperator.notRn hw
    have hnp : ∀ wp : PlP D, wp.1 ≠ w := fun wp h => ArtinGaloisProofs.DoubleCosetSumOperator.p_not_mem_asIdeal hw (h ▸ wp.2)
    obtain ⟨Rs, hRs, hform, horb⟩ := reps_loc hP hU ht
      (fun i => by split_ifs; exacts [ϖ.ne_zero, one_ne_zero]) hle
      (fun u hu => ⟨1, fun _ => 1, ⟨by rw [map_one, Units.val_one, Matrix.diagonal_one], fun _ _ => map_one _⟩,
        (LevelSubgroup D n cc).one_mem, fun _ => one_ne_zero, fun h => absurd h hR'⟩) hP'
    have hT : ∀ x ∈ Rs, x * t⁻¹ ∈ LevelSubgroup D n cc := fun x hx => by
      obtain ⟨a, ha, -, rfl⟩ := hform x hx
      rw [mul_inv_cancel_right]; exact hle ha
    refine phi_comm hΦ hψ Rs (fun x g => ?_) (fun y hy => ?_) horb
    · rw [hψ0 (ϖ : w.adicCompletion D.K) hϖ t ht Rs hRs hT x g]
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [dif_pos (hT y hy)]
      obtain ⟨a, ha, ⟨ha1, hneb⟩, rfl⟩ := hform y hy
      have he : (⟨a * t * t⁻¹, hT _ hy⟩ : LevelSubgroup D n cc) = ⟨a, hle ha⟩ := Subtype.ext (mul_inv_cancel_right a t)
      rw [he]
      have : twistedLevelRepAtPoint₂ W0 f cc ⟨a, hle ha⟩ = 1 := by
        unfold twistedLevelRepAtPoint₂
        refine ArtinGaloisProofs.DoubleCosetSumOperator.twRep_triv _ _ _ _ ?_ ?_
        · funext wp
          show atW D wp.1 a = atW D wp.1 1
          rw [ha1 _ (hnp wp), map_one]
        · exact hneb.trans (invNebentypusAtPoint_one hP hU w).symm
      rw [this]; rfl
    · obtain ⟨a, ha, ⟨ha1, -⟩, rfl⟩ := hform y hy
      funext wp
      show atW D wp.1 (a * t) = 1
      rw [map_mul, ha1 _ (hnp wp), ht.2 _ (hnp wp), mul_one]
  · obtain ⟨k0, hk0, hpos⟩ : ∃ k0, (if plus then kk else B.b + 1 + kk) = k0 ∧
        IsPosK D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) w k0 (monoidActionAtPoint W0 f) ψ0 := by
      cases plus
      · exact ⟨_, by simp, hψ0.2⟩
      · exact ⟨_, by simp, hψ0.2⟩
    rw [hk0] at ht1
    have ht := locAt_of_comp ht1 ht2
    have htG : ArtinGaloisProofs.AuxiliaryPlaceOperator.Good D w k0 t := ⟨m, j, hj, emb, hemb, ht⟩
    obtain ⟨i0, hi0⟩ := ArtinGaloisProofs.AuxiliaryPlaceOperator.rn_above hwR
    obtain ⟨Rs, hRs, hform, horb⟩ := reps_loc hP hU ht
      (fun i => by
        split_ifs
        exacts [ArtinGaloisProofs.AuxiliaryPlaceOperator.unif_ne emb, inv_ne_zero (ArtinGaloisProofs.AuxiliaryPlaceOperator.unif_ne emb), one_ne_zero]) hle
      (fun u hu => by
        obtain ⟨d, ε, h1, h2, h3, h4⟩ := ex_d hwR hu
        exact ⟨d, ε, h1, h2, h3, fun _ => h4⟩) (ArtinGaloisProofs.AuxiliaryPlaceOperator.not_P hi0)
    refine phi_comm hΦ hψ Rs (fun x g => ?_) (fun y hy => ?_) horb
    · rw [hpos m j hj emb hemb t ht Rs hRs x g]
      refine Finset.sum_congr rfl fun y hy => ?_
      obtain ⟨a, ha, ⟨ha1, hneb⟩, rfl⟩ := hform y hy
      exact (monoidActionAtPoint_mul_eq_self hwR htG (hle ha) ha1 hneb _).2
    · obtain ⟨a, ha, ⟨ha1, hneb⟩, rfl⟩ := hform y hy
      exact (monoidActionAtPoint_mul_eq_self (W0 := W0) hwR htG (hle ha) ha1 hneb 0).1
