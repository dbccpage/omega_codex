import Gln.AutomorphicForms.GeneralLinear.Proofs.SpinorGroup.RootElements.Membership

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology symmDiff

set_option linter.unusedSimpArgs false
noncomputable section
namespace GeneralLinearForms.Proofs₂.SpinorCoroots
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.SpinorGroup

variable {R : Type} [CommRing R] {n : ℕ} {d : Bool}

theorem isRoot_of_rootIndex (α : RadicalRoot d n) (b b' : Bool) :
    IsRoot₂ d (α.1.1, b) (if α.1.1 = α.1.2 then none else some (α.1.2, b')) := by
  split_ifs with h
  · have := α.2.resolve_left (by simp [h])
    simpa [IsRoot₂] using this.2
  · simpa [IsRoot₂] using Ne.symm h

theorem lc_sh (γ : Fin n → SpinorMatrix R n) (α : RadicalRoot d n) (y : R) :
    lc γ (sh (Pi.single α y)) = if α.1.1 = α.1.2 then y • γ α.1.1 else 0 := by
  split_ifs with h
  · have hd : d = true := (α.2.resolve_left (by simp [h])).2
    have : sh (Pi.single α y) = Pi.single α.1.1 y := by
      funext i
      simp only [sh, hd, dif_pos, Pi.single_apply]
      congr 1
      apply propext
      constructor
      · intro e; rw [← e]
      · intro e; apply Subtype.ext; apply Prod.ext
        · exact e
        · exact e.trans h
    rw [this, lc_single]
  · have : sh (Pi.single α y) = 0 := by
      funext i
      simp only [sh, Pi.zero_apply]
      split_ifs with hd
      · apply Pi.single_eq_of_ne
        intro e; apply h; rw [← e]
      · rfl
    rw [this, lc_zero]

theorem prod_one_add_single_smul (γ : Fin n → SpinorMatrix R n) (α : RadicalRoot d n) (y : R) :
    ((Finset.univ : Finset (RadicalRoot d n)).toList.map fun β => 1 + (Pi.single α y : RadicalRoot d n → R) β • (γ β.1.1 * γ β.1.2)).prod =
      1 + y • (γ α.1.1 * γ α.1.2) := by
  rw [list_prod_map_eq_ite_of_nodup _ α _ (Finset.nodup_toList _) (fun β _ hβ => by rw [Pi.single_eq_of_ne hβ, zero_smul, add_zero])]
  simp

theorem unipotent_single_eq_rootElement (hR : Rel R n) (hN : UnipotentElementProperties R n d) (α : RadicalRoot d n) (y : R) :
    nn (Pi.single α y) = ro (α.1.1, false) (if α.1.1 = α.1.2 then none else some (α.1.2, false)) y := by
  apply Units.ext
  rw [(hN.val _).1, (ro_val_and_inv_val_eq_one_add_smul hR _ _ (isRoot_of_rootIndex α false false) y).1, nM, lc_sh, prod_one_add_single_smul]
  split_ifs with h
  · rw [← h, (hR.ee α.1.1 α.1.1).2]
    simp [ga, gb]
  · simp [ga, gb]

theorem nb_single_eq_ro (hR : Rel R n) (hN : UnipotentElementProperties R n d) (α : RadicalRoot d n) (y : R) :
    nb (Pi.single α y) = ro (α.1.1, true) (if α.1.1 = α.1.2 then none else some (α.1.2, true)) (sg α y) := by
  apply Units.ext
  rw [(hN.nb _).1, (ro_val_and_inv_val_eq_one_add_smul hR _ _ (isRoot_of_rootIndex α true true) _).1, lc_sh, prod_one_add_single_smul]
  split_ifs with h
  · rw [← h, (hR.ff α.1.1 α.1.1).2]
    simp [ga, gb, sg, h, sub_eq_add_neg]
  · simp [ga, gb, sg, h]

theorem f_T (hM : LeviEmbeddingProperties R n) (t : Fin n → Rˣ) (k : Fin n) :
    fM R k * (lv (dg t)).val = (t k).val • ((lv (dg t)).val * fM R k) := by
  have := ((hM.cj (dg t) (Pi.single k 1)).2).1
  have e : (Pi.single k 1 : Fin n → R) ᵥ* (dg t).val = Pi.single k (t k).val := by
    funext j
    show ((Pi.single k 1 : Fin n → R) ᵥ* diagonal fun i => (t i).val) j = _
    rw [vecMul_diagonal]
    by_cases hj : j = k
    · subst hj; simp
    · simp [Pi.single_eq_of_ne hj]
  rw [e, lc_single, lc_single, one_smul, mul_smul_comm] at this
  exact this

theorem X_T (hM : LeviEmbeddingProperties R n) (t : Fin n → Rˣ) (α : RadicalRoot d n) :
    (ga R (α.1.1, true) * gb R (if α.1.1 = α.1.2 then none else some (α.1.2, true))) * (lv (dg t)).val =
      (if α.1.1 = α.1.2 then t α.1.1 else t α.1.1 * t α.1.2).val •
        ((lv (dg t)).val * (ga R (α.1.1, true) * gb R (if α.1.1 = α.1.2 then none else some (α.1.2, true)))) := by
  split_ifs with h
  · simp only [ga, gb, Option.elim, if_true]
    rw [mul_assoc, ← ((hM.cj (dg t) 0).2).2, ← mul_assoc, f_T hM, smul_mul_assoc, mul_assoc]
  · simp only [ga, gb, Option.elim, if_true]
    rw [mul_assoc, f_T hM, mul_smul_comm, ← mul_assoc, f_T hM, smul_mul_assoc, smul_smul, mul_assoc, Units.val_mul,
      mul_comm (t α.1.2).val]

theorem rootSign_mul (α : RadicalRoot d n) (c y : R) : sg α (c * y) = sg α y * c := by
  simp only [sg]; split_ifs <;> ring

theorem oppositeUnipotent_single_mul_torus (hR : Rel R n) (hM : LeviEmbeddingProperties R n) (hN : UnipotentElementProperties R n d) (t : Fin n → Rˣ) (α : RadicalRoot d n) (y : R) :
    nb (Pi.single α y) * lv (dg t) =
      lv (dg t) * nb (Pi.single α ((if α.1.1 = α.1.2 then t α.1.1 else t α.1.1 * t α.1.2).val * y)) := by
  apply Units.ext
  rw [nb_single_eq_ro hR hN, nb_single_eq_ro hR hN, Units.val_mul, Units.val_mul, (ro_val_and_inv_val_eq_one_add_smul hR _ _ (isRoot_of_rootIndex α true true) _).1,
    (ro_val_and_inv_val_eq_one_add_smul hR _ _ (isRoot_of_rootIndex α true true) _).1, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, X_T hM, mul_smul_comm,
    smul_smul, rootSign_mul]

end GeneralLinearForms.Proofs₂.SpinorCoroots
