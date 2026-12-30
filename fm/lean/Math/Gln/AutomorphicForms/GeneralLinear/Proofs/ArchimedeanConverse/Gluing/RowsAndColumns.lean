import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Gluing.Reduction
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Gluing.RowFunction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.GluingLastRowNorm
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.IwahoriBlockMatrices (mk mk_mul mk_one ext2 col_val eta mk_cc mk_cl mk_lc blockMatrix_last_last)
open GeneralLinearForms.Proofs₂.MirabolicBlockMatrices (row_val up_val lastRow_eq₂)
open GeneralLinearForms.Proofs₂.GluingScaling (gv_rat_col cong_col)
open GeneralLinearForms.Proofs₂.GluingReduction (col_mem)

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem row_inv {R : Type} [CommRing R] (x : Fin m → R) : (row x)⁻¹ = row (-x) := by
  rw [inv_eq_iff_mul_eq_one]
  apply Units.ext
  rw [Units.val_mul, row_val, row_val, mk_mul, Units.val_one, mk_one]
  congr 1 <;> simp

theorem map_row {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (b : Fin m → R) : GeneralLinearGroup.map f (row b) = row fun a => f (b a) := by
  apply Units.ext
  show (row b).val.map f = _
  rw [row_val, row_val]
  refine ext2 (fun a c => ?_) (fun a => ?_) (fun c => ?_) ?_ <;> simp [Matrix.map_apply, Matrix.one_apply]

theorem gv_rat_row (u : Pl k) (β : Fin m → k) : gv u (rat (row β)) = row (cw u β) := by
  show GeneralLinearGroup.map (pv u) (GeneralLinearGroup.map (algebraMap k (Ad k)) _) = _
  rw [map_row, map_row]; rfl

theorem norm_block_entry_le_one (u : Pl k) (b : Fin m → u.adicCompletion k) (hb : ∀ a, ‖b a‖ ≤ 1) (i j : Fin (m + 1)) : ‖(mk 1 0 b 1 : Matrix (Fin (m + 1)) (Fin (m + 1)) _) i j‖ ≤ 1 := by
  refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
  · simp
  · simpa using hb j'
  · simp
  · simp only [mk_cc, Matrix.one_apply]; split_ifs <;> simp

theorem row_mem (C : AdelicGLComponentProperties k (m + 1)) (u : Pl k) (w : Fin m → u.adicCompletion k) (hw : ∀ a, ‖w a‖ ≤ 1) : row w ∈ KO u (m + 1) := by
  refine (C.ko u _).2 fun i j => ⟨?_, ?_⟩
  · rw [row_val]; exact norm_block_entry_le_one u _ hw i j
  · show ‖((row w)⁻¹).val i j‖ ≤ 1
    rw [row_inv, row_val]
    exact norm_block_entry_le_one u _ (fun a => by rw [Pi.neg_apply, norm_neg]; exact hw a) i j

theorem cong_row (C : AdelicGLComponentProperties k (m + 1)) {T : Finset (Pl k)} {N : (Ad k)ˣ} (hN : ∀ u ∈ T, ‖pv u N.val‖ ≤ 1) {β : Fin m → k} (h : IsZeroModOn T N β) : Cong T N (rat (row β)) := by
  intro u hu
  rw [gv_rat_row]
  have hb : ∀ a, ‖cw u β a‖ ≤ ‖pv u N.val‖ := fun a => h u hu a
  refine ⟨row_mem C u _ fun a => (hb a).trans (hN u hu), fun i j => ?_⟩
  rw [row_val, mk_one]
  refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j <;> simp [Matrix.sub_apply, hb]

theorem small_neg₄ {T : Finset (Pl k)} {N : (Ad k)ˣ} {β : Fin m → k} (h : IsZeroModOn T N β) : IsZeroModOn T N (-β) := fun u hu a => by
  show ‖pv u (algebraMap k (Ad k) ((-β) a))‖ ≤ _
  rw [Pi.neg_apply, map_neg, map_neg, norm_neg]
  exact h u hu a

theorem column_expression_neg (u : Pl k) (β : Fin m → k) : cw u (-β) = -cw u β := by
  funext a
  show pv u (algebraMap k (Ad k) ((-β) a)) = -pv u (algebraMap k (Ad k) (β a))
  rw [Pi.neg_apply, map_neg, map_neg]

def HKh (T : Finset (Pl k)) (h : ∀ u : Pl k, GL (Fin m) (u.adicCompletion k)) (y : G k (m + 1)) : Prop := ∀ u ∉ T, ∃ κ ∈ KO u (m + 1), gv u y = up m.le_succ (h u) * κ

theorem mem_HK_of_hkh {T : Finset (Pl k)} {h} {y : G k (m + 1)} (hy : HKh T h y) : y ∈ LowerRankTimesMaximalCompact T := fun u hu => by
  obtain ⟨κ, hκ, e⟩ := hy u hu
  exact ⟨h u, by rw [e, inv_mul_cancel_left]; exact hκ⟩

theorem hkh_rat_row_mul (hblk : St_blk) (C : AdelicGLComponentProperties k (m + 1)) {T : Finset (Pl k)} {h} {y : G k (m + 1)} (hy : HKh T h y) (ρ : Fin m → k) (hρ : ∀ u ∉ T, ‖cw u ρ ᵥ* (h u).val‖ ≤ 1) : HKh T h (rat (row ρ) * y) := fun u hu => by
  obtain ⟨κ, hκ, e⟩ := hy u hu
  refine ⟨row (cw u ρ ᵥ* (h u).val) * κ, mul_mem (row_mem C u _ fun a => (norm_le_pi_norm _ a).trans (hρ u hu)) hκ, ?_⟩
  rw [map_mul, gv_rat_row, e, ← mul_assoc, (hblk _ m (h u) (cw u ρ) 0).1, mul_assoc]

theorem hkh_rat_col_mul (hblk : St_blk) (C : AdelicGLComponentProperties k (m + 1)) {T : Finset (Pl k)} {h} {y : G k (m + 1)} (hy : HKh T h y) (β : Fin m → k) (hβ : ∀ u ∉ T, ‖(h u)⁻¹.val *ᵥ cw u β‖ ≤ 1) : HKh T h (rat (RankinSelbergDefinitions.col m β) * y) := fun u hu => by
  obtain ⟨κ, hκ, e⟩ := hy u hu
  refine ⟨RankinSelbergDefinitions.col m ((h u)⁻¹.val *ᵥ cw u β) * κ, mul_mem (col_mem C u _ fun a => (norm_le_pi_norm _ a).trans (hβ u hu)) hκ, ?_⟩
  rw [map_mul, gv_rat_col, e, ← mul_assoc, (hblk _ m (h u) 0 (cw u β)).2.1, mul_assoc]

end GeneralLinearForms.Proofs₂.GluingLastRowNorm
