import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Gluing.Scaling
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.MirabolicTranslates.FourierCoefficients

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.GluingReduction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.IwahoriBlockMatrices (mk mk_mul mk_one ext2 col_val eta mk_cc mk_cl mk_lc blockMatrix_last_last)
open GeneralLinearForms.Proofs₂.GluingScaling (gv_rat_col)
open GeneralLinearForms.Proofs₂.MirabolicFourierCoefficients (norm_sum_le_of_forall_norm_le₅)

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem col_add {R : Type} [CommRing R] (a b : Fin m → R) : (RankinSelbergDefinitions.col m a : GL (Fin (m + 1)) R) * RankinSelbergDefinitions.col m b = RankinSelbergDefinitions.col m (a + b) := by
  apply Units.ext
  rw [Units.val_mul, col_val, col_val, col_val, mk_mul]
  congr 1 <;> simp [add_comm]

theorem col_mem (C : AdelicGLComponentProperties k (m + 1)) (u : Pl k) (w : Fin m → u.adicCompletion k) (hw : ∀ a, ‖w a‖ ≤ 1) : (RankinSelbergDefinitions.col m w : GL (Fin (m + 1)) _) ∈ KO u (m + 1) := by
  have ent1 : ∀ (b : Fin m → u.adicCompletion k), (∀ a, ‖b a‖ ≤ 1) → ∀ i j, ‖(mk 1 b 0 1 : Matrix (Fin (m + 1)) (Fin (m + 1)) _) i j‖ ≤ 1 := by
    intro b hb i j
    refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp
    · simp
    · simpa using hb i'
    · simp only [mk_cc, Matrix.one_apply]; split_ifs <;> simp
  refine (C.ko u _).2 fun i j => ⟨?_, ?_⟩
  · rw [col_val]; exact ent1 _ hw i j
  · show ‖((RankinSelbergDefinitions.col m w : GL (Fin (m + 1)) _)⁻¹).val i j‖ ≤ 1
    rw [GeneralLinearForms.Proofs₂.MirabolicCongruenceInvariance.col_inv, col_val]
    exact ent1 _ (fun a => by rw [Pi.neg_apply, norm_neg]; exact hw a) i j

theorem ex_min {ι : Type} (s : Finset ι) (g : ι → ℝ) (h : ∀ i ∈ s, 0 < g i) : ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ s, ε ≤ g i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a s _ ih =>
    obtain ⟨ε, h0, h1⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    refine ⟨min ε (g a), lt_min h0 (h a (Finset.mem_insert_self _ _)), fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h1 i hi)

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ChineseRemainderAtPlaces → PrimitiveLastRowDecomposition → St_blk → St_red := by
  intro hbas hcmp hcrt hpk hblk k _ _ m T M y hy
  have hb := hbas k
  have C := hcmp k (m + 1)
  have hdec : ∀ u : Pl k, ∃ (b : Fin m → u.adicCompletion k) (h : GL (Fin m) (u.adicCompletion k)), (u ∉ T → ∃ κ ∈ KO u (m + 1), gv u y = RankinSelbergDefinitions.col m b * up m.le_succ h * κ) ∧
      (gv u y ∈ KO u (m + 1) → b = 0 ∧ h = 1) := by
    intro u
    by_cases hK : gv u y ∈ KO u (m + 1)
    · exact ⟨0, 1, fun _ => ⟨gv u y, hK, by
        have : (RankinSelbergDefinitions.col m (0 : Fin m → u.adicCompletion k) : GL (Fin (m + 1)) _) = 1 := by
          apply Units.ext; rw [col_val, Units.val_one, mk_one]
        rw [this, map_one, one_mul, one_mul]⟩, fun _ => ⟨rfl, rfl⟩⟩
    · by_cases hu : u ∈ T
      · exact ⟨0, 1, fun h => absurd hu h, fun h => absurd h hK⟩
      · obtain ⟨b, h, κ, hκ, e⟩ := hpk k u m (gv u y) (by rw [hy u hu, Units.val_one, map_one, norm_one])
        exact ⟨b, h, fun _ => ⟨κ, hκ, e⟩, fun h' => absurd h' hK⟩
  choose b h hd1 hd2 using hdec
  have hfin : {u : Pl k | ¬ gv u y ∈ KO u (m + 1)}.Finite := C.ae y
  let H : Pl k → ℝ := fun u => ∑ i, ∑ j, ‖(h u)⁻¹.val i j‖
  have hH0 : ∀ u, 0 ≤ H u := fun u => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
  have hHle : ∀ u i j, ‖(h u)⁻¹.val i j‖ ≤ H u := fun u i j =>
    (Finset.single_le_sum (f := fun j => ‖(h u)⁻¹.val i j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, ‖(h u)⁻¹.val i j‖) (fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _) (Finset.mem_univ i))
  have hMpos : ∀ u, 0 < ‖pv u M.val‖ := fun u => norm_pos_iff.2 fun h0 => by
    have : pv u M.val * pv u (M⁻¹).val = 1 := by rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    rw [h0, zero_mul] at this; exact zero_ne_one this
  obtain ⟨ε, hε, hεle⟩ := ex_min (T ∪ hfin.toFinset) (fun u => min ‖pv u M.val‖ (1 / (1 + H u))) fun u _ => lt_min (hMpos u) (by have := hH0 u; positivity)
  choose β β1 β2 using fun a : Fin m => hcrt k (T ∪ hfin.toFinset) (fun u => if u ∈ T then 0 else -(b u a)) ε hε
  refine ⟨β, fun u hu a => ?_, fun u hu => ?_⟩
  · have := β1 a u (Finset.mem_union_left _ hu)
    rw [if_pos hu, sub_zero] at this
    exact this.trans ((hεle u (Finset.mem_union_left _ hu)).trans (min_le_left _ _))
  · obtain ⟨κ, hκ, e⟩ := hd1 u hu
    have hw : ∀ a, ‖((h u)⁻¹.val *ᵥ (cw u β + b u)) a‖ ≤ 1 := by
      intro a
      by_cases hF : u ∈ hfin.toFinset
      · have hs : ∀ j, ‖(cw u β + b u) j‖ ≤ 1 / (1 + H u) := fun j => by
          have := β1 j u (Finset.mem_union_right _ hF)
          rw [if_neg hu, sub_neg_eq_add] at this
          exact this.trans ((hεle u (Finset.mem_union_right _ hF)).trans (min_le_right _ _))
        refine norm_sum_le_of_forall_norm_le₅ hb u _ _ _ zero_le_one fun j _ => ?_
        rw [norm_mul]
        have h1 : 0 < 1 + H u := by have := hH0 u; linarith
        calc _ ≤ H u * (1 / (1 + H u)) := mul_le_mul (hHle u a j) (hs j) (norm_nonneg _) (hH0 u)
          _ ≤ 1 := by rw [mul_one_div, div_le_one h1]; linarith
      · have hK : gv u y ∈ KO u (m + 1) := by
          by_contra hc; exact hF (hfin.mem_toFinset.2 hc)
        obtain ⟨hb0, hh1⟩ := hd2 u hK
        rw [hb0, hh1, add_zero, inv_one, Units.val_one, one_mulVec]
        exact β2 a u fun h' => by
          rcases Finset.mem_union.1 h' with h' | h'
          · exact hu h'
          · exact hF h'
    refine ⟨h u, ?_⟩
    have e2 : (up m.le_succ (h u))⁻¹ * gv u (rat (RankinSelbergDefinitions.col m β) * y) = RankinSelbergDefinitions.col m ((h u)⁻¹.val *ᵥ (cw u β + b u)) * κ := by
      have e3 : RankinSelbergDefinitions.col m (cw u β) * (RankinSelbergDefinitions.col m (b u) * up m.le_succ (h u) * κ) = up m.le_succ (h u) * RankinSelbergDefinitions.col m ((h u)⁻¹.val *ᵥ (cw u β + b u)) * κ := by
        rw [← (hblk _ m (h u) 0 (cw u β + b u)).2.1, ← col_add]; simp only [mul_assoc]
      rw [map_mul, gv_rat_col, e, e3]
      group
    rw [e2]
    exact mul_mem (col_mem C u _ hw) hκ

end GeneralLinearForms.Proofs₂.GluingReduction
