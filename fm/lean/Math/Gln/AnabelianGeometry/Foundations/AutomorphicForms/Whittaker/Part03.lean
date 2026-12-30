import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Whittaker.ConstantTermVanishing
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Whittaker.MirabolicSum
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2

theorem whittaker_column_of_parts : F1 → F1b → F2 → C0 → B0 → G0 → W1 := by
  intro f1 fb f2 c0 b0 g0 ka K Om _ _ _ _ gen K0 om ψ k fr N φ ⟨au, h0⟩
  have B := b0 ka K Om gen K0 om ψ (k + 1) fr 1
  have aN : IsLeftRightInvariantOfLevel (UpperUnitriangularSubgroup₂ _ K) N φ := au_mono_subgroup au (nk_le_mirabolicSubgroup.trans pm_eq_mirabolicSubgroup.ge)
  have c := fun g u => ((c0 ka K Om gen K0 om ψ _ fr N φ).2 (k + 1)).2 g u aN
  have F := f1 ka K Om gen K0 om ψ 0 fr (Fin (k + 1))
  have E := f2 ka K Om gen K0 om ψ 0 fr (Fin (k + 1))
  have aC := fun n γ => ((g0 ka K Om gen K0 om ψ n fr).2.1 γ).1
  have aB : ∀ {x : Fam ka K (k + 1)}, IsAdelicFamily x → IsAdelicFamily (bd x (1 : Fam ka K 1)) := fun p => (B _ 1 _ 1).2.1.2 ⟨p, aC 1 1⟩
  have mB : ∀ x y : Fam ka K (k + 1), bd (x * y) (1 : Fam ka K 1) = bd x 1 * bd y 1 := fun x y => by rw [← (B _ _ _ _).1, one_mul]
  have uC : ∀ {u : PlaceIndexedVector ka K (Fin (k + 1))}, AdV u → IsUnipotentTrivialColumns₃ (k + 1) (LastColumnUnipotent u) := fun h => by
    rw [lastColumnUnipotent_eq_uj_succ]; exact uc_uj_of_ad (c 1 _ (aC _ 1) fun _ => h _).2.1
  have sm : ∀ g, IsAdelicFamily g → IsInvariantModDivisorAndRational fun u => φ (LastColumnUnipotent u * g) := fun g hg => by
    obtain ⟨D, hD⟩ := (c g _ hg (isAdelicVector_const 0)).1
    refine ⟨D, fun u y a p q => ?_⟩
    simp only [lastColumnUnipotent_eq_uj_succ]
    exact hD _ (fun p => y (TruncatedRowIndex p)) _ (fun _ => p _) fun _ => q _
  have sm' : ∀ y g, IsAdelicFamily g → IsInvariantModDivisorAndRational fun u => φ (LastColumnUnipotent u * g) * pr om ψ (cV (-y)) u := fun y g hg =>
    ((F _ (sm g hg)).2.2.2.1 _ 0 (E.1 (-y)).1).2.1
  let C : (Fin (k + 1) → K) → Fam ka K (k + 1 + 1) → Om := fun y g => av fun u => φ (LastColumnUnipotent u * g) * pr om ψ (cV (-y)) u
  have Cx : ∀ y x g, AdV x → IsAdelicFamily g → C y (LastColumnUnipotent x * g) = pr om ψ (cV y) x * C y g := fun y x g hx hg => by
    have S : IsInvariantModDivisorAndRational fun u => φ (LastColumnUnipotent u * g) * pr om ψ (cV (-y)) u * pr om ψ (cV y) x :=
      ((F _ (sm' y g hg)).2.2.2.1 (fun _ => pr om ψ (cV y) x) 0 ⟨0, fun _ _ _ _ _ => rfl⟩).2.1
    rw [mul_comm (pr om ψ _ _), ← average_mul_const₂ f1 fr (sm' y g hg), ← (F _ S).2.2.2.2.1 x hx]
    simp only [C, mul_assoc, ← pr_neg_eq_pr_neg_add_mul_pr, lastColumnUnipotent_add]
  have Cg : ∀ y γ g, IsAdelicFamily g → C y (bd (cst γ : Fam ka K (k + 1)) (1 : Fam ka K 1) * g) = C (Matrix.vecMul y γ.val) g := fun y γ g hg => by
    refine ((F _ (sm' y _ (adelic_mul (aB (aC _ γ)) hg))).2.2.2.2.2 _ γ.val (Matrix.mulVec_surjective_iff_isUnit.2 γ.isUnit)).symm.trans
      (average_congr_adelic fun u hu => ?_)
    have := au.2 _ (adelic_mul (uC hu).1.1 hg) _ (blockUpperTriangularGL_zero_one_mem_pm γ) 1 fun _ => cong_one₂ _ _
    beta_reduce
    rw [pr_neg_sum_mul_eq_pr_neg_vecMul, ← this, mul_one, ← mul_assoc, ← mul_assoc, ← lastColumnUnipotent_mul_const_block]; rfl
  have Ck : ∀ y g h, IsAdelicFamily g → IsInPrincipalCongruenceLevel N h → C y (g * h) = C y g := fun y g h hg hh => average_congr_adelic fun u hu => by
    have := au.2 _ (adelic_mul (uC hu).1.1 hg) _ (one_mem _) h hh
    rw [← this, show (cst 1 : Fam ka K _) = 1 from rfl, one_mul, mul_assoc]
  have Cr : ∀ y g, IsAdelicFamily g → C y g = av fun w => φ (uj (k + 1) w * g) * pr om ψ (cV (-y)) fun i => w (LastColumnIndex i) := fun y g hg => by
    simp only [uj_eq_lastColumnUnipotent]
    exact (average_comp_injective f1 fr (sm' y g hg) (Function.LeftInverse.injective truncatedRowIndex_lastColumnIndex)).symm
  refine ⟨C (LastRowVector k K), fun g hg => ⟨?_, fun n hn => ?_, fun h => ?_, ?_⟩⟩
  · obtain ⟨N', l1, -, hN'⟩ := (((g0 ka K Om gen K0 om ψ _ fr).2.2 N au.1).2.2.1 g hg).2
    have A1 : IsLeftRightInvariantOfLevel (MirabolicSubgroup₃ k K) N' fun h : Fam ka K (k + 1) => C (LastRowVector k K) (bd h (1 : Fam ka K 1) * g) := ⟨au.1.trans l1, fun x hx γ hγ h hh => by
      have p := adelic_mul (aB hx) hg
      have e1 := Cg (LastRowVector k K) γ _ p
      rw [(mem_mirabolicSubgroup_iff _).1 (pm_eq_mirabolicSubgroup.le hγ)] at e1
      beta_reduce
      rw [← e1, ← Ck _ _ _ (adelic_mul (aB (aC _ γ)) p) (hN' _ (((B h 1 1 1).2.2.1 N').2 ⟨hh, fun _ => cong_one₂ _ _⟩)), mB, mB]
      congr 1; group⟩
    refine ⟨N', A1, fun j j0 jk x hx => ?_⟩
    have c3 := fun u => ((c0 ka K Om gen K0 om ψ _ fr N' _).2 j).2 x u (au_mono_subgroup A1 (nk_le_mirabolicSubgroup.trans pm_eq_mirabolicSubgroup.ge)) hx
    have ja : j ≤ k + 1 := by omega
    have p1 : ∀ z : PlaceIndexedVector ka K _, pr om ψ (cV (LastRowVector k K)) (fun i => UpperRightTruncation (k + 1) j z (LastColumnIndex i)) = 1 := fun z => pairing_const_eq_one_of_disjoint fun i => by
      by_cases e : i = Fin.last k
      · exact .inr (if_neg fun t => by have := t.1; simp [e, LastColumnIndex] at this; omega)
      · exact .inl (Pi.single_eq_of_ne e _)
    have p := adelic_mul (aB hx) hg
    rw [← ct_av_uj_mul_eq_zero g0 c0 f1 fb fr aN ja (h0 j j0 ja) p (e := fun w => pr om ψ (cV (-LastRowVector k K)) fun i => w (LastColumnIndex i))]
    · refine (average_comp_injective f1 fr (c3 _ (isAdelicVector_const 0)).1 ((Fin.castAdd_injective (k + 1) 1).prodMap (Fin.castAdd_injective (k + 1) 1))).symm.trans (average_congr_adelic fun v hv => ?_)
      beta_reduce
      rw [← Cr _ _ (adelic_mul (((c0 ka K Om gen K0 om ψ _ fr N φ).2 j).2 g v aN hg hv).2.1 p), uj_eq_uj_upperRightTruncation_mul_bd ja v, uj_eq_lastColumnUnipotent, mul_assoc,
        Cx _ _ _ (fun _ => adV_upperRightTruncation hv _) (adelic_mul (aB (c3 _ fun _ => hv _).2.1) p), p1, one_mul, mB, mul_assoc]
    · obtain ⟨D, hD⟩ := (E.1 (-LastRowVector k K)).1
      exact ⟨D, fun u y a p q => hD _ (fun i => y (LastColumnIndex i)) _ (fun _ => p _) fun _ => q _⟩
    · intro z w
      exact ((pr_neg_eq_pr_neg_add_mul_pr _ _ _).trans (by rw [p1 z, mul_one]; rfl)).symm
  · rw [unipotent_character_eq_pairing_lastRowVector hn, ← Cx _ _ _ (fun _ => entry_mem_adeles_of_isAdelicFamily hn.1.1 _ _) hg, ← uj_eq_lastColumnUnipotent fun p V => (n V).val p.1 p.2, ← eq_uj_of_uc hn le_rfl]
  · obtain ⟨u, hu, e⟩ := (F _ (sm' _ g hg)).2.1 h
    exact ⟨_, uC hu, left_ne_zero_of_mul e⟩
  · obtain ⟨e1, e2⟩ := E.2 _ (sm g hg)
    rw [lastColumnUnipotent_zero, one_mul] at e2
    simp only [Cg _ _ _ hg]
    rw [e2]
    refine finsum_eq_finsum_mirabolic_cosets (fun y => C y g) ?_ e1
    rw [Cr _ _ hg, ← h0 (k + 1) k.succ_pos le_rfl g hg]
    exact average_congr_adelic fun u _ => by rw [pairing_const_eq_one_of_disjoint fun _ => .inl (by simp), mul_one]
end PadicSections.G.FunctionFieldLanglands.B2
