import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.BaseChange.MonomialFractions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.BaseChange.BaseField

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem exists_mvPolynomial_eval_eq_of_mem_adjoin (S : W4Base p Cp G) {a : Cp}
    (ha : a ∈ Subring.closure ((S.C : Set Cp) ∪ Set.range fun i : Fin S.m2 => S.y (Fin.natAdd S.d i))) :
    ∃ A : MvPolynomial (Fin S.m2) Cp, (∀ J, A.coeff J ∈ S.C) ∧
      MvPolynomial.eval (fun i => S.y (Fin.natAdd S.d i)) A = a := by
  classical
  induction ha using Subring.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨l, rfl⟩
    · refine ⟨MvPolynomial.C x, fun J => ?_, MvPolynomial.eval_C _⟩
      rw [CompatibilityTheory.MvPolynomial.coeff_C]; split_ifs
      · exact hx
      · exact zero_mem _
    · refine ⟨MvPolynomial.X l, fun J => ?_, by simp⟩
      rw [CompatibilityTheory.MvPolynomial.coeff_X]; split_ifs
      · exact one_mem _
      · exact zero_mem _
  | zero => exact ⟨0, fun J => by simp, by simp⟩
  | one => exact ⟨1, fun J => by rw [CompatibilityTheory.MvPolynomial.coeff_one]; split_ifs <;> simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨A, hA, rfl⟩ := hx
    obtain ⟨B, hB, rfl⟩ := hy
    exact ⟨A + B, fun J => by rw [CompatibilityTheory.MvPolynomial.coeff_add]; exact add_mem (hA J) (hB J), by simp⟩
  | neg x _ hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact ⟨-A, fun J => by rw [CompatibilityTheory.MvPolynomial.coeff_neg]; exact neg_mem (hA J), by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨A, hA, rfl⟩ := hx
    obtain ⟨B, hB, rfl⟩ := hy
    refine ⟨A * B, fun J => ?_, by simp⟩
    rw [CompatibilityTheory.MvPolynomial.coeff_mul]
    exact sum_mem fun q _ => mul_mem (hA _) (hB _)


theorem monomial_formula_of_coeff_mem_adjoin (S : W4Base p Cp G) (hmono : S.taAreMonomialVariables) :
    monomialNormFormulaOn S
      (Subring.closure ((S.C : Set Cp) ∪ Set.range fun i : Fin S.m2 => S.y (Fin.natAdd S.d i))) := by
  classical
  intro P hP
  set x : Fin S.d → Cp := fun i => S.ta i.succ with hx
  set ρ : (Fin S.d →₀ ℕ) → ℝ := fun I => ∏ i, ‖S.ta i.succ‖ ^ (I i) with hρ
  choose A hAC hAev using fun I => exists_mvPolynomial_eval_eq_of_mem_adjoin S (hP I)
  have hinj : Function.Injective (Fin.castAdd S.m2 : Fin S.d → Fin (S.d + S.m2)) :=
    Fin.castAdd_injective _ _
  have hinj' : Function.Injective (Fin.natAdd S.d : Fin S.m2 → Fin (S.d + S.m2)) :=
    Fin.natAdd_injective _ _
  have hcn : ∀ (i : Fin S.d) (j : Fin S.m2), Fin.castAdd S.m2 i ≠ Fin.natAdd S.d j := by
    intro i j h
    have := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    have := i.isLt
    omega
  have he_c : ∀ (I : Fin S.d →₀ ℕ) i, (I.mapDomain (Fin.castAdd S.m2)) (Fin.castAdd S.m2 i) = I i :=
    fun I i => Finsupp.mapDomain_apply_of_injective hinj I i
  have he_n : ∀ (I : Fin S.d →₀ ℕ) j, (I.mapDomain (Fin.castAdd S.m2)) (Fin.natAdd S.d j) = 0 := by
    intro I j
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨i, hi⟩
    exact hcn i j hi
  have he'_n : ∀ (J : Fin S.m2 →₀ ℕ) j, (J.mapDomain (Fin.natAdd S.d)) (Fin.natAdd S.d j) = J j :=
    fun J j => Finsupp.mapDomain_apply_of_injective hinj' J j
  have he'_c : ∀ (J : Fin S.m2 →₀ ℕ) i, (J.mapDomain (Fin.natAdd S.d)) (Fin.castAdd S.m2 i) = 0 := by
    intro J i
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨j, hj⟩
    exact hcn i j hj.symm
  set R : MvPolynomial (Fin (S.d + S.m2)) Cp := ∑ I ∈ P.support,
    MvPolynomial.monomial (I.mapDomain (Fin.castAdd S.m2)) (1 : Cp) *
      MvPolynomial.rename (Fin.natAdd S.d) (A I) with hR
  have hRcoeff : ∀ K, R.coeff K = ∑ I ∈ P.support,
      if I.mapDomain (Fin.castAdd S.m2) ≤ K then
        (MvPolynomial.rename (Fin.natAdd S.d) (A I)).coeff (K - I.mapDomain (Fin.castAdd S.m2))
      else 0 := by
    intro K
    rw [hR, CompatibilityTheory.MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [CompatibilityTheory.MvPolynomial.coeff_monomial_mul', one_mul]
  have hrenC : ∀ I K, (MvPolynomial.rename (Fin.natAdd S.d) (A I)).coeff K ∈ S.C := by
    intro I K
    by_cases hK : ∃ J : Fin S.m2 →₀ ℕ, J.mapDomain (Fin.natAdd S.d) = K
    · obtain ⟨J, rfl⟩ := hK
      rw [CompatibilityTheory.MvPolynomial.coeff_rename_mapDomain _ hinj']
      exact hAC I J
    · push_neg at hK
      rw [CompatibilityTheory.MvPolynomial.coeff_rename_eq_zero _ _ _ fun u hu => absurd hu (hK u)]
      exact zero_mem _
  have hRC : ∀ K, R.coeff K ∈ S.C := by
    intro K
    rw [hRcoeff]
    refine sum_mem fun I _ => ?_
    split_ifs
    · exact hrenC I _
    · exact zero_mem _
  have hAev' : ∀ I, MvPolynomial.eval S.y (MvPolynomial.rename (Fin.natAdd S.d) (A I)) =
      P.coeff I := by
    intro I
    rw [MvPolynomial.eval_rename]
    exact hAev I
  have hRev : MvPolynomial.eval S.y R = MvPolynomial.eval x P := by
    rw [hR, map_sum, CompatibilityTheory.MvPolynomial.eval_eq' x P]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [map_mul, hAev', MvPolynomial.eval_monomial, one_mul,
      Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hx, hmono i]
  have hρ0 : ∀ I, 0 ≤ ρ I := fun I => Finset.prod_nonneg fun i _ => pow_nonneg (norm_nonneg _) _
  have hnx : ∀ (I : Fin S.d →₀ ℕ) (c : Cp), ‖c * ∏ i, x i ^ I i‖ = ‖c‖ * ρ I := fun I c => by
    rw [norm_mul, norm_prod]; simp only [norm_pow, hx, hρ]
  have hbdd : BddAbove (Set.range fun I => ‖P.coeff I‖ * ρ I) :=
    AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.bddAbove_range_of_eq_zero_off_finset _ P.support (fun I => mul_nonneg (norm_nonneg _) (hρ0 I))
      fun I hI => by rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.mp hI, norm_zero, zero_mul]
  have hyn : ∀ K : Fin (S.d + S.m2) →₀ ℕ, 0 ≤ ∏ i, ‖S.y i‖ ^ (K i) := fun K =>
    Finset.prod_nonneg fun i _ => pow_nonneg (norm_nonneg _) _
  have hbddR : BddAbove (Set.range fun K => ‖R.coeff K‖ * ∏ i, ‖S.y i‖ ^ (K i)) :=
    AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.bddAbove_range_of_eq_zero_off_finset _ R.support (fun K => mul_nonneg (norm_nonneg _) (hyn K))
      fun K hK => by rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.mp hK, norm_zero, zero_mul]
  show ‖MvPolynomial.eval x P‖ = ⨆ I, ‖P.coeff I‖ * ρ I
  apply le_antisymm
  ·
    rw [CompatibilityTheory.MvPolynomial.eval_eq' x P]
    obtain ⟨I, -, hI⟩ := IsUltrametricDist.exists_norm_finsetSum_le P.support
      (fun I => P.coeff I * ∏ i, x i ^ I i)
    exact hI.trans ((hnx I _).le.trans (le_ciSup hbdd I))
  ·
    rw [← hRev, S.y_monomialC R hRC]
    refine ciSup_le fun I0 => ?_
    have hsup0 : 0 ≤ ⨆ K, ‖R.coeff K‖ * ∏ i, ‖S.y i‖ ^ (K i) :=
      (mul_nonneg (norm_nonneg _) (hyn 0)).trans (le_ciSup hbddR 0)
    by_cases hI0 : I0 ∈ P.support
    swap
    · rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.mp hI0, norm_zero, zero_mul]; exact hsup0
    have hmA := S.y_monomialC _ (hrenC I0)
    rw [hAev'] at hmA
    show ‖P.coeff I0‖ * ρ I0 ≤ _
    rw [hmA, Real.iSup_mul_of_nonneg (hρ0 I0)]
    refine ciSup_le fun K => ?_
    by_cases hK : ∃ J : Fin S.m2 →₀ ℕ, J.mapDomain (Fin.natAdd S.d) = K
    swap
    · push_neg at hK
      (first | (unfold MvPolynomial.coeff at *; (
      rw [CompatibilityTheory.MvPolynomial.coeff_rename_eq_zero _ _ _ fun u hu => absurd hu (hK u), norm_zero,
        zero_mul, zero_mul])) | ((repeat rewrite [← MvPolynomial.coeff]); (
      rw [CompatibilityTheory.MvPolynomial.coeff_rename_eq_zero _ _ _ fun u hu => absurd hu (hK u), norm_zero,
        zero_mul, zero_mul])) | ((first | rewrite [CompatibilityTheory.MvPolynomial.coeff_rename_eq_zero _ _ _ fun u hu => absurd hu (hK u)] | (unfold MvPolynomial.coeff; rewrite [CompatibilityTheory.MvPolynomial.coeff_rename_eq_zero _ _ _ fun u hu => absurd hu (hK u)]) | ((repeat rewrite [← MvPolynomial.coeff]); rewrite [CompatibilityTheory.MvPolynomial.coeff_rename_eq_zero _ _ _ fun u hu => absurd hu (hK u)]) | (have hh_ := CompatibilityTheory.MvPolynomial.coeff_rename_eq_zero _ _ _ fun u hu => absurd hu (hK u); unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | (have hh_ := @CompatibilityTheory.MvPolynomial.coeff_rename_eq_zero _ _ _ fun u hu => absurd hu (hK u); unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | erw [CompatibilityTheory.MvPolynomial.coeff_rename_eq_zero _ _ _ fun u hu => absurd hu (hK u)] | simp only [CompatibilityTheory.MvPolynomial.coeff_rename_eq_zero _ _ _ fun u hu => absurd hu (hK u)] | skip); (first | rewrite [norm_zero] | (unfold MvPolynomial.coeff; rewrite [norm_zero]) | ((repeat rewrite [← MvPolynomial.coeff]); rewrite [norm_zero]) | (have hh_ := norm_zero; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | (have hh_ := @norm_zero; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | erw [norm_zero] | simp only [norm_zero] | skip); (first | rewrite [zero_mul] | (unfold MvPolynomial.coeff; rewrite [zero_mul]) | ((repeat rewrite [← MvPolynomial.coeff]); rewrite [zero_mul]) | (have hh_ := zero_mul; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | (have hh_ := @zero_mul; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | erw [zero_mul] | simp only [zero_mul] | skip); (first | rewrite [zero_mul] | (unfold MvPolynomial.coeff; rewrite [zero_mul]) | ((repeat rewrite [← MvPolynomial.coeff]); rewrite [zero_mul]) | (have hh_ := zero_mul; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | (have hh_ := @zero_mul; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | erw [zero_mul] | simp only [zero_mul] | skip); (try with_reducible rfl)))
      exact hsup0
    obtain ⟨J, rfl⟩ := hK
    set K' := I0.mapDomain (Fin.castAdd S.m2) + J.mapDomain (Fin.natAdd S.d) with hK'
    have hcoeffK' : R.coeff K' = (A I0).coeff J := by
      rw [hRcoeff, Finset.sum_eq_single I0]
      · rw [if_pos (le_add_right le_rfl), hK', add_tsub_cancel_left,
          CompatibilityTheory.MvPolynomial.coeff_rename_mapDomain _ hinj']
      · intro I _ hne
        split_ifs with hle
        · refine CompatibilityTheory.MvPolynomial.coeff_rename_eq_zero _ _ _ fun u hu => ?_
          exfalso
          apply hne
          ext i
          have h1 := congrArg (fun F : Fin (S.d + S.m2) →₀ ℕ => F (Fin.castAdd S.m2 i)) hu
          simp only [Finsupp.tsub_apply, hK', Finsupp.add_apply, he_c, he'_c] at h1
          have h2 := hle (Fin.castAdd S.m2 i)
          simp only [hK', Finsupp.add_apply, he_c, he'_c] at h2
          omega
        · rfl
      · intro h; exact absurd hI0 h
    have hprod : ∏ i, ‖S.y i‖ ^ (K' i) =
        (∏ i, ‖S.y i‖ ^ ((J.mapDomain (Fin.natAdd S.d)) i)) * ρ I0 := by
      rw [Fin.prod_univ_add, Fin.prod_univ_add]
      simp only [hK', Finsupp.add_apply, he_c, he_n, he'_c, he'_n, add_zero, zero_add, pow_zero,
        Finset.prod_const_one, one_mul]
      rw [mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hmono i]
    calc ‖(MvPolynomial.rename (Fin.natAdd S.d) (A I0)).coeff (J.mapDomain (Fin.natAdd S.d))‖ *
          (∏ i, ‖S.y i‖ ^ ((J.mapDomain (Fin.natAdd S.d)) i)) * ρ I0
        = ‖R.coeff K'‖ * ∏ i, ‖S.y i‖ ^ (K' i) := by
          rw [hcoeffK', hprod, CompatibilityTheory.MvPolynomial.coeff_rename_mapDomain _ hinj', mul_assoc]
      _ ≤ _ := le_ciSup hbddR K'

theorem monoOver_C1 (S : W4Base p Cp G) (hmono : S.taAreMonomialVariables) :
    TaMonomialOverSubfield S (closedGaussVariableField S) :=
  monoOver_closure S _ (monomialNormFormulaOn_frac S _ (monomial_formula_of_coeff_mem_adjoin S hmono))

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift
