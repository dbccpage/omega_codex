import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.MonomialValuationFormula
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.BaseChange.BaseField
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.BaseChange.MonomialJoint

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.TranslationAbsoluteValues

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def monomialNormFormula (S : W4Base p Cp G) (A : Set Cp) : Prop :=
  ∀ P : MvPolynomial (Fin S.d) Cp, (∀ I, P.coeff I ∈ A) →
    ‖MvPolynomial.eval (fun i => S.y (Fin.castAdd S.m2 i)) P‖ =
      ⨆ I, ‖P.coeff I‖ * ∏ i, ‖S.y (Fin.castAdd S.m2 i)‖ ^ (I i)

theorem monomialNormFormula_closure (S : W4Base p Cp G) (C0 : Subfield Cp)
    (h : monomialNormFormula S C0) : monomialNormFormula S C0.topologicalClosure := by
  classical
  intro P hP
  set x : Fin S.d → Cp := fun i => S.y (Fin.castAdd S.m2 i) with hx
  set ρ : (Fin S.d →₀ ℕ) → ℝ := fun I => ∏ i, ‖S.y (Fin.castAdd S.m2 i)‖ ^ (I i) with hρ
  have hρ0 : ∀ I, 0 ≤ ρ I := fun I => Finset.prod_nonneg fun i _ => pow_nonneg (norm_nonneg _) _
  have hnx : ∀ (I : Fin S.d →₀ ℕ) (c : Cp), ‖c * ∏ i, x i ^ I i‖ = ‖c‖ * ρ I := fun I c => by
    rw [norm_mul, norm_prod]; simp only [norm_pow, hx, hρ]
  have hbdd : ∀ Q : MvPolynomial (Fin S.d) Cp,
      BddAbove (Set.range fun I => ‖Q.coeff I‖ * ρ I) := fun Q =>
    AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.bddAbove_range_of_eq_zero_off_finset _ Q.support (fun I => mul_nonneg (norm_nonneg _) (hρ0 I))
      fun I hI => by rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.mp hI, norm_zero, zero_mul]
  have hev : ∀ Q : MvPolynomial (Fin S.d) Cp,
      MvPolynomial.eval x Q = ∑ I ∈ Q.support, Q.coeff I * ∏ i, x i ^ I i :=
    fun Q => CompatibilityTheory.MvPolynomial.eval_eq' x Q
  show ‖MvPolynomial.eval x P‖ = ⨆ I, ‖P.coeff I‖ * ρ I
  set M := ⨆ I, ‖P.coeff I‖ * ρ I with hM
  have hle : ∀ I, ‖P.coeff I‖ * ρ I ≤ M := fun I => le_ciSup (hbdd P) I
  have hM0 : 0 ≤ M := (mul_nonneg (norm_nonneg _) (hρ0 0)).trans (hle 0)
  have hA : ‖MvPolynomial.eval x P‖ ≤ M := by
    rw [hev]
    obtain ⟨I, -, hI⟩ := IsUltrametricDist.exists_norm_finsetSum_le P.support
      (fun I => P.coeff I * ∏ i, x i ^ I i)
    exact hI.trans ((hnx I _).le.trans (hle I))
  refine le_antisymm hA ?_
  rcases hM0.eq_or_lt with hMz | hMpos
  · rw [← hMz]; exact norm_nonneg _
  have hne : P.support.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : M ≤ 0 := ciSup_le fun I => by
      rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.mp (by rw [hemp]; exact Finset.notMem_empty I),
        norm_zero, zero_mul]
    linarith
  obtain ⟨J0, hJ0, hyp192⟩ := P.support.exists_max_image (fun I => ‖P.coeff I‖ * ρ I) hne
  have hMeq : M = ‖P.coeff J0‖ * ρ J0 := by
    refine le_antisymm (ciSup_le fun I => ?_) (hle J0)
    by_cases hI : I ∈ P.support
    · exact hyp192 I hI
    · rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.mp hI, norm_zero, zero_mul]
      exact mul_nonneg (norm_nonneg _) (hρ0 _)
  have hδ : ∀ I, 0 < M / (ρ I + 1) := fun I => div_pos hMpos (by linarith [hρ0 I])
  have hb : ∀ I, ∃ b ∈ C0, ‖P.coeff I - b‖ < M / (ρ I + 1) := by
    intro I
    have hc : P.coeff I ∈ closure (C0 : Set Cp) := hP I
    obtain ⟨b, hbC, hd⟩ := Metric.mem_closure_iff.1 hc _ (hδ I)
    exact ⟨b, hbC, by rwa [dist_eq_norm] at hd⟩
  choose b hbC hbclose using hb
  have hsmall : ∀ I, ‖P.coeff I - b I‖ * ρ I < M := by
    intro I
    calc ‖P.coeff I - b I‖ * ρ I ≤ ‖P.coeff I - b I‖ * (ρ I + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      _ < M / (ρ I + 1) * (ρ I + 1) :=
          mul_lt_mul_of_pos_right (hbclose I) (by linarith [hρ0 I])
      _ = M := div_mul_cancel₀ M (by linarith [hρ0 I])
  set Pb : MvPolynomial (Fin S.d) Cp := ∑ I ∈ P.support, MvPolynomial.monomial I (b I) with hPb
  have hcoeffb : ∀ J, Pb.coeff J = if J ∈ P.support then b J else 0 := by
    intro J
    rw [hPb, CompatibilityTheory.MvPolynomial.coeff_sum]
    simp only [CompatibilityTheory.MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
  have hPbC : ∀ J, Pb.coeff J ∈ C0 := by
    intro J
    rw [hcoeffb]
    split_ifs
    · exact hbC J
    · exact zero_mem _
  have hevb : MvPolynomial.eval x Pb = ∑ I ∈ P.support, b I * ∏ i, x i ^ I i := by
    rw [hPb, map_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  have hJ0pos : 0 < ‖P.coeff J0‖ * ρ J0 := hMeq ▸ hMpos
  have hρJ0 : 0 < ρ J0 := by
    rcases (hρ0 J0).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero] at hJ0pos; exact absurd hJ0pos (lt_irrefl 0)
    · exact h0
  have hbJ0 : ‖P.coeff J0‖ ≤ ‖b J0‖ := by
    have h1 : ‖P.coeff J0 - b J0‖ < ‖P.coeff J0‖ := by
      have := hsmall J0
      rw [hMeq] at this
      exact lt_of_mul_lt_mul_right this hρJ0.le
    have h2 : ‖P.coeff J0‖ ≤ max ‖b J0‖ ‖P.coeff J0 - b J0‖ := by
      have := IsUltrametricDist.norm_add_le_max (b J0) (P.coeff J0 - b J0)
      rwa [add_sub_cancel] at this
    rcases le_max_iff.1 h2 with h3 | h3
    · exact h3
    · exact absurd h3 (not_le.2 h1)
  have hB : M ≤ ‖MvPolynomial.eval x Pb‖ := by
    rw [h Pb hPbC]
    calc M = ‖P.coeff J0‖ * ρ J0 := hMeq
      _ ≤ ‖b J0‖ * ρ J0 := mul_le_mul_of_nonneg_right hbJ0 (hρ0 J0)
      _ = ‖Pb.coeff J0‖ * ρ J0 := by rw [hcoeffb, if_pos hJ0]
      _ ≤ ⨆ I, ‖Pb.coeff I‖ * ∏ i, ‖S.y (Fin.castAdd S.m2 i)‖ ^ (I i) := le_ciSup (hbdd Pb) J0
  have hdiff : ‖MvPolynomial.eval x P - MvPolynomial.eval x Pb‖ < M := by
    rw [hev P, hevb, ← Finset.sum_sub_distrib]
    obtain ⟨I, hI, hIle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne
      (fun I => P.coeff I * ∏ i, x i ^ I i - b I * ∏ i, x i ^ I i)
    refine lt_of_le_of_lt hIle ?_
    rw [← sub_mul, hnx]
    exact hsmall I
  have hfin : ‖MvPolynomial.eval x Pb‖ ≤
      max ‖MvPolynomial.eval x P‖ ‖MvPolynomial.eval x P - MvPolynomial.eval x Pb‖ := by
    have := IsUltrametricDist.norm_add_le_max (MvPolynomial.eval x P)
      (MvPolynomial.eval x Pb - MvPolynomial.eval x P)
    rwa [add_sub_cancel, norm_sub_rev] at this
  rcases le_max_iff.1 (hB.trans hfin) with h3 | h3
  · exact h3
  · exact absurd h3 (not_le.2 hdiff)

theorem monomialNormFormula_frac (S : W4Base p Cp G) (X : Set Cp)
    (h : monomialNormFormula S (Subring.closure X)) : monomialNormFormula S (Subfield.closure X) := by
  classical
  intro P hP
  have hfr : ∀ I, ∃ x ∈ Subring.closure X, ∃ z ∈ Subring.closure X, z ≠ 0 ∧ P.coeff I = x / z := by
    intro I
    obtain ⟨x, hx, z, hz, hxz⟩ := Subfield.mem_closure_iff.1 (hP I)
    by_cases h0 : z = 0
    · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by rw [← hxz, h0, div_zero, zero_div]⟩
    · exact ⟨x, hx, z, hz, h0, hxz.symm⟩
  choose x hx z hz hz0 hxz using hfr
  set Q : Cp := ∏ I ∈ P.support, z I with hQ
  have hQ0 : Q ≠ 0 := Finset.prod_ne_zero_iff.2 fun I _ => hz0 I
  set P' := MvPolynomial.C Q * P with hP'
  have hcoeff : ∀ I, P'.coeff I = Q * P.coeff I := fun I => CompatibilityTheory.MvPolynomial.coeff_C_mul I Q P
  have hP'X : ∀ I, P'.coeff I ∈ Subring.closure X := by
    intro I
    rw [hcoeff]
    by_cases hI : I ∈ P.support
    · have : Q * P.coeff I = x I * ∏ J ∈ P.support.erase I, z J := by
        rw [hxz I, hQ, ← Finset.mul_prod_erase P.support z hI]
        field_simp [hz0 I]
      rw [this]
      exact mul_mem (hx I) (prod_mem fun J _ => hz J)
    · rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.mp hI, mul_zero]; exact zero_mem _
  have h1 := h P' hP'X
  rw [hP', map_mul, MvPolynomial.eval_C, norm_mul] at h1
  have h2 : (⨆ I, ‖(MvPolynomial.C Q * P).coeff I‖ * ∏ i, ‖S.y (Fin.castAdd S.m2 i)‖ ^ (I i)) =
      ‖Q‖ * ⨆ I, ‖P.coeff I‖ * ∏ i, ‖S.y (Fin.castAdd S.m2 i)‖ ^ (I i) := by
    rw [Real.mul_iSup_of_nonneg (norm_nonneg Q)]
    refine iSup_congr fun I => ?_
    rw [CompatibilityTheory.MvPolynomial.coeff_C_mul, norm_mul, mul_assoc]
  rw [h2] at h1
  exact mul_left_cancel₀ (norm_ne_zero_iff.2 hQ0) h1

theorem monomialFormula_castAdd_over_adjoin_natAdd (S : W4Base p Cp G) :
    monomialNormFormula S
      (Subring.closure ((S.C : Set Cp) ∪ Set.range fun i : Fin S.m2 => S.y (Fin.natAdd S.d i))) := by
  classical
  intro P hP
  set x : Fin S.d → Cp := fun i => S.y (Fin.castAdd S.m2 i) with hx
  set ρ : (Fin S.d →₀ ℕ) → ℝ := fun I => ∏ i, ‖S.y (Fin.castAdd S.m2 i)‖ ^ (I i) with hρ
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
    · push Not at hK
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
    · push Not at hK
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
    calc ‖(MvPolynomial.rename (Fin.natAdd S.d) (A I0)).coeff (J.mapDomain (Fin.natAdd S.d))‖ *
          (∏ i, ‖S.y i‖ ^ ((J.mapDomain (Fin.natAdd S.d)) i)) * ρ I0
        = ‖R.coeff K'‖ * ∏ i, ‖S.y i‖ ^ (K' i) := by
          rw [hcoeffK', hprod, CompatibilityTheory.MvPolynomial.coeff_rename_mapDomain _ hinj', mul_assoc]
      _ ≤ _ := le_ciSup hbddR K'


theorem monomialNormFormula_C1 (S : W4Base p Cp G) : monomialNormFormula S (closedGaussVariableField S) :=
  monomialNormFormula_closure S _ (monomialNormFormula_frac S _ (monomialFormula_castAdd_over_adjoin_natAdd S))

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.TranslationAbsoluteValues
