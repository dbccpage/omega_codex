import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Defs.BaseData
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.NormStatements

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants

noncomputable section

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem bddAbove_range_of_eq_zero_off_finset {ι : Type*} (f : ι → ℝ) (s : Finset ι) (hf0 : ∀ i, 0 ≤ f i)
    (hs : ∀ i, i ∉ s → f i = 0) : BddAbove (Set.range f) := by
  refine ⟨∑ i ∈ s, f i, ?_⟩
  rintro _ ⟨i, rfl⟩
  by_cases hi : i ∈ s
  · exact Finset.single_le_sum (fun j _ => hf0 j) hi
  · rw [hs i hi]
    exact Finset.sum_nonneg fun j _ => hf0 j

theorem norm_eval_eq_iSup_monomial (S : W4Base p Cp G) (h : S.taAreMonomialVariables) :
    ∀ P : MvPolynomial (Fin S.d) Cp, (∀ I, P.coeff I ∈ S.C) →
      ‖MvPolynomial.eval (fun i => S.ta i.succ) P‖ =
        ⨆ I, ‖P.coeff I‖ * ∏ i, ‖S.ta i.succ‖ ^ (I i) := by
  classical
  intro P hP
  have hinj : Function.Injective (Fin.castAdd S.m2 : Fin S.d → Fin (S.d + S.m2)) :=
    Fin.castAdd_injective _ _
  set Q := MvPolynomial.rename (Fin.castAdd S.m2) P with hQ
  have hQC : ∀ J, Q.coeff J ∈ S.C := by
    intro J
    by_cases hJ : ∃ I : Fin S.d →₀ ℕ, Finsupp.mapDomain (Fin.castAdd S.m2) I = J
    · obtain ⟨I, rfl⟩ := hJ
      rw [hQ, CompatibilityTheory.MvPolynomial.coeff_rename_mapDomain _ hinj]
      exact hP I
    · push_neg at hJ
      rw [hQ, CompatibilityTheory.MvPolynomial.coeff_rename_eq_zero _ _ _ fun u hu => absurd hu (hJ u)]
      exact zero_mem _
  have hev : MvPolynomial.eval S.y Q = MvPolynomial.eval (fun i => S.ta i.succ) P := by
    rw [hQ, MvPolynomial.eval_rename]
    have hyt : S.y ∘ Fin.castAdd S.m2 = fun i => S.ta i.succ := funext fun i => h i
    rw [hyt]
  have hmain := S.y_monomialC Q hQC
  rw [hev] at hmain
  rw [hmain]
  set f : (Fin S.d →₀ ℕ) → ℝ := fun I => ‖P.coeff I‖ * ∏ i, ‖S.ta i.succ‖ ^ (I i) with hf
  set g : (Fin (S.d + S.m2) →₀ ℕ) → ℝ := fun J => ‖Q.coeff J‖ * ∏ i, ‖S.y i‖ ^ (J i) with hg
  have hgf : ∀ I, g (I.mapDomain (Fin.castAdd S.m2)) = f I := by
    intro I
    simp only [hg, hf]
    rw [hQ, CompatibilityTheory.MvPolynomial.coeff_rename_mapDomain _ hinj, Fin.prod_univ_add]
    congr 1
    have h1 : ∀ i : Fin S.d, (I.mapDomain (Fin.castAdd S.m2)) (Fin.castAdd S.m2 i) = I i :=
      fun i => Finsupp.mapDomain_apply_of_injective hinj I i
    have h2 : ∀ j : Fin S.m2, (I.mapDomain (Fin.castAdd S.m2)) (Fin.natAdd S.d j) = 0 := by
      intro j
      apply Finsupp.mapDomain_of_notMem_range
      rintro ⟨i, hi⟩
      have := congrArg Fin.val hi
      simp only [Fin.coe_castAdd, Fin.coe_natAdd] at this
      have := i.isLt
      omega
    simp only [h1, h2, pow_zero, Finset.prod_const_one, mul_one]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [h i]
  have hg0 : ∀ J, (∀ I : Fin S.d →₀ ℕ, Finsupp.mapDomain (Fin.castAdd S.m2) I ≠ J) → g J = 0 := by
    intro J hJ
    simp only [hg]
    rw [hQ, CompatibilityTheory.MvPolynomial.coeff_rename_eq_zero _ _ _ fun u hu => absurd hu (hJ u), norm_zero,
      zero_mul]
  have hf0 : ∀ I, 0 ≤ f I := fun I => mul_nonneg (norm_nonneg _)
    (Finset.prod_nonneg fun i _ => pow_nonneg (norm_nonneg _) _)
  have hgn : ∀ J, 0 ≤ g J := fun J => mul_nonneg (norm_nonneg _)
    (Finset.prod_nonneg fun i _ => pow_nonneg (norm_nonneg _) _)
  have hfb : BddAbove (Set.range f) := bddAbove_range_of_eq_zero_off_finset f P.support hf0 fun I hI => by
    simp only [hf]
    rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.mp hI, norm_zero, zero_mul]
  have hgb : BddAbove (Set.range g) := bddAbove_range_of_eq_zero_off_finset g Q.support hgn fun J hJ => by
    simp only [hg]
    rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.mp hJ, norm_zero, zero_mul]
  show (⨆ J, g J) = ⨆ I, f I
  apply le_antisymm
  · refine ciSup_le fun J => ?_
    by_cases hJ : ∃ I : Fin S.d →₀ ℕ, Finsupp.mapDomain (Fin.castAdd S.m2) I = J
    · obtain ⟨I, rfl⟩ := hJ
      rw [hgf]
      exact le_ciSup hfb I
    · push_neg at hJ
      rw [hg0 J hJ]
      exact (hf0 0).trans (le_ciSup hfb 0)
  · refine ciSup_le fun I => ?_
    rw [← hgf]
    exact le_ciSup hgb _

theorem monoOver_C (S : W4Base p Cp G) (h : S.taAreMonomialVariables) : AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.TaMonomialOverSubfield S S.C :=
  norm_eval_eq_iSup_monomial S h

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants
