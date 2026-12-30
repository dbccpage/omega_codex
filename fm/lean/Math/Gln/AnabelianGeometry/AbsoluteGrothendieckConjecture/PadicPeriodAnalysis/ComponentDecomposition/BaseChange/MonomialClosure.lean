import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.MonomialValuationFormula

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem monoOver_closure (S : W4Base p Cp G) (C0 : Subfield Cp)
    (h : TaMonomialOverSubfield S C0) : TaMonomialOverSubfield S C0.topologicalClosure := by
  classical
  intro P hP
  set x : Fin S.d → Cp := fun i => S.ta i.succ with hx
  set ρ : (Fin S.d →₀ ℕ) → ℝ := fun I => ∏ i, ‖S.ta i.succ‖ ^ (I i) with hρ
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
      _ ≤ ⨆ I, ‖Pb.coeff I‖ * ∏ i, ‖S.ta i.succ‖ ^ (I i) := le_ciSup (hbdd Pb) J0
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

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift
