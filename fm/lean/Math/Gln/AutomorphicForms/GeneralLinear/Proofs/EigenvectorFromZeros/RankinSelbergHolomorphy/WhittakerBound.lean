import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.RankinSelbergHolomorphy.IndexedSums

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerTranslateBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.IwahoriForms
open GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂

variable {k : Type} [Field k] [NumberField k] {J : ℕ} {u : Pl k}

theorem main : AdelicBasicFactsHold → EisensteinSums.MirabolicCoefficientProperties → RecurrencesAndSeparation.CoefficientTranslationLinearity → ClassAdmissibility.ClassFiniteTranslateCombination → WhittakerGrowthOnFixedVectors → CongruenceCosetRepresentativeSet → TemperedWhittakerTorusTermBound := by
  intro K _ hL hA hG hT k _ _ _ _ J c E ρ φ₀ h u ϖ hU hϖ hE hR hTe hρ x φ hφ
  obtain ⟨h', -, M, hMd, hLev⟩ := id hφ
  have hq := (K.q1 k).1 u
  have hρ1 : 1 ≤ ρ := (Real.one_le_rpow (by linarith) hE).trans hρ.le
  obtain ⟨X, hX0, hX⟩ : ∃ X : ℝ, 0 ≤ X ∧ ∀ a, ‖x a‖ ≤ X :=
    ⟨∑ a, ‖x a‖, Finset.sum_nonneg (fun _ _ => norm_nonneg _),
      fun a => Finset.single_le_sum (f := fun a => ‖x a‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ a)⟩
  obtain ⟨a, ha⟩ : ∃ a : ℕ, X < q u ^ a := pow_unbounded_of_one_lt X (by linarith)
  have hpos : 0 < q u ^ (a + 1) := pow_pos (by linarith) _
  have hqa : q u ^ (-((a + 1 : ℕ) : ℤ)) * X ≤ 1 := by
    rw [_root_.zpow_neg, zpow_natCast, inv_mul_le_iff₀ hpos, mul_one]
    exact ha.le.trans (pow_le_pow_right₀ (by linarith) (Nat.le_succ a))
  have hq1 : q u ^ (-((a + 1 : ℕ) : ℤ)) < 1 := by
    rw [_root_.zpow_neg, zpow_natCast]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by linarith) (Nat.succ_ne_zero a))
  have hq0 : 0 ≤ q u ^ (-((a + 1 : ℕ) : ℤ)) := zpow_nonneg (by linarith) _
  obtain ⟨M', hM'⟩ := ex_M K M (ϖ ^ ((a + 1 : ℕ) : ℤ))
  have hn : ‖pv u M'.val‖ = ‖pv u M.val‖ * q u ^ (-((a + 1 : ℕ) : ℤ)) := by
    rw [hM', norm_mul, norm_pi K.bas K.q1 hϖ]
  have hM1 : ‖pv u M.val‖ ≤ 1 := hMd.2.1 u
  have hle1 : ‖pv u M'.val‖ ≤ q u ^ (-((a + 1 : ℕ) : ℤ)) := by
    rw [hn]; exact (mul_le_mul_of_nonneg_right hM1 hq0).trans (by rw [one_mul])
  have hle2 : ‖pv u M'.val‖ ≤ ‖pv u M.val‖ := by
    rw [hn]; exact (mul_le_mul_of_nonneg_left hq1.le (norm_nonneg _)).trans (by rw [mul_one])
  obtain ⟨T, hT1, hT0, hTI⟩ := hT k (J + 1) u M' (hle1.trans hq1.le)
  have D : TransversalLocalData c ϖ x X M' T := ⟨K, hU, hϖ, hX0, hX, (mul_le_mul_of_nonneg_right hle1 hX0).trans hqa, hle1.trans_lt hq1, hT1, hTI⟩
  have hF : ∀ y ∈ KO u (J + 1), (∀ a b, ‖(y.val - 1) a b‖ ≤ ‖pv u M'.val‖) → ∀ g, φ (g * finitePlaceEmbedding u y) = φ g :=
    fun y hy hb g => fix_lev K.cmp (Set.mem_univ u) hLev hy (fun a b => (hb a b).trans hle2) g
  obtain ⟨c₁, hc0, hc1⟩ := count K.bas K.cmp hTI hT1 hT0
  have hp := fun i : ℕ => per_j D hL hA hG h hE hR hTe hρ hφ hF (j := (i : ℤ)) (Int.natCast_nonneg i)
  choose Nn ee cff CC p1 p2 p3 using hp
  have hz := fun j : ℤ => GeneralLinearForms.Proofs₂.JointEigenfunctionsSpan.idele (K.bas k) (K.cmp k (J + 1)) u (ϖ ^ j)
  choose zz hzz using hz
  have hw := fun j : ℤ => h'.cen (zz j)
  choose om hom using hw
  have hom1 : ∀ j, ‖om j‖ ≤ 1 := fun j => cen_le h' _ _ (hom j)
  obtain ⟨eq⟩ : Nonempty ((Σ i : Fin (a + 2), Fin (Nn i)) ≃ Fin (Fintype.card (Σ i : Fin (a + 2), Fin (Nn i)))) := ⟨Fintype.equivFin _⟩
  have hC0 : 0 ≤ ∑ i : Fin (a + 2), |CC i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨M', T, c₁, Fintype.card (Σ i : Fin (a + 2), Fin (Nn i)), fun r => ee (eq.symm r).1 (eq.symm r).2,
    fun lam r => if Antitone lam ∧ ((eq.symm r).1 : ℕ) = min (lam (Fin.last J)).toNat (a + 1) then
      om (lam (Fin.last J)) * cff (eq.symm r).1 (fun i => lam i.castSucc - lam (Fin.last J)) (eq.symm r).2 else 0,
    ∑ i : Fin (a + 2), |CC i|, D.hε, hc0, hT1, hc1, fun r => (p1 _ _).1, ?_, ?_⟩
  · intro lam r hl
    have hl0 : 0 ≤ lam (Fin.last J) := hl _
    show ‖ite _ _ _‖ ≤ _
    split_ifs with hc
    · have b1 := p2 (eq.symm r).1 (fun i => lam i.castSucc - lam (Fin.last J)) (eq.symm r).2 (mu_anti hc.1).2
      have b2 : CC (eq.symm r).1 ≤ ∑ i : Fin (a + 2), |CC i| :=
        (le_abs_self _).trans (Finset.single_le_sum (f := fun i : Fin (a + 2) => |CC i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _))
      have b4 : ∑ i : Fin J, (lam i.castSucc - lam (Fin.last J)) ≤ ∑ i, lam i := by
        rw [Fin.sum_univ_castSucc]
        exact (Finset.sum_le_sum fun i _ => sub_le_self _ hl0).trans (le_add_of_nonneg_right hl0)
      have b3 : ρ ^ (∑ i : Fin J, (lam i.castSucc - lam (Fin.last J))) ≤ ρ ^ (∑ i, lam i) := zpow_le_zpow_right₀ hρ1 b4
      rw [norm_mul]
      calc _ ≤ 1 * (CC (eq.symm r).1 * ρ ^ (∑ i : Fin J, (lam i.castSucc - lam (Fin.last J)))) :=
            mul_le_mul (hom1 _) b1 (norm_nonneg _) zero_le_one
        _ ≤ _ := by
            rw [one_mul]
            exact mul_le_mul b2 b3 (zpow_nonneg (by linarith) _) hC0
    · rw [norm_zero]; exact mul_nonneg hC0 (zpow_nonneg (by linarith) _)
  · intro lam ha' hl y hy
    have hl0 : 0 ≤ lam (Fin.last J) := hl _
    have hi0 : min (lam (Fin.last J)).toNat (a + 1) < a + 2 := by omega
    have hj' : mu T c ϖ x (lam (Fin.last J)) = mu T c ϖ x ((min (lam (Fin.last J)).toNat (a + 1) : ℕ) : ℤ) := by
      by_cases hle : lam (Fin.last J) ≤ ((a + 1 : ℕ) : ℤ)
      · have : ((min (lam (Fin.last J)).toNat (a + 1) : ℕ) : ℤ) = lam (Fin.last J) := by omega
        rw [this]
      · have : min (lam (Fin.last J)).toNat (a + 1) = a + 1 := by omega
        rw [this]
        exact mu_big D hqa (by omega)
    rw [whittakerCoeff_torus_eq_sum_coefficients D hL h'.cont hF lam ha' hl0 y hy (zz _) (om _) (hzz _) (hom _) _ hj' (ee _) (cff _) (fun r => (p1 _ r).2) (p3 _)]
    refine Eq.trans ?_ (Equiv.sum_comp eq.symm (fun s : (Σ i : Fin (a + 2), Fin (Nn i)) =>
      (if Antitone lam ∧ (s.1 : ℕ) = min (lam (Fin.last J)).toNat (a + 1) then
        om (lam (Fin.last J)) * cff s.1 (fun i => lam i.castSucc - lam (Fin.last J)) s.2 else 0) * co (-c) 0 (ee s.1 s.2) y)).symm
    simp only [ite_mul, zero_mul]
    refine (glue Nn (fun i r => om (lam (Fin.last J)) * cff i (fun i => lam i.castSucc - lam (Fin.last J)) r * co (-c) 0 (ee i r) y)
      _ ha' ⟨_, hi0⟩).symm.trans (Finset.sum_congr rfl fun s _ => ?_)
    congr

end GeneralLinearForms.Proofs₂.WhittakerTranslateBound
