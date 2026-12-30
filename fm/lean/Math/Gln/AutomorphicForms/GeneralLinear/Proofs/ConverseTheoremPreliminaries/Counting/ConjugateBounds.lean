import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Counting.DeterminantBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Counting.IntegralBasisCoordinates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConjugateLatticePointBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries

theorem main : St_base → RationalConjugateCountBound := by
  intro hB k _ _ m K hK
  have A := hB.bas k
  have hC := hB.cmp k m
  set E : Set (Ad k) := ⋃ p : Fin m × Fin m, (fun g : G k m => g.val p.1 p.2) '' K with hEdef
  have hE : IsCompact E := isCompact_iUnion fun p =>
    hK.image (Continuous.matrix_elem Units.continuous_val p.1 p.2)
  obtain ⟨N, hN0, hN⟩ := GeneralLinearForms.Proofs₂.RoundPart1.den A hE
  obtain ⟨R1, hR1⟩ := hK.exists_bound_of_continuousOn (f := fun g : G k m => (glInfiniteComponent g).val)
    (Units.continuous_val.comp hC.cont.1).continuousOn
  obtain ⟨A0, hA0, hA0b⟩ := GeneralLinearForms.Proofs₂.RationalMatrixCount.coord_bound k
  set R0 := max R1 0 with hR0
  have hR0n : 0 ≤ R0 := le_max_right _ _
  set P := Fintype.card (Fin m × Fin m × Module.Free.ChooseBasisIndex ℤ (𝓞 k)) with hP
  set C1 := Module.finrank ℚ k * Real.log m.factorial with hC1
  set K0 := 2 * A0 * N * R0 + 3 with hK0
  have hK0n : 0 ≤ K0 := by positivity
  have hC1n : 0 ≤ C1 := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero m)))
  have hC2n : 0 ≤ K0 ^ P := pow_nonneg hK0n _
  refine ⟨C1 + K0 ^ P, Module.finrank ℚ k * m + 2 * P, fun h => ⟨?_, ?_⟩⟩
  · have hl : 0 ≤ Real.log (1 + nm h) :=
      Real.log_nonneg (by unfold nm; linarith [norm_nonneg h.val, norm_nonneg h.inv])
    refine (abs_logNormDet_archEmbed_le hC h).trans ?_
    push_cast
    nlinarith
  · set t := nm h with ht
    have htn : 0 ≤ t := by rw [ht]; unfold nm; linarith [norm_nonneg h.val, norm_nonneg h.inv]
    have hv1 : ‖h.val‖ ≤ t := by rw [ht]; unfold nm; linarith [norm_nonneg h.inv]
    have hv2 : ‖h.inv‖ ≤ t := by rw [ht]; unfold nm; linarith [norm_nonneg h.val]
    set M : ℕ := ⌈A0 * ((N : ℝ) * (R0 * t ^ 2))⌉₊ with hM
    set S0 : Finset ℚ := (Finset.Icc (-(M : ℤ)) M).image (fun z : ℤ => (z : ℚ)) with hS0
    set Ψ : GL (Fin m) k → (Fin m × Fin m × Module.Free.ChooseBasisIndex ℤ (𝓞 k) → ℚ) :=
      fun γ p => (integralBasis k).repr ((N : k) * γ.val p.1 p.2.1) p.2.2 with hΨ
    have key : ∀ γ : GL (Fin m) k, (jE h)⁻¹ * rat γ * jE h ∈ K → Ψ γ ∈ Fintype.piFinset fun _ => S0 := by
      intro γ hγ
      rw [Fintype.mem_piFinset]
      rintro ⟨a, b, i⟩
      set e := (jE h)⁻¹ * rat γ * jE h with he
      have hre : rat γ = jE h * e * (jE h)⁻¹ := by rw [he]; group
      have heE : e.val a b ∈ E := Set.mem_iUnion.2 ⟨(a, b), Set.mem_image_of_mem _ hγ⟩
      have hv : ∀ v, pv v (algebraMap k (Ad k) (γ.val a b)) = pv v (e.val a b) := by
        intro v
        have hg : gv v (rat γ) = gv v e := by
          rw [hre, map_mul, map_mul, map_inv, (hC.jE h).2 v, inv_one, one_mul, mul_one]
        exact congrArg (fun g : GL (Fin m) (v.adicCompletion k) => g.val a b) hg
      have hi : glInfiniteComponent (rat γ) = h * glInfiniteComponent e * h⁻¹ := by
        rw [hre, map_mul, map_mul, map_inv, (hC.jE h).1]
      have hmE : mixedEmbedding k (γ.val a b) = (h.val * (glInfiniteComponent e).val * h.inv) a b := by
        rw [← (A.alg _).1]
        exact congrArg (fun g : GL (Fin m) (EE k) => g.val a b) hi
      have hN1 : algebraMap k (Ad k) ((N : k) * γ.val a b) = (N : Ad k) * algebraMap k (Ad k) (γ.val a b) := by
        rw [map_mul, map_natCast]
      have hItg : IsIntegralAdele₂ (algebraMap k (Ad k) ((N : k) * γ.val a b)) := by
        intro v
        rw [hN1, map_mul, hv v, ← map_mul]
        exact hN _ heE v
      obtain ⟨o, ho⟩ := ((A.alg ((N : k) * γ.val a b)).2.2).1 hItg
      have hΨv : Ψ γ (a, b, i) = (((RingOfIntegers.basis k).repr o i : ℤ) : ℚ) := by
        simp only [hΨ]; rw [← ho, GeneralLinearForms.Proofs₂.RationalMatrixCount.coord_int]
      have hY : ‖(glInfiniteComponent e).val‖ ≤ R0 := (hR1 e hγ).trans (le_max_left _ _)
      have hbd : |((Ψ γ (a, b, i) : ℚ) : ℝ)| ≤ A0 * ((N : ℝ) * (R0 * t ^ 2)) := by
        simp only [hΨ]
        rw [← GeneralLinearForms.Proofs₂.RationalMatrixCount.coord_real]
        refine (hA0b _ i).trans (mul_le_mul_of_nonneg_left ?_ hA0)
        rw [map_mul, map_natCast, hmE, ← nsmul_eq_mul]
        refine norm_nsmul_le.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
        refine (GeneralLinearForms.Proofs₂.AdelicGroupComponents.entry_le _ a b).trans ?_
        calc ‖h.val * (glInfiniteComponent e).val * h.inv‖ ≤ ‖h.val‖ * ‖(glInfiniteComponent e).val‖ * ‖h.inv‖ :=
              (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
          _ ≤ t * R0 * t := by gcongr
          _ = R0 * t ^ 2 := by ring
      rw [hΨv] at hbd ⊢
      push_cast at hbd
      have hz := abs_le.1 (hbd.trans (Nat.le_ceil _))
      refine Finset.mem_image.2 ⟨(RingOfIntegers.basis k).repr o i, Finset.mem_Icc.2 ⟨?_, ?_⟩, rfl⟩
      · have := hz.1; rw [← hM] at this; exact_mod_cast this
      · have := hz.2; rw [← hM] at this; exact_mod_cast this
    have inj : Function.Injective Ψ := by
      intro γ γ' hh
      apply Units.ext; ext a b
      have h2 : (integralBasis k).repr ((N : k) * γ.val a b) = (integralBasis k).repr ((N : k) * γ'.val a b) :=
        Finsupp.ext fun i => by have := congrFun hh (a, b, i); simpa only [hΨ] using this
      exact mul_left_cancel₀ (Nat.cast_ne_zero.2 hN0) ((integralBasis k).repr.injective h2)
    have hX : {γ : GL (Fin m) k | (jE h)⁻¹ * rat γ * jE h ∈ K}.Finite :=
      ((Fintype.piFinset fun _ => S0).finite_toSet.preimage inj.injOn).subset fun γ hγ => key γ hγ
    refine ⟨hX.toFinset, ?_, fun γ hγ => hX.mem_toFinset.2 hγ⟩
    have hc1 : hX.toFinset.card ≤ (Fintype.piFinset fun _ => S0).card :=
      Finset.card_le_card_of_injOn Ψ (fun γ hγ => key γ (hX.mem_toFinset.1 hγ)) inj.injOn
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ] at hc1
    have hS0c : (S0.card : ℝ) ≤ K0 * (1 + t) ^ 2 := by
      have h1 : S0.card ≤ 2 * M + 1 := by
        calc S0.card ≤ (Finset.Icc (-(M : ℤ)) M).card := Finset.card_image_le
          _ = 2 * M + 1 := by rw [Int.card_Icc]; omega
      have h2 : (M : ℝ) ≤ A0 * ((N : ℝ) * (R0 * t ^ 2)) + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have h4 : 0 ≤ A0 * N * R0 := by positivity
      have h5 : t ^ 2 ≤ (1 + t) ^ 2 := by nlinarith
      have h6 : 1 ≤ (1 + t) ^ 2 := by nlinarith
      calc (S0.card : ℝ) ≤ 2 * M + 1 := by exact_mod_cast h1
        _ ≤ 2 * (A0 * ((N : ℝ) * (R0 * t ^ 2)) + 1) + 1 := by linarith
        _ = 2 * (A0 * N * R0) * t ^ 2 + 3 := by ring
        _ ≤ 2 * (A0 * N * R0) * (1 + t) ^ 2 + 3 * (1 + t) ^ 2 := by nlinarith
        _ = K0 * (1 + t) ^ 2 := by rw [hK0]; ring
    have h1t : (1 : ℝ) ≤ 1 + t := by linarith
    calc (hX.toFinset.card : ℝ) ≤ (S0.card : ℝ) ^ P := by exact_mod_cast hc1
      _ ≤ (K0 * (1 + t) ^ 2) ^ P := pow_le_pow_left₀ (Nat.cast_nonneg _) hS0c _
      _ = K0 ^ P * (1 + t) ^ (2 * P) := by rw [mul_pow, ← pow_mul]
      _ ≤ (C1 + K0 ^ P) * (1 + t) ^ (Module.finrank ℚ k * m + 2 * P) := by
        refine mul_le_mul (by linarith) (pow_le_pow_right₀ h1t (by omega)) (by positivity) (by positivity)

end GeneralLinearForms.Proofs₂.ConjugateLatticePointBound
