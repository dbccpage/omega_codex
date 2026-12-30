import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Counting.IntegralBasisCoordinates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RationalMatrixCount
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries

theorem norm_algebraMap_mul_mul_algebraMap_le {k : Type} [Field k] [NumberField k] (c1 c2 : ℝ) (y : EE k) :
    ‖algebraMap ℝ (EE k) c1 * y * algebraMap ℝ (EE k) c2‖ ≤ ‖c1‖ * ‖y‖ * ‖c2‖ := by
  calc _ ≤ ‖algebraMap ℝ (EE k) c1 * y‖ * ‖algebraMap ℝ (EE k) c2‖ := norm_mul_le _ _
    _ ≤ ‖algebraMap ℝ (EE k) c1‖ * ‖y‖ * ‖algebraMap ℝ (EE k) c2‖ := by gcongr; exact norm_mul_le _ _
    _ = _ := by rw [norm_algebraMap', norm_algebraMap']

theorem main : St_base → St_cnt := by
  intro hB k _ _ m K hK
  have A := hB.bas k
  have L := hB.ln k
  set E : Set (Ad k) := ⋃ p : Fin m × Fin m, (fun g : G k m => g.val p.1 p.2) '' K with hEdef
  have hE : IsCompact E := isCompact_iUnion fun p =>
    hK.image (Continuous.matrix_elem Units.continuous_val p.1 p.2)
  obtain ⟨N, hN0, hN⟩ := GeneralLinearForms.Proofs₂.RoundPart1.den A hE
  obtain ⟨R1, hR1⟩ := hE.exists_bound_of_continuousOn (A.cont.1.comp (continuous_const_mul (N : Ad k))).continuousOn
  obtain ⟨A0, hA0, hA0b⟩ := coord_bound k
  set R0 := max R1 0 with hR0
  have hR0n : 0 ≤ R0 := le_max_right _ _
  have hd : (1 : ℝ) ≤ Module.finrank ℚ k := by exact_mod_cast Module.finrank_pos
  refine ⟨(2 * A0 * R0 + 3) ^ Fintype.card (Fin m × Fin m × Module.Free.ChooseBasisIndex ℤ (𝓞 k)),
    Fintype.card (Fin m × Fin m × Module.Free.ChooseBasisIndex ℤ (𝓞 k)), fun x B hB0 hx => ?_⟩
  set M : ℕ := ⌈A0 * (Real.exp B * R0)⌉₊ with hM
  set S0 : Finset ℚ := (Finset.Icc (-(M : ℤ)) M).image (fun z : ℤ => (z : ℚ)) with hS0
  set Ψ : GL (Fin m) k → (Fin m × Fin m × Module.Free.ChooseBasisIndex ℤ (𝓞 k) → ℚ) :=
    fun γ p => (integralBasis k).repr ((N : k) * γ.val p.1 p.2.1) p.2.2 with hΨ
  have key : ∀ γ : GL (Fin m) k, (dg fun i => zr k (x i))⁻¹ * rat γ * dg (fun i => zr k (x i)) ∈ K →
      Ψ γ ∈ Fintype.piFinset fun _ => S0 := by
    intro γ hγ
    rw [Fintype.mem_piFinset]
    rintro ⟨a, b, i⟩
    set e := ((dg fun i => zr k (x i))⁻¹ * rat γ * dg (fun i => zr k (x i)) : G k m).val a b with he
    have heE : e ∈ E := Set.mem_iUnion.2 ⟨(a, b), Set.mem_image_of_mem _ hγ⟩
    have hid : algebraMap k (Ad k) ((N : k) * γ.val a b) =
        (zr k (x a)).val * ((N : Ad k) * e) * ((zr k (x b))⁻¹ : (Ad k)ˣ).val := by
      rw [he, entry, map_mul, map_natCast]
      beta_reduce
      have h1 := Units.mul_inv (zr k (x a))
      have h2 := Units.mul_inv (zr k (x b))
      linear_combination (-((N : Ad k) * algebraMap k (Ad k) (γ.val a b)) * ((zr k (x b)).val * ((zr k (x b))⁻¹ : (Ad k)ˣ).val)) * h1 +
        (-((N : Ad k) * algebraMap k (Ad k) (γ.val a b))) * h2
    have hNe : ‖pinf ((N : Ad k) * e)‖ ≤ R0 := by
      have := hR1 e heE
      simp only [Function.comp] at this
      exact this.trans (le_max_left _ _)
    have hItg : IsIntegralAdele₂ (algebraMap k (Ad k) ((N : k) * γ.val a b)) := by
      intro v
      rw [hid, map_mul, map_mul, (L.zr (x a)).2.2 v, realIdele_inv A L, (L.zr (-x b)).2.2 v, one_mul, mul_one]
      exact hN e heE v
    obtain ⟨o, ho⟩ := ((A.alg ((N : k) * γ.val a b)).2.2).1 hItg
    have hΨv : Ψ γ (a, b, i) = (((RingOfIntegers.basis k).repr o i : ℤ) : ℚ) := by
      simp only [hΨ]; rw [← ho, coord_int]
    have hxab : (x a - x b) / Module.finrank ℚ k ≤ B := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [hx a b]
    have hbd : |((Ψ γ (a, b, i) : ℚ) : ℝ)| ≤ A0 * (Real.exp B * R0) := by
      simp only [hΨ]
      rw [← coord_real, ← (A.alg _).1]
      refine (hA0b _ i).trans (mul_le_mul_of_nonneg_left ?_ hA0)
      rw [hid, map_mul, map_mul, (L.zr (x a)).2.1, realIdele_inv A L, (L.zr (-x b)).2.1]
      refine (norm_algebraMap_mul_mul_algebraMap_le _ _ _).trans ?_
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc Real.exp (x a / Module.finrank ℚ k) * ‖pinf ((N : Ad k) * e)‖ * Real.exp (-x b / Module.finrank ℚ k)
          ≤ Real.exp (x a / Module.finrank ℚ k) * R0 * Real.exp (-x b / Module.finrank ℚ k) := by gcongr
        _ = Real.exp ((x a - x b) / Module.finrank ℚ k) * R0 := by
          rw [mul_right_comm, ← Real.exp_add]; ring_nf
        _ ≤ Real.exp B * R0 := by gcongr
    rw [hΨv] at hbd ⊢
    push_cast at hbd
    have hz := abs_le.1 (hbd.trans (Nat.le_ceil _))
    refine Finset.mem_image.2 ⟨(RingOfIntegers.basis k).repr o i, Finset.mem_Icc.2 ⟨?_, ?_⟩, rfl⟩
    · have := hz.1; rw [← hM] at this; exact_mod_cast this
    · have := hz.2; rw [← hM] at this; exact_mod_cast this
  have inj : Function.Injective Ψ := by
    intro γ γ' h
    apply Units.ext; ext a b
    have h2 : (integralBasis k).repr ((N : k) * γ.val a b) = (integralBasis k).repr ((N : k) * γ'.val a b) :=
      Finsupp.ext fun i => by have := congrFun h (a, b, i); simpa only [hΨ] using this
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 hN0) ((integralBasis k).repr.injective h2)
  have hX : {γ : GL (Fin m) k | (dg fun i => zr k (x i))⁻¹ * rat γ * dg (fun i => zr k (x i)) ∈ K}.Finite :=
    ((Fintype.piFinset fun _ => S0).finite_toSet.preimage inj.injOn).subset fun γ hγ => key γ hγ
  refine ⟨hX.toFinset, ?_, fun γ hγ => hX.mem_toFinset.2 hγ⟩
  have hc1 : hX.toFinset.card ≤ (Fintype.piFinset fun _ => S0).card :=
    Finset.card_le_card_of_injOn Ψ (fun γ hγ => key γ (hX.mem_toFinset.1 hγ)) inj.injOn
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ] at hc1
  have hS0c : (S0.card : ℝ) ≤ (2 * A0 * R0 + 3) * Real.exp B := by
    have h1 : S0.card ≤ 2 * M + 1 := by
      calc S0.card ≤ (Finset.Icc (-(M : ℤ)) M).card := Finset.card_image_le
        _ = 2 * M + 1 := by rw [Int.card_Icc]; omega
    have h2 : (M : ℝ) ≤ A0 * (Real.exp B * R0) + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg hA0 (mul_nonneg (Real.exp_pos B).le hR0n))).le
    have h3 : 1 ≤ Real.exp B := Real.one_le_exp hB0
    have h4 : 0 ≤ A0 * R0 := mul_nonneg hA0 hR0n
    calc (S0.card : ℝ) ≤ 2 * M + 1 := by exact_mod_cast h1
      _ ≤ 2 * (A0 * (Real.exp B * R0) + 1) + 1 := by linarith
      _ ≤ (2 * A0 * R0 + 3) * Real.exp B := by nlinarith
  calc (hX.toFinset.card : ℝ) ≤ (S0.card : ℝ) ^ Fintype.card (Fin m × Fin m × Module.Free.ChooseBasisIndex ℤ (𝓞 k)) := by
        exact_mod_cast hc1
    _ ≤ ((2 * A0 * R0 + 3) * Real.exp B) ^ Fintype.card (Fin m × Fin m × Module.Free.ChooseBasisIndex ℤ (𝓞 k)) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hS0c _
    _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]

end GeneralLinearForms.Proofs₂.RationalMatrixCount
