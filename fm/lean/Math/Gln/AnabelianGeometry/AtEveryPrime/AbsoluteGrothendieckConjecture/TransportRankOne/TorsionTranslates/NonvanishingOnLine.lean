import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TorsionTranslates.NonvanishingOnLine
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.PartStatements

namespace AbsoluteGrothendieck.TransportRankOne.Res
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.L0 MvPowerSeries Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem transportGenerationReduction_holds_atEveryPrime : TransportGenerationReductionAtEveryPrime p := by
  classical
  intro hEx _ h g hg
  have hE := hEx.1
  obtain ⟨ζ, hζ, hne⟩ : ∃ ζ : Fin h → ℂ_[p], IsPrimePowerTorsionPoint p ζ ∧ evZ p ζ (iA p g) ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hg
    refine (AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅.torsionIdentityTheorem_holds (p := p)) h g fun n z hz => ?_
    have := hc (fun i => 1 + z i) ⟨n, hz⟩
    rw [evZ_iA_eq_taylorCoeff_zero] at this
    simpa only [add_sub_cancel_left] using this
  refine ⟨ζ, hζ, fun i => ?_⟩
  set F := shift p ζ (iA p g) with hF
  set f1 : (Fin 1 →₀ ℕ) → ℂ_[p] := fun m => coeff (Finsupp.single i (m 0)) F with hf1
  have hf10 : f1 ≠ 0 := by
    intro h0
    apply hne
    have := congrFun h0 0
    simp only [hf1, Finsupp.coe_zero, Pi.zero_apply, Finsupp.single_zero] at this
    rw [← constantCoeff_shift₂, ← coeff_zero_eq_constantCoeff_apply]
    exact this
  obtain ⟨m0, hm0, hmax⟩ := (AbsoluteGrothendieck.ProPSurfaceGroupDuality.TorsionPointZeros.torsionZerosProportionBound_prime p).2 (torsionCoordinateField ζ) (Fin 1 →₀ ℕ) f1 (finiteDimensional_torsionPointField hζ)
    (fun m => ⟨coeff_shift_iA_mem_torsionPointField hζ g _, norm_coeff_shift_iA_le_one hζ g _⟩) hf10
  obtain ⟨N, hN⟩ := (AbsoluteGrothendieck.ProPSurfaceGroupDuality.TorsionPointZeros.torsionZerosProportionBound_prime p).1 1 f1 m0 hm0 hmax
  by_contra hcon
  rw [Filter.not_eventually, Nat.frequently_atTop_iff_infinite] at hcon
  obtain ⟨T, hTs, hTc⟩ := hcon.exists_subset_card_eq (N + 1)
  set k := T.sup id with hkdef
  have hk : ∀ n ∈ T, n ≤ k := fun n hn => Finset.le_sup (f := id) hn
  have h2 := hN k
  rw [mul_one] at h2
  have hpk : 0 < p ^ k := pow_pos (Fact.out : p.Prime).pos k
  have hle := Nat.le_of_mul_le_mul_right h2 hpk
  have hpos : p ^ k ≠ 0 := hpk.ne'
  have hZfin : {w : Fin 1 → ℂ_[p] | (∀ j : Fin 1, w j ^ p ^ k = 1) ∧
      HasSum (fun m : Fin 1 →₀ ℕ => f1 m * ∏ j : Fin 1, (w j - 1) ^ m j) 0}.Finite := by
    refine ((Polynomial.nthRoots (p ^ k) (1 : ℂ_[p])).toFinset.finite_toSet.image
      (fun x : ℂ_[p] => fun _ : Fin 1 => x)).subset fun w hw => ?_
    refine ⟨w 0, ?_, ?_⟩
    · rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots (Nat.pos_of_ne_zero hpos)]
      exact hw.1 0
    · funext j
      rw [Subsingleton.elim j 0]
  have hsub : (fun n => fun _ : Fin 1 => eps p n) '' (T : Set ℕ) ⊆
      {w : Fin 1 → ℂ_[p] | (∀ j : Fin 1, w j ^ p ^ k = 1) ∧
        HasSum (fun m : Fin 1 →₀ ℕ => f1 m * ∏ j : Fin 1, (w j - 1) ^ m j) 0} := by
    rintro _ ⟨n, hn, rfl⟩
    have hz : evZ p (Function.update ζ i (ζ i * eps p n)) (iA p g) = 0 := by
      have := hTs hn
      simpa using this
    refine ⟨fun _ => torsion_eps_pow_prime_pow_eq_one_of_le hE (hk n hn), ?_⟩
    have hw : ‖eps p n - 1‖ < 1 := AbsoluteGrothendieck.JacobiSumWeightsMetabelianRigidity.B.norm_torsion_sub_one_lt_one (torsion_eps_pow_prime_pow_eq_one_of_le hE (le_refl n))
    have hS := hasSum_coeff_shift_on_line hζ g i hw
    rw [← evZ_update_mul_eps_eq_tsum hE hζ g i n, hz] at hS
    have hinj : Function.Injective (fun m : ℕ => Finsupp.single (0 : Fin 1) m) := Finsupp.single_injective 0
    refine (hinj.hasSum_iff (fun x hx => absurd ⟨x 0, ?_⟩ hx)).1 ?_
    · convert hS using 1
      funext m
      simp [hf1]
      exact Or.inl rfl
    · refine Finsupp.ext fun j => ?_
      show (Finsupp.single (0 : Fin 1) (x 0)) j = x j
      rw [Subsingleton.elim j 0]
      exact Finsupp.single_eq_same
  have hinjT : Set.InjOn (fun n => fun _ : Fin 1 => eps p n) (T : Set ℕ) :=
    fun a _ b _ hab => eps_injective hE (congrFun hab 0)
  have h1 := Set.ncard_le_ncard hsub hZfin
  rw [hinjT.ncard_image, Set.ncard_coe_finset, hTc] at h1
  omega

end

end AbsoluteGrothendieck.TransportRankOne.Res
