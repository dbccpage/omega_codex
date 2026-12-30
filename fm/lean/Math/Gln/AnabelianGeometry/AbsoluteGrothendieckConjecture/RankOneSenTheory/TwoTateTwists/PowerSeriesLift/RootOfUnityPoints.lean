import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.TwoTateTwists.PowerSeriesLift.FourierLargestCoefficientPoint
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.TwoTateTwists.PowerSeriesLift.LipschitzBounds
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.HodgeTateJets.GaloisActionTorsionPoint
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FieldOfNorms.Eigenvectors

namespace AbsoluteGrothendieck.AbelRelationTateTwists.U

open MvPowerSeries Filter Topology AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.TorsionPointNormalForm AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt
  Polynomial

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime]

theorem root_pow_sub {K : Type} [NormedField K] [IsUltrametricDist K] {ζ : K} (hζ : ‖ζ‖ = 1)
    (i : ℕ) : ‖ζ ^ i - 1‖ ≤ ‖ζ - 1‖ := by
  have e := (Commute.all ζ 1).geom_sum₂_mul i
  simp only [one_pow, mul_one] at e
  rw [← e, norm_mul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => ?_
  rw [norm_pow, hζ, one_pow]

theorem norm_primitiveRoot_sub_one_pow_eq_inv {k : ℕ} {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ (p ^ (k + 1))) :
    ‖ζ - 1‖ ^ (p ^ k * (p - 1)) = (p : ℝ)⁻¹ := by
  have hn : 0 < p ^ (k + 1) := pow_pos hp.out.pos _
  have hζ1 : ‖ζ‖ = 1 := AbsoluteGrothendieck.SenDataFromTilt.FieldOfNormsFaithful.normedField_norm_eq_one_of_pow_eq_one hn hζ.pow_eq_one
  have hall : ∀ μ ∈ primitiveRoots (p ^ (k + 1)) ℂ_[p], ‖1 - μ‖ = ‖ζ - 1‖ := by
    intro μ hμ
    rw [mem_primitiveRoots hn] at hμ
    obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one hμ.pow_eq_one
    obtain ⟨j, -, hj⟩ := hμ.eq_pow_of_pow_eq_one hζ.pow_eq_one
    have hμ1 : ‖μ‖ = 1 := AbsoluteGrothendieck.SenDataFromTilt.FieldOfNormsFaithful.normedField_norm_eq_one_of_pow_eq_one hn hμ.pow_eq_one
    rw [norm_sub_rev]
    refine le_antisymm ?_ ?_
    · rw [← hi]; exact root_pow_sub hζ1 i
    · rw [← hj]; exact root_pow_sub hμ1 j
  have h1 : ((p : ℕ) : ℂ_[p]) = ∏ μ ∈ primitiveRoots (p ^ (k + 1)) ℂ_[p], (1 - μ) := by
    have := congrArg (Polynomial.eval (1 : ℂ_[p])) (cyclotomic_eq_prod_X_sub_primitiveRoots hζ)
    rw [eval_one_cyclotomic_prime_pow, eval_prod] at this
    simpa using this
  have h2 := congrArg norm h1
  rw [norm_prod, Finset.prod_congr rfl hall, Finset.prod_const, hζ.card_primitiveRoots,
    Nat.totient_prime_pow_succ hp.out, (rankOneBaseCp p).norm_p] at h2
  exact h2.symm

theorem levelRadius_pow_eq_inv_prime (m : ℕ) : torsionPointRadius p m ^ (p ^ (m + 1) * (p - 1)) = (p : ℝ)⁻¹ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  unfold torsionPointRadius
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  have hp2 : ((p : ℝ) ^ (m + 1) * ((p : ℝ) - 1)) ≠ 0 := by
    have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    positivity
  rw [show (-(1 : ℝ) / ((p : ℝ) ^ (m + 1) * ((p : ℝ) - 1)) * (((p ^ (m + 1) * (p - 1) : ℕ)) : ℝ)) = -1 by
    have h3 : (p : ℝ) - 1 ≠ 0 := by linarith
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.out.one_lt.le, Nat.cast_one]
    field_simp]
  rw [Real.rpow_neg_one]

theorem exists_rootOfUnity_sub_one_norm_fixed (m : ℕ) : ∃ c : ℂ_[p], ‖c‖ = torsionPointRadius p m ∧
    ∀ σ : padicInertiaSubgroup p, isOneModPow p (m + 2) (inertiaCyclotomicCharVal p σ) → σ • c = c := by
  obtain ⟨ζ, hζ⟩ := AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂.exists_isPrimitiveRoot_prime_pow₃ (p := p) (m + 2)
  refine ⟨ζ - 1, ?_, fun σ hσ => ?_⟩
  · have h1 := norm_primitiveRoot_sub_one_pow_eq_inv (k := m + 1) hζ
    have h2 := levelRadius_pow_eq_inv_prime (p := p) m
    have hN : p ^ (m + 1) * (p - 1) ≠ 0 := by
      have := hp.out.one_lt
      exact Nat.mul_ne_zero (pow_ne_zero _ hp.out.ne_zero) (by omega)
    have hr0 : 0 ≤ torsionPointRadius p m := by unfold torsionPointRadius; positivity
    exact (pow_left_inj₀ (norm_nonneg _) hr0 hN).mp (h1.trans h2.symm)
  · have hfix := AbsoluteGrothendieck.SenDataFromTilt.J.smul_eq_of_pow_eq_one_of_isOneModPow hζ.pow_eq_one σ hσ
    show MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ (ζ - 1) = ζ - 1
    rw [map_sub, map_one]
    exact congrArg (· - 1) hfix

theorem exists_primitiveRoot_fixed_by_inertia {N : ℕ} (hN : 0 < N) (hpN : ¬ p ∣ N) :
    ∃ θ : ℂ_[p], IsPrimitiveRoot θ N ∧ ∀ σ : padicInertiaSubgroup p, σ • θ = θ := by
  haveI : NeZero (N : PadicAlgCl p) := ⟨Nat.cast_ne_zero.2 hN.ne'⟩
  obtain ⟨a, ha⟩ : ∃ a : PadicAlgCl p, IsPrimitiveRoot a N := HasEnoughRootsOfUnity.prim
  refine ⟨algebraMap (PadicAlgCl p) ℂ_[p] a, ha.map_of_injective (RingHom.injective (algebraMap (PadicAlgCl p) ℂ_[p])),
    fun σ => ?_⟩
  apply completedMaxUnramified_fix σ
  have hU : a ∈ padicPrimeToPRootsOfUnity p := ⟨N, hN, hpN, ha.pow_eq_one⟩
  have hK0 : a ∈ maxUnramified p := IntermediateField.subset_adjoin _ _ hU
  apply Subfield.le_topologicalClosure
  exact Subfield.mem_map.2 ⟨a, hK0, rfl⟩

theorem exists_norm_eval_eq_polyradiusGaussNorm {ρ : ℝ} (hρ0 : 0 < ρ) {c : ℂ_[p]} (hc : ‖c‖ = ρ) {h : MvPowerSeries (Fin 1) ℂ_[p]}
    (hh : h ∈ tateAlgebraEqualRadius ℂ_[p] 1 ρ) : ∃ N0 : ℕ, ∀ N, N0 ≤ N → 0 < N → ¬ p ∣ N →
      ∀ θ : ℂ_[p], IsPrimitiveRoot θ N →
        ∃ a : ℕ, ‖seriesEvalCp (c * θ ^ a) h‖ = polyradiusGaussNorm (fun _ : Fin 1 => ρ) h := by
  have hrh : ∀ _ : Fin 1, (0 : ℝ) < ρ := fun _ => hρ0
  by_cases h0 : polyradiusGaussNorm (fun _ : Fin 1 => ρ) h = 0
  · have hz : h = 0 := (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_eq_zero_iff hrh hh).mp h0
    refine ⟨0, fun N _ _ _ θ _ => ⟨0, ?_⟩⟩
    rw [h0, hz]; simp [seriesEvalCp]
  have hg : 0 < polyradiusGaussNorm (fun _ : Fin 1 => ρ) h :=
    lt_of_le_of_ne (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_nonneg _ _) (Ne.symm h0)
  set g := polyradiusGaussNorm (fun _ : Fin 1 => ρ) h with hgdef
  obtain ⟨N0, hN0⟩ := exists_gaussNorm_sub_seriesTruncInVariable_le (0 : Fin 1) hh (ε := g / 2) (by positivity)
  refine ⟨N0, fun N hNN hN hpN θ hθ => ?_⟩
  set tr := seriesTruncInVariable (0 : Fin 1) N0 h with htr
  have htrm : tr ∈ tateAlgebraEqualRadius ℂ_[p] 1 ρ := seriesTruncInVariable_mem 0 N0 h ρ
  have hθn : ‖θ‖ = 1 := padicComplex_norm_eq_one_of_pow_eq_one hN hθ.pow_eq_one
  set q : Fin N → Fin N → ℂ_[p] := fun k l =>
    if (l : ℕ) = 0 ∧ (k : ℕ) < N0 then coeff (Finsupp.single 0 (k : ℕ)) h * c ^ (k : ℕ) else 0 with hq
  obtain ⟨a, b, hab⟩ := exists_norm_coeff_le_norm_discrete_fourier_sum hN hpN hθ q
  have hQ : ∑ k' : Fin N, ∑ l' : Fin N, q k' l' * θ ^ ((a : ℕ) * k' + (b : ℕ) * l') =
      seriesEvalCp (c * θ ^ (a : ℕ)) tr := by
    have e1 : ∀ k' : Fin N, ∑ l' : Fin N, q k' l' * θ ^ ((a : ℕ) * k' + (b : ℕ) * l') =
        (if (k' : ℕ) < N0 then coeff (Finsupp.single 0 (k' : ℕ)) h * c ^ (k' : ℕ) else 0) *
          θ ^ ((a : ℕ) * k') := by
      intro k'
      rw [Finset.sum_eq_single (⟨0, hN⟩ : Fin N)]
      · simp [hq]
      · intro l' _ hl'
        have : (l' : ℕ) ≠ 0 := fun h0 => hl' (Fin.ext h0)
        simp [hq, this]
      · simp
    rw [Finset.sum_congr rfl fun k' _ => e1 k']
    show _ = seriesEvalInVariable (0 : Fin 1) (c * θ ^ (a : ℕ)) tr
    rw [seriesEvalInVariable_tr, Fin.sum_univ_eq_sum_range (fun k => (if k < N0 then coeff (Finsupp.single 0 k) h *
      c ^ k else 0) * θ ^ ((a : ℕ) * k)) N]
    rw [← Finset.sum_range_add_sum_Ico _ hNN]
    rw [Finset.sum_eq_zero (s := Finset.Ico N0 N) (fun k hk => by
      rw [Finset.mem_Ico] at hk; simp [show ¬ k < N0 by omega])]
    rw [add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [if_pos hk, mul_pow, ← pow_mul, mul_comm (a : ℕ) k]; ring
  set V := ‖seriesEvalCp (c * θ ^ (a : ℕ)) tr‖ with hV
  have hcoef : ∀ k, k < N0 → ‖coeff (Finsupp.single 0 k) h‖ * ρ ^ k ≤ V := by
    intro k hk
    have := hab ⟨k, by omega⟩ ⟨0, hN⟩
    rw [hQ] at this
    simpa [hq, hk, norm_mul, norm_pow, hc] using this
  have hV0 : 0 ≤ V := norm_nonneg _
  have htrV : polyradiusGaussNorm (fun _ : Fin 1 => ρ) tr ≤ V := by
    refine AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_le_of_forall_le hV0 fun t => ?_
    have ht : t = Finsupp.single 0 (t 0) := (Finsupp.unique_single t)
    rw [ht, Finsupp.prod_single_index (by simp), seriesTruncInVariable_coeff]
    split_ifs with hk
    · exact hcoef _ hk
    · simp [hV0]
  have hrest : polyradiusGaussNorm (fun _ : Fin 1 => ρ) (h - tr) ≤ g / 2 := hN0
  have hgtr : g ≤ polyradiusGaussNorm (fun _ : Fin 1 => ρ) tr := by
    have hsplit : h = tr + (h - tr) := by ring
    have := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_add_le_max hrh htrm (sub_mem hh htrm)
    rw [← hsplit] at this
    rcases le_max_iff.mp this with h1 | h1
    · exact h1
    · linarith
  have hx : ‖c * θ ^ (a : ℕ)‖ ≤ ρ := by rw [norm_mul, norm_pow, hθn, one_pow, mul_one, hc]
  have hsplit : seriesEvalCp (c * θ ^ (a : ℕ)) h =
      seriesEvalCp (c * θ ^ (a : ℕ)) tr + seriesEvalCp (c * θ ^ (a : ℕ)) (h - tr) := by
    rw [← AbsoluteGrothendieck.SenDataFromTilt.J.seriesEvalCp_add hx htrm (sub_mem hh htrm)]; congr 1; ring
  have hsmall : ‖seriesEvalCp (c * θ ^ (a : ℕ)) (h - tr)‖ < V := by
    have := AbsoluteGrothendieck.SenDataFromTilt.J.norm_seriesEvalCp_le_polyradiusGaussNorm hx (sub_mem hh htrm)
    linarith
  refine ⟨a, le_antisymm (AbsoluteGrothendieck.SenDataFromTilt.J.norm_seriesEvalCp_le_polyradiusGaussNorm hx hh) ?_⟩
  rw [hsplit, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hsmall), ← hV]
  exact (hgtr.trans htrV).trans (le_max_left _ _)

end

end AbsoluteGrothendieck.AbelRelationTateTwists.U
