import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.LocalGroups.OpenStabilisers
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.TorusIntegral.RaySeriesClosure
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.Recurrences.MinimalRecurrence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.RecurrenceRationality
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.LocalZetaFunction GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc GeneralLinearForms.Proofs₂.ClassAdmissibilityAction GeneralLinearForms.Proofs₂.RecurrenceTranslateAction GeneralLinearForms.Proofs₂.MinimalRecurrence

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem fourierCoefficient_zero₂ [AdeleTopologyProperties k] (c : k) (j : ℕ) : coF c (0 : G k n → ℂ) j = 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    show step c _ (coF c 0 j) = 0
    rw [ih]
    funext g
    simp [step, RankinSelbergDefinitions.avg]

theorem sq_zero [AdeleTopologyProperties k] (v : Pl k) (c : k) ϖ (y : G k n) (j : ℕ) : RecurrencesAndSeparation.sq v c ϖ (0 : G k n → ℂ) y j = 0 := by
  unfold RecurrencesAndSeparation.sq co
  rw [fourierCoefficient_zero₂]; simp

theorem small (v : Pl k) {ρ : ℝ} (hρ : 0 < ρ) : ∃ σ₁ : ℝ, ∀ s : ℂ, σ₁ < s.re → ‖qs v s‖ < ρ := by
  have hq := q_gt v
  have lq := Real.log_pos hq
  refine ⟨-Real.log ρ / Real.log (q v), fun s hs => ?_⟩
  unfold qs
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), Real.rpow_def_of_pos (by linarith)]
  calc Real.exp (Real.log (q v) * (-s).re) < Real.exp (Real.log ρ) := by
        refine Real.exp_lt_exp.2 ?_
        rw [div_lt_iff₀ lq] at hs
        simp only [neg_re]
        nlinarith
    _ = ρ := Real.exp_log hρ

theorem rev_root (L : ℂ[X]) {α : ℂ} (hα : α ≠ 0) (h : L.reverse.eval α⁻¹ = 0) : L.eval α = 0 := by
  letI := invertibleOfNonzero hα
  have := Polynomial.eval₂_reverse_mul_pow (RingHom.id ℂ) α L
  rw [invOf_eq_inv, Polynomial.eval₂_id, Polynomial.eval₂_id, h, zero_mul] at this
  exact this.symm

theorem main : ClassAdmissibility.ClassFiniteTranslateCombination → ZetaIntegralWhittakerExpansion → WhittakerZetaIntegralRaySeries → CommonRecurrenceRoots → RecurrentSequenceRationalSeries → LocalZetaFunction.St_rat := by
  intro clA zW za rec2 rat0 k _ _ _ _ v μ _ f φ hφ Ψ hΨ
  obtain ⟨ϖ, hϖ⟩ := unif_ex v
  have recL : ∀ φ'' ∈ spn {v} φ, IsFixedByDiagonalUnits v φ'' → ∃ L : ℂ[X], L ≠ 0 ∧ (∀ y, gv v y = 1 → ∀ j, auxiliaryTransform L (RecurrencesAndSeparation.sq v 1 ϖ φ'' y) j = 0) ∧ ∀ α ≠ 0, L.eval α = 0 → Ray v f α := fun φ'' h1 h2 => by
    by_cases z : φ'' = 0
    · subst z
      refine ⟨1, one_ne_zero, fun y _ j => ?_, fun α _ h => absurd h (by simp)⟩
      rw [← Polynomial.monomial_zero_one, shf_monomial, sq_zero, mul_zero]
    · obtain ⟨ν, νon, rfl⟩ := exists_eq_act_of_mem_spn h1
      exact rec2 k v f _ ϖ hϖ (clA k f φ {v} ν hφ νon z) h2
  obtain ⟨N, g, e, he, hZ⟩ := zW k v μ f φ hφ Ψ hΨ
  choose y Nn m φ' N' m' c' σ hy hφ' hza using fun r => za k v μ f φ ϖ (g r) hϖ hφ Ψ hΨ
  choose L hL hrec hroot using fun p : (Σ r, Fin (Nn r)) => recL (φ' p.1 p.2) (hφ' p.1 p.2).1 (hφ' p.1 p.2).2
  choose R ρ hρ hsum using fun p : (Σ r, Fin (Nn r)) => rat0 (L p) (RecurrencesAndSeparation.sq v 1 ϖ (φ' p.1 p.2) (y p.1)) (hL p) (hrec p _ (hy p.1))
  choose τ hτ using fun p : (Σ r, Fin (Nn r)) => small v (hρ p)
  obtain ⟨l, hl⟩ : ∃ l : ℂ[X], l = ∏ p, (L p).reverse := ⟨_, rfl⟩
  let Pt : (Σ r, Fin (Nn r)) ⊕ (Σ r, Fin (N' r)) → ℂ[X] := Sum.elim (fun p => (∏ p' ∈ Finset.univ.erase p, (L p').reverse) * R p) (fun p => l * Polynomial.C (c' p.1 p.2))
  let mt : (Σ r, Fin (Nn r)) ⊕ (Σ r, Fin (N' r)) → ℤ := Sum.elim (fun p => m p.1 p.2) (fun p => m' p.1 p.2)
  let wt : (Σ r, Fin (Nn r)) ⊕ (Σ r, Fin (N' r)) → G k f.n → ℂ := Sum.elim (fun p => e p.1) (fun p => e p.1)
  let eqv := Fintype.equivFin (Σ t, Fin ((Pt t).natDegree + 1))
  obtain ⟨B₁, hB₁⟩ := (Set.finite_range σ).bddAbove
  obtain ⟨B₂, hB₂⟩ := (Set.finite_range τ).bddAbove
  refine ⟨l, _, fun r => mt (eqv.symm r).1 + ((eqv.symm r).2 : ℕ), fun r => (Pt (eqv.symm r).1).coeff (eqv.symm r).2 • wt (eqv.symm r).1,
    max (((f.n : ℝ) + 1) / 2) (max B₁ B₂), ?_, ?_, ?_, ?_⟩
  · rw [hl]
    exact Finset.prod_ne_zero_iff.2 fun p _ => by rw [Ne, Polynomial.reverse_eq_zero]; exact hL p
  · intro α hα hR
    rw [hl, Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.2 fun p _ h => hR (hroot p α hα (rev_root _ hα h))
  · intro r
    refine Submodule.smul_mem _ _ ?_
    rcases (eqv.symm r).1 with p | p
    · exact he p.1
    · exact he p.1
  · intro s hs x
    have s1 : ((f.n : ℝ) + 1) / 2 ≤ s.re := (lt_of_le_of_lt (le_max_left _ _) hs).le
    have s2 : ∀ r, σ r < s.re := fun r => lt_of_le_of_lt ((hB₁ (Set.mem_range_self r)).trans ((le_max_left _ _).trans (le_max_right _ _))) hs
    have s3 : ∀ p, ‖qs v s‖ < ρ p := fun p => hτ p s (lt_of_le_of_lt ((hB₂ (Set.mem_range_self p)).trans ((le_max_right _ _).trans (le_max_right _ _))) hs)
    obtain ⟨X, hX⟩ : ∃ X, X = qs v s := ⟨_, rfl⟩
    have X0 : X ≠ 0 := hX ▸ normCpow_place_ne_zero v s
    rw [← hX] at s3 ⊢
    have hl1 : ∀ p : (Σ r, Fin (Nn r)), l.eval X * ∑' j : ℕ, X ^ j * RecurrencesAndSeparation.sq v 1 ϖ (φ' p.1 p.2) (y p.1) j = (Pt (Sum.inl p)).eval X := fun p => by
      show _ = ((∏ p' ∈ Finset.univ.erase p, (L p').reverse) * R p).eval X
      rw [Polynomial.eval_mul, ← (hsum p X (s3 p)).2, hl, Polynomial.eval_prod, Polynomial.eval_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p)]
      ring
    have hl2 : ∀ p : (Σ r, Fin (N' r)), l.eval X * c' p.1 p.2 = (Pt (Sum.inr p)).eval X := fun p => by
      show _ = (l * Polynomial.C (c' p.1 p.2)).eval X
      simp
    have st1 : l.eval X * LocalGodementJacquetZeta μ (finitePlaceEmbedding v) Ψ φ s x = ∑ t, (Pt t).eval X * X ^ mt t * wt t x := by
      rw [hZ s x s1, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hza r s (s2 r), ← hX]
      simp only [← hl1, ← hl2]
      rw [add_mul, mul_add, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by
          show _ = _ * X ^ m r i * e r x
          ring
      · exact Finset.sum_congr rfl fun i _ => by
          show _ = _ * X ^ m' r i * e r x
          ring
    rw [st1]
    refine Eq.trans ?_ (Equiv.sum_comp eqv.symm (fun j : (Σ t, Fin ((Pt t).natDegree + 1)) => X ^ (mt j.1 + (j.2 : ℕ)) * ((Pt j.1).coeff j.2 • wt j.1) x)).symm
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [zpow_add₀ X0, zpow_natCast]
    show _ = _ * _ * ((Pt t).coeff d * wt t x)
    ring

end GeneralLinearForms.Proofs₂.RecurrenceRationality
