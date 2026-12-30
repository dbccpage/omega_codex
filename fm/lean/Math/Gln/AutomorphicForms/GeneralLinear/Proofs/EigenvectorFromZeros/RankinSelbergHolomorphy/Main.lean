import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.RankinSelbergHolomorphy.InductionOnPlaces

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankinSelbergHolomorphy
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros
open GeneralLinearForms.IwahoriForms GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.ReductionTheory

theorem main : AdelicBasicFactsHold → ConverseTheoremPreliminaries.GaugeDominatedZetaHalfPlane → GammaMultiplicativity.St_lap → WhittakerSummandGaugeDominated → WhittakerSumExpansion → RankinSelbergIntegralEntire → RankinSelbergIntegralTemperedCase → RankinSelbergEulerProduct₂ → RankinSelbergIntegralZeros := by
  intro K hzt hlap hG hX hb hst he k _ _ _ _ J v c S a l F Θ aw E α φ h S'' b ν W hl hE hRb hlt hN hPure hT hS0 hv hPar hnd hb1
    hν hint z hz s hs
  by_cases hφ : φ = 0
  · simp [hφ]
  have C := K.cmp k (J + 1 + 1)
  obtain ⟨φb, eb, hi⟩ := exists_boundedContinuous_of_isCuspForm h
  have hx1 : l + E < (l + E + ht v α) / 2 := by linarith
  have hx2 : (l + E + ht v α) / 2 < ht v α := by linarith
  have hfin : ∀ g : G k (J + 1 + 1), {u : Pl k | ¬ gv u g ∈ KO u (J + 1 + 1)}.Finite := fun g =>
    Filter.eventually_cofinite.1 (C.ae g)
  obtain ⟨Sg, hSg, H, π, dH, hEu, hz0⟩ := hN ⟨J + 1, J.succ_pos, φ, h⟩ S'' b rfl hT hS0 hv hPar hnd
    (S ∪ S'' ∪ ν.support.biUnion fun g => (hfin g).toFinset)
  have hS : S ⊆ Sg := fun u hu => hSg (Finset.mem_union_left _ (Finset.mem_union_left _ hu))
  have hcl : InCuspidalClass ⟨J + 1, J.succ_pos, φ, h⟩ φ := by
    refine ⟨h, ?_, hPure.2.1⟩
    have : ∀ᶠ u in cofinite, u ∉ S'' := by
      rw [Filter.eventually_cofinite]; simp
    filter_upwards [this] with u hu
    exact ⟨b u, hPar u hu, hPar u hu⟩
  have T : ∀ g ∈ ν.support, ∃ (Eg : ℂ → ℂ) (σ : ℝ), DifferentiableOn ℂ Eg {s | (l + E + ht v α) / 2 < s.re} ∧ ∀ s : ℂ, σ < s.re →
      Integrable (fun y => F (uh y * g) * φ y * exp ((s - 1 / 2) * lnd y)) (qm k (J + 1) (J + 1)) ∧
      ∫ y, F (uh y * g) * φ y * exp ((s - 1 / 2) * lnd y) ∂qm k (J + 1) (J + 1) = Eg s * (H s / π.eval s) := by
    intro g hg
    have hol := hol_all hb hst W φ h hE hRb hT hx1 (Sg \ S) g (hν g hg) φ hcl
    rw [Finset.union_sdiff_of_subset hS] at hol
    have := term hzt hG hX he W φb hi b Sg (fun s => H s / π.eval s) hS g (hν g hg) (fun u hu => ?_) hEu _ (by rw [eb]; exact hol)
    · rw [eb] at this; exact this
    · have hu'' : u ∉ S'' := fun h' => hu (hSg (Finset.mem_union_left _ (Finset.mem_union_right _ h')))
      refine ⟨?_, by rw [eb]; exact hPar u hu'', b_nz hφ (hPar u hu'')⟩
      by_contra hk
      exact hu (hSg (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨g, hg, (hfin g).mem_toFinset.2 hk⟩)))
  choose! Eg σg hT' using T
  have hre : s.re = ht v α := re_of (q v) (by have := (K.q1 k).1 v; linarith) α z s (hb1 z hz) hs
  have hZ : Differentiable ℂ fun s : ℂ => ∫ x, (ν.sum fun g e => e * F (uh x * g)) * φ x * exp ((s - 1 / 2) * lnd x) ∂qm k (J + 1) (J + 1) :=
    (hlap _ (qm k (J + 1) (J + 1)) lnd (fun x => (ν.sum fun g e => e * F (uh x * g)) * φ x)
      (GeneralLinearForms.Proofs₂.BandIdentityComparison.logDet_continuous K.ln).measurable hint).comp (differentiable_id.sub_const (1 / 2))
  refine fin _ H (fun s => ∑ g ∈ ν.support, ν g * Eg g s) π ((l + E + ht v α) / 2) (∑ g ∈ ν.support, |σg g|) (by linarith) hZ dH
    (DifferentiableOn.fun_sum fun g hg => (hT' g hg).1.const_mul _) (fun s hs' => ?_) s (by rw [hre]; exact hx2)
    (hz0 s z hz hs).1 (hz0 s z hz hs).2
  have hσ : ∀ g ∈ ν.support, σg g < s.re := fun g hg =>
    lt_of_le_of_lt ((le_abs_self _).trans (Finset.single_le_sum (f := fun g => |σg g|) (fun _ _ => abs_nonneg _) hg)) hs'
  simp only [Finsupp.sum, Finset.sum_mul]
  rw [integral_finset_sum]
  · refine Finset.sum_congr rfl fun g hg => ?_
    simp only [mul_assoc (ν g)]
    rw [integral_const_mul]
    rw [((hT' g hg).2 s (hσ g hg)).2]
  · intro g hg
    simp only [mul_assoc (ν g)]
    exact ((hT' g hg).2 s (hσ g hg)).1.const_mul _

end GeneralLinearForms.Proofs₂.RankinSelbergHolomorphy
