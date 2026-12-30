import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Statement.Defs

namespace AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.TateAlgebraProperties₂ MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {g : ℕ}

theorem der_mono_mem (r : ℝ) (I : Fin g →₀ ℕ) (a : ℂ_[p]) :
    (monomial I a : MvPowerSeries (Fin g) ℂ_[p]) ∈ tateAlgebraEqualRadius ℂ_[p] g r :=
  isRestricted_monomial _ I a

theorem der_X_mem (r : ℝ) (i : Fin g) :
    (X i : MvPowerSeries (Fin g) ℂ_[p]) ∈ tateAlgebraEqualRadius ℂ_[p] g r :=
  isRestricted_monomial _ _ _

theorem der_C_mem (r : ℝ) (a : ℂ_[p]) :
    (C a : MvPowerSeries (Fin g) ℂ_[p]) ∈ tateAlgebraEqualRadius ℂ_[p] g r :=
  isRestricted_C _ a

theorem der_trunc {r : ℝ} {f : MvPowerSeries (Fin g) ℂ_[p]} (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] g r)
    {ε : ℝ} (hε : 0 < ε) : ∃ F : Finset (Fin g →₀ ℕ),
      polyradiusGaussNorm (fun _ : Fin g => r) (f - ∑ I ∈ F, monomial I (coeff I f)) ≤ ε := by
  classical
  have hfin : {I | ¬ ‖coeff I f‖ * I.prod ((fun _ : Fin g => r) · ^ ·) < ε}.Finite :=
    Filter.eventually_cofinite.mp
      ((show MvPowerSeries.IsRestricted (fun _ : Fin g => r) f from hf).eventually
        (gt_mem_nhds hε))
  refine ⟨hfin.toFinset, AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_le_of_forall_le hε.le fun J => ?_⟩
  rw [map_sub, map_sum]
  simp_rw [coeff_monomial]
  rw [Finset.sum_ite_eq]
  split_ifs with hJ
  · rw [sub_self, norm_zero, zero_mul]; exact hε.le
  · rw [sub_zero]
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hJ
    exact hJ.le

theorem der_gauss_neg (r : ℝ) (f : MvPowerSeries (Fin g) ℂ_[p]) :
    polyradiusGaussNorm (fun _ : Fin g => r) (-f) = polyradiusGaussNorm (fun _ : Fin g => r) f := by
  unfold polyradiusGaussNorm
  exact MvPowerSeries.gaussNorm_neg _ _ (fun x => norm_neg x) f

theorem der_gauss_sub {r : ℝ} (hr0 : 0 < r) {f h : MvPowerSeries (Fin g) ℂ_[p]}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] g r) (hh : h ∈ tateAlgebraEqualRadius ℂ_[p] g r) :
    polyradiusGaussNorm (fun _ : Fin g => r) (f - h) ≤
      max (polyradiusGaussNorm (fun _ : Fin g => r) f) (polyradiusGaussNorm (fun _ : Fin g => r) h) := by
  have := ((AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.tateAlgebraProperties_thm ℂ_[p] g).1 (fun _ => r) (fun _ => hr0)).2.1 f hf (-h) (neg_mem hh)
  rwa [← sub_eq_add_neg, der_gauss_neg] at this

theorem der_gauss_sum {r : ℝ} (hr0 : 0 < r) {ι : Type} (s : Finset ι)
    (x : ι → MvPowerSeries (Fin g) ℂ_[p]) (hx : ∀ i ∈ s, x i ∈ tateAlgebraEqualRadius ℂ_[p] g r) {b : ℝ}
    (hb : 0 ≤ b) (hxb : ∀ i ∈ s, polyradiusGaussNorm (fun _ : Fin g => r) (x i) ≤ b) :
    polyradiusGaussNorm (fun _ : Fin g => r) (∑ i ∈ s, x i) ≤ b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    unfold polyradiusGaussNorm
    rw [MvPowerSeries.gaussNorm_zero _ _ norm_zero]
    exact hb
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have hs : ∑ j ∈ s, x j ∈ tateAlgebraEqualRadius ℂ_[p] g r :=
      Subring.sum_mem _ fun j hj => hx j (Finset.mem_insert_of_mem hj)
    refine (((AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.tateAlgebraProperties_thm ℂ_[p] g).1 (fun _ => r) (fun _ => hr0)).2.1 _
      (hx i (Finset.mem_insert_self i s)) _ hs).trans (max_le (hxb i (Finset.mem_insert_self i s)) ?_)
    exact ih (fun j hj => hx j (Finset.mem_insert_of_mem hj))
      (fun j hj => hxb j (Finset.mem_insert_of_mem hj))

section Chain

variable {r : ℝ} (D : MvPowerSeries (Fin g) ℂ_[p] → MvPowerSeries (Fin g) ℂ_[p])

def DerivationChainRule (r : ℝ) (f : MvPowerSeries (Fin g) ℂ_[p]) : Prop :=
  f ∈ tateAlgebraEqualRadius ℂ_[p] g r ∧ D f = ∑ i, pderiv (R := ℂ_[p]) i f * D (X i)

variable (hadd : ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] g r, ∀ f' ∈ tateAlgebraEqualRadius ℂ_[p] g r, D (f + f') = D f + D f')
  (hsmul : ∀ (a : ℂ_[p]), ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] g r, D (C a * f) = C a * D f)
  (hleib : ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] g r, ∀ f' ∈ tateAlgebraEqualRadius ℂ_[p] g r, D (f * f') = D f * f' + f * D f')

include hleib in
theorem tate_derivation_one : D 1 = 0 := by
  have h := hleib 1 (Subring.one_mem _) 1 (Subring.one_mem _)
  simp only [mul_one, one_mul] at h
  linear_combination -h

include hadd in
theorem tate_derivation_zero : D 0 = 0 := by
  have h := hadd 0 (Subring.zero_mem _) 0 (Subring.zero_mem _)
  simp only [add_zero] at h
  linear_combination -h

include hadd hleib in
theorem derivationChainRule_add {f f' : MvPowerSeries (Fin g) ℂ_[p]} (hf : DerivationChainRule D r f)
    (hf' : DerivationChainRule D r f') : DerivationChainRule D r (f + f') := by
  refine ⟨add_mem hf.1 hf'.1, ?_⟩
  rw [hadd f hf.1 f' hf'.1, hf.2, hf'.2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_add, add_mul]

include hleib in
theorem derivationChainRule_mul {f f' : MvPowerSeries (Fin g) ℂ_[p]} (hf : DerivationChainRule D r f)
    (hf' : DerivationChainRule D r f') : DerivationChainRule D r (f * f') := by
  refine ⟨mul_mem hf.1 hf'.1, ?_⟩
  rw [hleib f hf.1 f' hf'.1, hf.2, hf'.2, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

include hsmul hleib in
theorem derivationChainRule_C (a : ℂ_[p]) : DerivationChainRule D r (C a) := by
  refine ⟨der_C_mem r a, ?_⟩
  have h := hsmul a 1 (Subring.one_mem _)
  rw [mul_one, tate_derivation_one D hleib, mul_zero] at h
  rw [h]
  simp

theorem derivationChainRule_X (i : Fin g) : DerivationChainRule D r (X i) := by
  classical
  refine ⟨der_X_mem r i, ?_⟩
  rw [Finset.sum_eq_single i]
  · rw [pderiv_X_self, one_mul]
  · intro j _ hj
    rw [pderiv_X_of_ne (Ne.symm hj), zero_mul]
  · intro hi; exact absurd (Finset.mem_univ i) hi

include hsmul hleib in
theorem derivationChainRule_X_pow (i : Fin g) (n : ℕ) : DerivationChainRule D r (X i ^ n) := by
  induction n with
  | zero => simpa using derivationChainRule_C D hsmul hleib (r := r) 1
  | succ n ihn => rw [pow_succ]; exact derivationChainRule_mul D hleib ihn (derivationChainRule_X D i)

include hadd hsmul hleib in
theorem derivationChainRule_monomial (I : Fin g →₀ ℕ) (a : ℂ_[p]) :
    DerivationChainRule D r (monomial I a) := by
  classical
  have e : (monomial I a : MvPowerSeries (Fin g) ℂ_[p]) = C a * I.prod fun s n => X s ^ n := by
    rw [← MvPowerSeries.monomial_one_eq, ← MvPowerSeries.monomial_zero_eq_C_apply,
      MvPowerSeries.monomial_mul_monomial, zero_add, mul_one]
  rw [e]
  refine derivationChainRule_mul D hleib (derivationChainRule_C D hsmul hleib a) ?_
  unfold Finsupp.prod
  induction I.support using Finset.induction_on with
  | empty => simpa using derivationChainRule_C D hsmul hleib (r := r) 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact derivationChainRule_mul D hleib (derivationChainRule_X_pow D hsmul hleib i (I i)) ih

include hadd hsmul hleib in
theorem derivationChainRule_poly (F : Finset (Fin g →₀ ℕ)) (c : (Fin g →₀ ℕ) → ℂ_[p]) :
    DerivationChainRule D r (∑ I ∈ F, monomial I (c I)) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    refine ⟨Subring.zero_mem _, ?_⟩
    rw [tate_derivation_zero D hadd]
    simp
  | insert I F hI ih =>
    rw [Finset.sum_insert hI]
    exact derivationChainRule_add D hadd hleib (derivationChainRule_monomial D hadd hsmul hleib I (c I)) ih

include hadd hsmul hleib in
theorem der_chain (hr0 : 0 < r)
    (hmem : ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] g r, D f ∈ tateAlgebraEqualRadius ℂ_[p] g r)
    (hbd : ∃ Cd : ℝ, ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] g r,
      polyradiusGaussNorm (fun _ : Fin g => r) (D f) ≤ Cd * polyradiusGaussNorm (fun _ : Fin g => r) f) :
    ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] g r, D f = ∑ i, pderiv (R := ℂ_[p]) i f * D (X i) := by
  obtain ⟨Cd, hCd⟩ := hbd
  have hI0 := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.tateAlgebraProperties_thm ℂ_[p] g
  have hnorm := hI0.1 (fun _ => r) (fun _ => hr0)
  have hmul := hI0.2.1 (fun _ => r) (fun _ => hr0)
  have hder := hI0.2.2.2.1 (fun _ => r) (fun _ => hr0)
  set gs := fun f : MvPowerSeries (Fin g) ℂ_[p] => polyradiusGaussNorm (fun _ : Fin g => r) f with hgs
  set Δ : MvPowerSeries (Fin g) ℂ_[p] → MvPowerSeries (Fin g) ℂ_[p] :=
    fun f => D f - ∑ i, pderiv (R := ℂ_[p]) i f * D (X i) with hΔ
  have hDX : ∀ i, D (X i) ∈ tateAlgebraEqualRadius ℂ_[p] g r := fun i => hmem _ (der_X_mem r i)
  have hmemΔ : ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] g r, Δ f ∈ tateAlgebraEqualRadius ℂ_[p] g r := fun f hf =>
    sub_mem (hmem f hf) (Subring.sum_mem _ fun i _ => mul_mem (hder i f hf).1 (hDX i))
  set M : ℝ := ∑ i, gs (D (X i)) with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun i _ => (hnorm.1 _ (hDX i)).1
  set C' : ℝ := max (max Cd 0) (M / r) with hC'
  have hC'0 : 0 ≤ C' := le_trans (le_max_right _ _) (le_max_left _ _)
  have hbdΔ : ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] g r, gs (Δ f) ≤ C' * gs f := by
    intro f hf
    have hf0 : 0 ≤ gs f := (hnorm.1 f hf).1
    refine (der_gauss_sub hr0 (hmem f hf)
      (Subring.sum_mem _ fun i _ => mul_mem (hder i f hf).1 (hDX i))).trans (max_le ?_ ?_)
    · refine (hCd f hf).trans ?_
      exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hf0
    · refine der_gauss_sum hr0 _ _ (fun i _ => mul_mem (hder i f hf).1 (hDX i))
        (mul_nonneg hC'0 hf0) fun i _ => ?_
      rw [hmul _ (hder i f hf).1 _ (hDX i)]
      have h1 := (hder i f hf).2
      have h2 : gs (D (X i)) ≤ M := Finset.single_le_sum (f := fun j => gs (D (X j)))
        (fun j _ => (hnorm.1 _ (hDX j)).1) (Finset.mem_univ i)
      calc gs (pderiv (R := ℂ_[p]) i f) * gs (D (X i)) ≤ (gs f / r) * M :=
            mul_le_mul h1 h2 (hnorm.1 _ (hDX i)).1 (div_nonneg hf0 hr0.le)
        _ = (M / r) * gs f := by ring
        _ ≤ C' * gs f := mul_le_mul_of_nonneg_right (le_max_right _ _) hf0
  have hΔadd : ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] g r, ∀ f' ∈ tateAlgebraEqualRadius ℂ_[p] g r, Δ (f + f') = Δ f + Δ f' := by
    intro f hf f' hf'
    simp only [hΔ]
    rw [hadd f hf f' hf']
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    ring
  intro f hf
  have hz : gs (Δ f) = 0 := by
    refine le_antisymm ?_ (hnorm.1 _ (hmemΔ f hf)).1
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    obtain ⟨F, hF⟩ := der_trunc hf (show 0 < ε / (C' + 1) by positivity)
    set P := ∑ I ∈ F, monomial I (coeff I f) with hP
    have hPP := derivationChainRule_poly D hadd hsmul hleib (r := r) F (fun I => coeff I f)
    have hPm : P ∈ tateAlgebraEqualRadius ℂ_[p] g r := hPP.1
    have hΔP : Δ P = 0 := by simp only [hΔ]; rw [hPP.2, sub_self]
    have hfP : f - P ∈ tateAlgebraEqualRadius ℂ_[p] g r := sub_mem hf hPm
    have e : Δ f = Δ (f - P) := by
      have := hΔadd (f - P) hfP P hPm
      rw [sub_add_cancel, hΔP, add_zero] at this
      exact this
    rw [e]
    refine (hbdΔ _ hfP).trans ?_
    calc C' * gs (f - P) ≤ C' * (ε / (C' + 1)) := mul_le_mul_of_nonneg_left hF hC'0
      _ ≤ ε := by
        rw [mul_div_assoc']
        rw [div_le_iff₀ (by positivity)]
        nlinarith
  have := (hnorm.1 _ (hmemΔ f hf)).2.1 hz
  simp only [hΔ] at this
  exact sub_eq_zero.1 this

end Chain

end

end AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator
