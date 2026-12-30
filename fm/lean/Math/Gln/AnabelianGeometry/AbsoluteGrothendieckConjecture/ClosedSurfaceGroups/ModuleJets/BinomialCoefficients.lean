import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ModuleJets.PolynomialFunctions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.BinomialSeries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.IwasawaAlgebraModules.IdealsAndModules
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.Statement

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.ModuleJets
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.GaussFieldAbelConverse MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ}

theorem coeff_prod_binomial_series (a : Fin h → ℤ_[p]) (s : Finset (Fin h)) : ∀ I : Fin h →₀ ℕ,
    coeff I (∏ j ∈ s, onePlusXPadicPow p j (a j)) =
      if ∀ j ∉ s, I j = 0 then ∏ j ∈ s, Ring.choose (a j) (I j) else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => intro I; simp [coeff_one, Finsupp.ext_iff]
  | insert i s hi ih =>
    intro I
    rw [Finset.prod_insert hi, Finset.prod_insert hi, coeff_mul,
      Finset.sum_eq_single (Finsupp.single i (I i), I.erase i)]
    · have e1 : (∀ j ∉ s, I.erase i j = 0) ↔ ∀ j ∉ insert i s, I j = 0 := by
        refine ⟨fun H j hj => ?_, fun H j hj => ?_⟩
        · rw [Finset.mem_insert, not_or] at hj
          simpa [Finsupp.erase_ne hj.1] using H j hj.2
        · by_cases e : j = i
          · simp [e]
          · rw [Finsupp.erase_ne e]; exact H j (by simp [e, hj])
      have e2 : ∏ j ∈ s, Ring.choose (a j) (I.erase i j) = ∏ j ∈ s, Ring.choose (a j) (I j) :=
        Finset.prod_congr rfl fun j hj => by rw [Finsupp.erase_ne (ne_of_mem_of_not_mem hj hi)]
      rw [AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices.coeff_binomialPower_eq_choose, ih]
      simp only [Finsupp.single_eq_same, if_true, e1, e2, mul_ite, mul_zero]
    · rintro ⟨M, M'⟩ hM hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hM
      rw [AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices.coeff_binomialPower_eq_choose, ih]
      split_ifs with h1 h2
      · refine absurd ?_ hne
        have h3 : M i = I i := by rw [← hM]; simp [h2 i hi]
        have h4 : M = Finsupp.single i (I i) := by rw [← h3]; exact h1
        refine Prod.ext h4 (add_left_cancel (a := M) ?_)
        rw [show M + (M, M').2 = I from hM, h4]
        exact (Finsupp.single_add_erase i I).symm
      · exact mul_zero _
      · exact zero_mul _
      · exact zero_mul _
    · intro hn
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (Finsupp.single_add_erase i I)) hn

theorem coeff_zero_groupLike (a : Fin h → ℤ_[p]) : coeff 0 (th p a) = 1 := by simp [th, coeff_prod_binomial_series]

theorem th_rec (a : Fin h → ℤ_[p]) (I : Fin h →₀ ℕ) (i : Fin h) :
    ((I i + 1 : ℕ) : ℤ_[p]) * coeff (Finsupp.single i 1 + I) (th p a) = (a i - I i) * coeff I (th p a) := by
  classical
  simp only [th, coeff_prod_binomial_series, Finset.mem_univ, not_true, IsEmpty.forall_iff, implies_true, if_true]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    Finset.prod_congr rfl fun j hj => by
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj), zero_add]]
  have := Ring.choose_smul_choose (a i) (Nat.le_succ (I i))
  simp only [Nat.succ_eq_add_one, Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
    nsmul_eq_mul] at this
  rw [Finsupp.add_apply, Finsupp.single_eq_same, add_comm 1 (I i), ← mul_assoc, this]
  ring

def lowOrderCoeffSpan (p : ℕ) [Fact p.Prime] (h j : ℕ) : Submodule ℂ_[p] (padicIntMvPowerSeries p h → ℂ_[p]) :=
  Submodule.span ℂ_[p] {ψ | ∃ I : Fin h →₀ ℕ, I.degree < j ∧ ψ = fun f => zc p (coeff I f)}

variable {X : Type} (a : X → Fin h → ℤ_[p])

theorem binomial_coeff_recurrence (I : Fin h →₀ ℕ) (i : Fin h) :
    (fun v => zc p (a v i)) * (fun v => zc p (coeff I (th p (a v)))) =
      ((I i + 1 : ℕ) : ℂ_[p]) • (fun v => zc p (coeff (Finsupp.single i 1 + I) (th p (a v)))) +
        (I i : ℂ_[p]) • fun v => zc p (coeff I (th p (a v))) := by
  funext v
  have := congrArg (zc p) (th_rec (a v) I i)
  simp only [map_mul, map_sub, map_natCast] at this
  simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, this]
  ring

theorem bin_Q (j : ℕ) : ∀ I : Fin h →₀ ℕ, I.degree < j →
    (fun v => zc p (coeff I (th p (a v)))) ∈ polynomialFunctions₂ (fun i v => zc p (a v i)) j := by
  induction j with
  | zero => intro I hI; omega
  | succ j ih =>
    intro I hI
    by_cases h0 : I = 0
    · subst h0; simpa only [coeff_zero_groupLike] using const_mem_polynomialFunctions₂ _ j
    · obtain ⟨i, hi⟩ : ∃ i, I i ≠ 0 := by
        by_contra hn; push Not at hn; exact h0 (Finsupp.ext hn)
      obtain ⟨t, rfl⟩ : ∃ t, I = Finsupp.single i 1 + t :=
        ⟨I - Finsupp.single i 1, (add_tsub_cancel_of_le (Finsupp.single_le_iff.2 (by omega))).symm⟩
      have ht := ih t (by simp only [map_add, Finsupp.degree_single] at hI; omega)
      have h1 := sub_mem (Q_x ht i) (Submodule.smul_mem _ (t i : ℂ_[p]) (polynomialFunctions_mono (Nat.le_succ j) ht))
      rw [binomial_coeff_recurrence, add_sub_cancel_right] at h1
      exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 (by omega))).1 h1

theorem moduleJet_Q_bin (j : ℕ) : polynomialFunctions₂ (fun i v => zc p (a v i)) j ≤
    (lowOrderCoeffSpan p h j).map (LinearMap.funLeft ℂ_[p] ℂ_[p] fun v => th p (a v)) := by
  refine polynomialFunctions_induction (fun j => (lowOrderCoeffSpan p h j).map (LinearMap.funLeft ℂ_[p] ℂ_[p] fun v => th p (a v)))
    (fun j => ⟨_, Submodule.subset_span ⟨0, by simp, rfl⟩, funext fun v => by
      show zc p (coeff 0 (th p (a v))) = 1
      rw [coeff_zero_groupLike, map_one]⟩)
    (fun j i g h0 hg => ?_) j
  clear h0
  obtain ⟨ψ, hψ, rfl⟩ := hg
  induction hψ using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨I, hI, rfl⟩ := h
    refine (binomial_coeff_recurrence a I i).symm ▸ add_mem (Submodule.smul_mem _ _ ⟨_, Submodule.subset_span ⟨_, ?_, rfl⟩, rfl⟩)
      (Submodule.smul_mem _ _ ⟨_, Submodule.subset_span ⟨_, by omega, rfl⟩, rfl⟩)
    simp only [map_add, Finsupp.degree_single]; omega
  | zero => rw [map_zero, mul_zero]; exact zero_mem _
  | add f g _ _ hf hg => rw [map_add, mul_add]; exact add_mem hf hg
  | smul c f _ hf => rw [map_smul, mul_smul_comm]; exact Submodule.smul_mem _ _ hf

theorem coeffFunctional_map_add {j : ℕ} {ψ : padicIntMvPowerSeries p h → ℂ_[p]} (hψ : ψ ∈ lowOrderCoeffSpan p h j) (f g : padicIntMvPowerSeries p h) :
    ψ (f + g) = ψ f + ψ g := by
  induction hψ using Submodule.span_induction with
  | mem _ h => obtain ⟨I, -, rfl⟩ := h; simp
  | zero => simp
  | add f g _ _ hf hg => simp only [Pi.add_apply, hf, hg]; ring
  | smul c f _ hf => simp only [Pi.smul_apply, hf, smul_add]

theorem coeffFunctional_th_mul_mem_polynomials {j : ℕ} {ψ : padicIntMvPowerSeries p h → ℂ_[p]} (hψ : ψ ∈ lowOrderCoeffSpan p h j) (f : padicIntMvPowerSeries p h) :
    (fun v => ψ (th p (a v) * f)) ∈ polynomialFunctions₂ (fun i v => zc p (a v i)) j := by
  classical
  induction hψ using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨I, hI, rfl⟩ := h
    have e : (fun v => zc p (coeff I (th p (a v) * f))) = ∑ q ∈ Finset.HasAntidiagonal.antidiagonal I,
        zc p (coeff q.2 f) • fun v => zc p (coeff q.1 (th p (a v))) := by
      funext v
      simp only [coeff_mul, map_sum, map_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    refine e ▸ Submodule.sum_mem _ fun q hq => Submodule.smul_mem _ _ (bin_Q a j _ ?_)
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hq, map_add] at hI
    omega
  | zero => exact zero_mem _
  | add f g _ _ hf hg => exact add_mem hf hg
  | smul c f _ hf => exact Submodule.smul_mem _ c hf

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.ModuleJets
