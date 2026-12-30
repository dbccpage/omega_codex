import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.GaussNormReduction

namespace AbsoluteGrothendieck.UltrametricPolydiscs

open MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  {σ ι : Type} [Fintype σ] [Fintype ι]

def substLinearCombination (A : σ → MvPowerSeries σ K) (u h : ι → MvPowerSeries σ K) : MvPowerSeries σ K :=
  ∑ l : ι, u l * subst A (h l)

structure fr_D (A : σ → MvPowerSeries σ K) (u : ι → MvPowerSeries σ K) : Prop where
  c0 : ∀ i, constantCoeff (A i) = 0
  rA : ∀ i, IsInUnitTateAlgebra (A i)
  iA : ∀ i, HasIntegralCoeffs₃ (A i)
  ru : ∀ l, IsInUnitTateAlgebra (u l)
  iu : ∀ l, gn (u l) ≤ 1

variable {A : σ → MvPowerSeries σ K} {u : ι → MvPowerSeries σ K}

theorem fr_D.hs (D : fr_D A u) : HasSubst A := hasSubst_of_constantCoeff_zero D.c0

theorem fr_D.sub (D : fr_D A u) {f : MvPowerSeries σ K} (hf : IsInUnitTateAlgebra f) :
    IsInUnitTateAlgebra (subst A f) ∧ gn (subst A f) ≤ gn f := isInUnitTateAlgebra_subst_and_gaussNorm_le D.c0 D.rA D.iA hf

theorem substLinearCombination_isInUnitTateAlgebra_and_le (D : fr_D A u) {h : ι → MvPowerSeries σ K} {b : ℝ} (hb : 0 ≤ b)
    (hh : ∀ l, IsInUnitTateAlgebra (h l) ∧ gn (h l) ≤ b) : IsInUnitTateAlgebra (substLinearCombination A u h) ∧ gn (substLinearCombination A u h) ≤ b := by
  have h1 : ∀ l, IsInUnitTateAlgebra (u l * subst A (h l)) := fun l => (D.ru l).mul (D.sub (hh l).1).1
  refine ⟨isInUnitTateAlgebra_sum _ fun l _ => h1 l, gaussNorm_sum_le _ hb fun l _ => ⟨h1 l, ?_⟩⟩
  refine (gaussNorm_mul_le₂ (D.ru l) (D.sub (hh l).1).1).trans ?_
  exact (mul_le_of_le_one_left (gaussNorm_nonneg₂ _) (D.iu l)).trans ((D.sub (hh l).1).2.trans (hh l).2)

theorem substLinearCombination_add (D : fr_D A u) (h h' : ι → MvPowerSeries σ K) :
    substLinearCombination A u (h + h') = substLinearCombination A u h + substLinearCombination A u h' := by
  simp only [substLinearCombination, Pi.add_apply, subst_add D.hs, mul_add, Finset.sum_add_distrib]

theorem substLinearCombination_zero (D : fr_D A u) : substLinearCombination A u 0 = 0 := by
  have := substLinearCombination_add D 0 0
  rw [add_zero] at this
  exact left_eq_add.1 this

theorem substLinearCombination_mul (D : fr_D A u) (c : MvPowerSeries σ K) (h : ι → MvPowerSeries σ K) :
    substLinearCombination A u (fun l => h l * c) = substLinearCombination A u h * subst A c := by
  simp only [substLinearCombination, subst_mul D.hs, Finset.sum_mul, mul_assoc]

variable (A u) in
def fr_Ap (θ b : ℝ) (f : MvPowerSeries σ K) : Prop :=
  IsInUnitTateAlgebra f ∧ ∃ h : ι → MvPowerSeries σ K, (∀ l, IsInUnitTateAlgebra (h l) ∧ gn (h l) ≤ b) ∧ gn (f - substLinearCombination A u h) ≤ θ * b

theorem fr_ap_small (D : fr_D A u) {θ b : ℝ} (hb : 0 ≤ b) {f : MvPowerSeries σ K} (hf : IsInUnitTateAlgebra f)
    (h : gn f ≤ θ * b) : fr_Ap A u θ b f :=
  ⟨hf, 0, fun _ => ⟨isInUnitTateAlgebra_zero, by rw [Pi.zero_apply, gaussNorm_zero₂]; exact hb⟩, by
    rwa [substLinearCombination_zero D, sub_zero]⟩

theorem fr_ap_add (D : fr_D A u) {θ b : ℝ} (hb : 0 ≤ b) {f f' : MvPowerSeries σ K}
    (h : fr_Ap A u θ b f) (h' : fr_Ap A u θ b f') : fr_Ap A u θ b (f + f') := by
  obtain ⟨r, a, ha, e⟩ := h
  obtain ⟨r', a', ha', e'⟩ := h'
  refine ⟨r.add r', a + a', fun l => ⟨(ha l).1.add (ha' l).1,
    (gaussNorm_add_le_max₂ (ha l).1 (ha' l).1).trans (max_le (ha l).2 (ha' l).2)⟩, ?_⟩
  rw [substLinearCombination_add D, add_sub_add_comm]
  exact (gaussNorm_add_le_max₂ (r.sub (substLinearCombination_isInUnitTateAlgebra_and_le D hb ha).1) (r'.sub (substLinearCombination_isInUnitTateAlgebra_and_le D hb ha').1)).trans (max_le e e')

theorem fr_ap_sum (D : fr_D A u) {θ b : ℝ} (hθ : 0 ≤ θ) (hb : 0 ≤ b) {α : Type} (s : Finset α)
    {f : α → MvPowerSeries σ K} (h : ∀ i ∈ s, fr_Ap A u θ b (f i)) :
    fr_Ap A u θ b (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => fr_ap_add D hb)
    (fr_ap_small D hb isInUnitTateAlgebra_zero (by rw [gaussNorm_zero₂]; positivity)) h

theorem fr_ap_mul (D : fr_D A u) {θ b : ℝ} (hθ : 0 ≤ θ) (_hb : 0 ≤ b) {f c : MvPowerSeries σ K}
    (h : fr_Ap A u θ 1 f) (hc : IsInUnitTateAlgebra c) (hc1 : gn c ≤ b) : fr_Ap A u θ b (f * subst A c) := by
  obtain ⟨r, a, ha, e⟩ := h
  refine ⟨r.mul (D.sub hc).1, fun l => a l * c, fun l => ⟨(ha l).1.mul hc,
    (gaussNorm_mul_le₂ (ha l).1 hc).trans ((mul_le_of_le_one_left (gaussNorm_nonneg₂ _) (ha l).2).trans hc1)⟩, ?_⟩
  rw [substLinearCombination_mul D, ← sub_mul]
  refine (gaussNorm_mul_le₂ (r.sub (substLinearCombination_isInUnitTateAlgebra_and_le D zero_le_one ha).1) (D.sub hc).1).trans ?_
  rw [mul_one] at e
  exact mul_le_mul e ((D.sub hc).2.trans hc1) (gaussNorm_nonneg₂ _) hθ

theorem fr_ap_X (D : fr_D A u) {θ : ℝ} (hθ : 0 ≤ θ) {i : σ}
    (hX : ∀ l, fr_Ap A u θ 1 (X i * u l)) {f : MvPowerSeries σ K} (h : fr_Ap A u θ 1 f) :
    fr_Ap A u θ 1 (X i * f) := by
  obtain ⟨r, a, ha, e⟩ := h
  have r1 := r.sub (substLinearCombination_isInUnitTateAlgebra_and_le D zero_le_one ha).1
  have e1 : X i * f = X i * (f - substLinearCombination A u a) + ∑ l, X i * u l * subst A (a l) := by
    simp only [mul_assoc]
    rw [← Finset.mul_sum, ← mul_add, substLinearCombination, sub_add_cancel]
  rw [e1]
  refine fr_ap_add D zero_le_one (fr_ap_small D zero_le_one ((isInUnitTateAlgebra_X i).mul r1) ?_)
    (fr_ap_sum D hθ zero_le_one _ fun l _ => fr_ap_mul D hθ zero_le_one (hX l) (ha l).1 (ha l).2)
  refine (gaussNorm_mul_le₂ (isInUnitTateAlgebra_X i) r1).trans ?_
  rwa [gaussNorm_X, one_mul]

theorem fr_ap_monomial (D : fr_D A u) {θ : ℝ} (hθ : 0 ≤ θ)
    (hX : ∀ i l, fr_Ap A u θ 1 (X i * u l)) (I : σ →₀ ℕ) :
    ∀ f : MvPowerSeries σ K, fr_Ap A u θ 1 f → fr_Ap A u θ 1 (monomial I (1 : K) * f) := by
  induction I using Finsupp.induction_linear with
  | zero => intro f hf; rwa [monomial_zero_one, one_mul]
  | add I J hI hJ =>
    intro f hf
    have := hI _ (hJ f hf)
    rwa [← mul_assoc, monomial_mul_monomial, one_mul] at this
  | single i n =>
    intro f hf
    rw [← X_pow_eq]
    induction n with
    | zero => rwa [pow_zero, one_mul]
    | succ n ih => rw [pow_succ', mul_assoc]; exact fr_ap_X D hθ (hX i) ih

theorem fr_ap_all (D : fr_D A u) {θ : ℝ} (hθ : 0 < θ) (h1 : fr_Ap A u θ 1 1)
    (hX : ∀ i l, fr_Ap A u θ 1 (X i * u l)) {f : MvPowerSeries σ K} (hf : IsInUnitTateAlgebra f) :
    fr_Ap A u θ (gn f) f := by
  classical
  rcases (gaussNorm_nonneg₂ f).eq_or_lt with h0 | h0
  · exact fr_ap_small D (gaussNorm_nonneg₂ f) hf (by rw [← h0, mul_zero])
  have hfin : {I : σ →₀ ℕ | ¬ ‖coeff I f‖ < θ * gn f}.Finite :=
    Filter.eventually_cofinite.1 (((isInUnitTateAlgebra_iff_tendsto f).1 hf).eventually (gt_mem_nhds (mul_pos hθ h0)))
  have e : f = (f - ∑ I ∈ hfin.toFinset, monomial I (coeff I f)) +
      ∑ I ∈ hfin.toFinset, monomial I (coeff I f) := by ring
  have key : fr_Ap A u θ (gn f) ((f - ∑ I ∈ hfin.toFinset, monomial I (coeff I f)) +
      ∑ I ∈ hfin.toFinset, monomial I (coeff I f)) := by
    refine fr_ap_add D h0.le (fr_ap_small D h0.le (hf.sub (isInUnitTateAlgebra_sum _ fun I _ => isInUnitTateAlgebra_monomial _ _)) ?_)
      (fr_ap_sum D hθ.le h0.le _ fun I _ => ?_)
    · refine gaussNorm_le_of_norm_coeff_le (mul_pos hθ h0).le fun J => ?_
      rw [map_sub, map_sum]
      simp only [coeff_monomial]
      rw [Finset.sum_ite_eq]
      split_ifs with hJ
      · rw [sub_self, norm_zero]; exact (mul_pos hθ h0).le
      · rw [sub_zero]
        simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hJ
        exact hJ.le
    · have := fr_ap_mul D hθ.le h0.le (fr_ap_monomial D hθ.le hX I 1 h1) (isInUnitTateAlgebra_C (coeff I f))
        (by rw [gaussNorm_C₂]; exact norm_coeff_le_gaussNorm hf I)
      rwa [mul_one, subst_C, mul_comm, ← monomial_zero_eq_C_apply, monomial_mul_monomial, zero_add,
        mul_one] at this
  rwa [← e] at key

end

end AbsoluteGrothendieck.UltrametricPolydiscs
