import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.VanishingCriterion.HaarAverages

namespace AbsoluteGrothendieck.SecondMomentDistributions.DigitCellVanishingCriterion
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem lev_exists (f : LocallyConstant (Lat p ι) ℂ_[p]) : ∃ n, Lev p f n := by
  obtain ⟨δ, hδ, hc⟩ := lebesgue_number_lemma_of_metric (isCompact_univ (X := Lat p ι))
    (c := fun y : Lat p ι => {x | f x = f y}) (fun y => f.isLocallyConstant.isOpen_fiber _)
    (fun x _ => Set.mem_iUnion.2 ⟨x, rfl⟩)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (p : ℝ) ^ (-(n : ℤ)) < δ := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt) : (p : ℝ)⁻¹ < 1)
    exact ⟨n, by rw [zpow_neg, zpow_natCast, ← inv_pow]; exact hn⟩
  refine ⟨n, fun x y hxy => ?_⟩
  obtain ⟨z, hz⟩ := hc x (Set.mem_univ _)
  have hx : x ∈ Metric.ball x δ := Metric.mem_ball_self hδ
  have hy : y ∈ Metric.ball x δ := by
    rw [Metric.mem_ball, dist_pi_lt_iff hδ]
    intro i
    rw [dist_eq_norm, norm_sub_rev]
    exact lt_of_le_of_lt (hxy i) hn
  have h1 : f x = f z := hz hx
  have h2 : f y = f z := hz hy
  rw [h1, h2]

def chosenLevel (f : LocallyConstant (Lat p ι) ℂ_[p]) : ℕ := Classical.choose (lev_exists f)

theorem N_spec (f : LocallyConstant (Lat p ι) ℂ_[p]) : Lev p f (chosenLevel f) :=
  Classical.choose_spec (lev_exists f)

theorem level_add₂ (f g : Lat p ι → ℂ_[p]) (n : ℕ) (hf : Lev p f n) (hg : Lev p g n) :
    Lev p (f + g) n := fun x y h => by simp [hf x y h, hg x y h]

theorem level_smul₂ (c : ℂ_[p]) (f : Lat p ι → ℂ_[p]) (n : ℕ) (hf : Lev p f n) :
    Lev p (c • f) n := fun x y h => by simp [hf x y h]

def haarDistribution : Dist p (Lat p ι) where
  toFun f := levelAverage (chosenLevel f) f
  map_add' f g := by
    set n := max (chosenLevel (f + g)) (max (chosenLevel f) (chosenLevel g))
    have h1 := level_mono₂ _ _ n (N_spec (f + g)) (by omega)
    have h2 := level_mono₂ _ _ n (N_spec f) (by omega)
    have h3 := level_mono₂ _ _ n (N_spec g) (by omega)
    rw [levelAverage_eq_of_level _ _ n (N_spec (f + g)) h1, levelAverage_eq_of_level _ _ n (N_spec f) h2,
      levelAverage_eq_of_level _ _ n (N_spec g) h3]
    simp only [levelAverage, LocallyConstant.add_apply, Finset.sum_add_distrib, mul_add]
  map_smul' c f := by
    set n := max (chosenLevel (c • f)) (chosenLevel f)
    have h1 := level_mono₂ _ _ n (N_spec (c • f)) (by omega)
    have h2 := level_mono₂ _ _ n (N_spec f) (by omega)
    rw [levelAverage_eq_of_level _ _ n (N_spec (c • f)) h1, levelAverage_eq_of_level _ _ n (N_spec f) h2]
    simp only [levelAverage, LocallyConstant.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]
    ring

theorem haarDistribution_eq_levelAverage (f : LocallyConstant (Lat p ι) ℂ_[p]) (n : ℕ) (hn : Lev p f n) :
    haarDistribution f = levelAverage n f := levelAverage_eq_of_level _ _ _ (N_spec f) hn

def preservesCongruences (T : Lat p ι → Lat p ι) : Prop :=
  ∀ n x y, (∀ i, ‖x i - y i‖ ≤ InvPrimePow₂ p n) ↔ (∀ i, ‖T x i - T y i‖ ≤ InvPrimePow₂ p n)

theorem haarDistribution_invariant (T : Lat p ι → Lat p ι) (hT : preservesCongruences T) : Inv p haarDistribution T := by
  intro f g hg
  set n := chosenLevel f
  have hf := N_spec f
  have hgl : Lev p g n := fun x y h => by rw [hg, hg]; exact hf _ _ ((hT n x y).1 h)
  rw [haarDistribution_eq_levelAverage g n hgl, haarDistribution_eq_levelAverage f n hf, levelAverage, levelAverage]
  congr 1
  let τ : (ι → Fin (p ^ n)) → (ι → Fin (p ^ n)) := fun a => latticeResidues n (T (latticeResidueLift n a))
  have hτ : Function.Injective τ := by
    intro a b hab
    have h1 := (latticeReduction_eq_iff n _ _).1 hab
    have h2 := (hT n _ _).2 h1
    have h3 := (latticeReduction_eq_iff n _ _).2 h2
    rwa [latticeReduction_lift, latticeReduction_lift] at h3
  have hb : Function.Bijective τ := Finite.injective_iff_bijective.1 hτ
  have hval : ∀ a, g (latticeResidueLift n a) = f (latticeResidueLift n (τ a)) := fun a => by
    rw [hg]; exact hf _ _ (norm_sub_lift_latticeReduction_le n _)
  simp_rw [hval]
  exact hb.sum_comp (fun a => f (latticeResidueLift n a))

theorem norm_haarDistribution_le (f : LocallyConstant (Lat p ι) ℂ_[p]) (n : ℕ) (hn : Lev p f n)
    (h1 : ∀ x, ‖f x‖ ≤ 1) : ‖haarDistribution f‖ ≤ (p : ℝ) ^ (n * Fintype.card ι) := by
  rw [haarDistribution_eq_levelAverage f n hn, levelAverage, norm_mul, norm_inv, norm_pow, padicComplex_norm_prime₃, inv_pow, inv_inv]
  have : ‖∑ a : ι → Fin (p ^ n), f (latticeResidueLift n a)‖ ≤ 1 :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one (fun a _ => h1 _)
  have hp0 : (0 : ℝ) ≤ (p : ℝ) ^ (n * Fintype.card ι) := by positivity
  nlinarith

theorem haarDistribution_one : haarDistribution (1 : LocallyConstant (Lat p ι) ℂ_[p]) = 1 := by
  rw [haarDistribution_eq_levelAverage _ 0 (fun x y _ => rfl), levelAverage]
  simp only [pow_zero, zero_mul, inv_one, one_mul, LocallyConstant.coe_one, Pi.one_apply,
    Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero, one_pow, Nat.cast_one]

theorem preservesCongruences_add_const (t : Lat p ι) : preservesCongruences (fun x : Lat p ι => x + t) := by
  intro n x y
  simp only [Pi.add_apply, add_sub_add_right_eq_sub]

theorem H_char (ψ : LocallyConstant (Lat p ι) ℂ_[p]) (h0 : ψ 0 = 1)
    (hm : ∀ x y, ψ (x + y) = ψ x * ψ y) : ‖haarDistribution ψ‖ ≤ 1 := by
  by_cases h : ∀ x, ψ x = 1
  · have : ψ = 1 := LocallyConstant.ext h
    rw [this, haarDistribution_one, norm_one]
  · push_neg at h
    obtain ⟨t, ht⟩ := h
    have hinv := haarDistribution_invariant _ (preservesCongruences_add_const t) ψ (ψ t • ψ) (fun x => by
      rw [LocallyConstant.smul_apply, smul_eq_mul, hm, mul_comm])
    rw [map_smul, smul_eq_mul] at hinv
    have : (ψ t - 1) * haarDistribution ψ = 0 := by rw [sub_mul, hinv, one_mul, sub_self]
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd (sub_eq_zero.1 h') ht
    · rw [h', norm_zero]; exact zero_le_one

theorem H_rat (f : LocallyConstant (Lat p ι) ℂ_[p])
    (hf : ∀ x, f x ∈ Set.range (algebraMap ℚ_[p] ℂ_[p])) :
    haarDistribution f ∈ Set.range (algebraMap ℚ_[p] ℂ_[p]) := by
  rw [haarDistribution_eq_levelAverage f _ (N_spec f), levelAverage, ← RingHom.coe_range]
  refine Subring.mul_mem _ ?_ (Subring.sum_mem _ (fun a _ => ?_))
  · refine ⟨(((p : ℚ_[p]) ^ (chosenLevel f * Fintype.card ι))⁻¹), ?_⟩
    simp
  · exact RingHom.mem_range.2 (hf _)

theorem rat_ind {X : Type} [TopologicalSpace X] (f : LocallyConstant X ℂ_[p]) (S : Set X)
    (h : IsInd p f S) : ∀ x, f x ∈ Set.range (algebraMap ℚ_[p] ℂ_[p]) := by
  intro x
  by_cases hx : x ∈ S
  · rw [(h x).1 hx]; exact ⟨1, map_one _⟩
  · rw [(h x).2 hx]; exact ⟨0, map_zero _⟩

theorem forall_norm_indicator_le_one {X : Type} [TopologicalSpace X] (f : LocallyConstant X ℂ_[p]) (S : Set X)
    (h : IsInd p f S) : ∀ x, ‖f x‖ ≤ 1 := by
  intro x
  by_cases hx : x ∈ S
  · rw [(h x).1 hx, norm_one]
  · rw [(h x).2 hx, norm_zero]; exact zero_le_one

end
end AbsoluteGrothendieck.SecondMomentDistributions.DigitCellVanishingCriterion
