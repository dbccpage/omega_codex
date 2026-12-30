import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.MaximalIdealPowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.BinomialSeries

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices

open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ MvPowerSeries

noncomputable section

variable (p : ℕ) [Fact p.Prime] {d : ℕ}

def finOneEmbeddingAt (j : Fin d) : Fin 1 ↪ Fin d := ⟨fun _ => j, fun a b _ => Subsingleton.elim a b⟩

theorem coeff_subst_single_variable {R : Type} [CommRing R] (j : Fin d) (f : MvPowerSeries (Fin 1) R)
    (M : Fin d →₀ ℕ) :
    coeff M (subst (fun _ : Fin 1 => (X j : MvPowerSeries (Fin d) R)) f) =
      if M = Finsupp.single j (M j) then coeff (Finsupp.single 0 (M j)) f else 0 := by
  classical
  have hr : subst (fun _ : Fin 1 => (X j : MvPowerSeries (Fin d) R)) f = rename (finOneEmbeddingAt j) f := by
    rw [rename_eq_subst]; rfl
  rw [hr]
  split_ifs with hM
  · conv_lhs => rw [hM]
    rw [show Finsupp.single j (M j) = Finsupp.embDomain (finOneEmbeddingAt j) (Finsupp.single 0 (M j)) by
      rw [Finsupp.embDomain_single]; rfl]
    rw [coeff_embDomain_rename]
  · rw [coeff_rename_eq_zero]
    rintro ⟨x, hx⟩
    apply hM
    rw [← hx, ← Finsupp.embDomain_eq_mapDomain]
    have hx0 : x = Finsupp.single 0 (x 0) :=
      Finsupp.ext fun s => by rw [Subsingleton.elim s 0]; simp
    rw [hx0, Finsupp.embDomain_single]
    show Finsupp.single j (x 0) = Finsupp.single j ((Finsupp.single j (x 0)) j)
    simp

theorem coeff_binomialPower_eq_choose (j : Fin d) (c : ℤ_[p]) (M : Fin d →₀ ℕ) :
    coeff M (onePlusXPadicPow p j c) = if M = Finsupp.single j (M j) then Ring.choose c (M j) else 0 := by
  unfold onePlusXPadicPow
  rw [coeff_subst_single_variable]
  split_ifs <;> simp [coeff_padicBinomialSeries]

theorem map_binomialPower_eq_binomialPowerOver (j : Fin d) (c : ℤ_[p]) :
    MvPowerSeries.map (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]) (onePlusXPadicPow p j c) =
      binomialPowerOver (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]) j c :=
  map_padicBinomialPow_eq_subst _ j c

theorem mvPowerSeries_map_padicInt_injective :
    Function.Injective (MvPowerSeries.map (σ := Fin d) (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p])) :=
  mvPowerSeries_map_injective (fun _ _ h => Subtype.ext h)

theorem binomialPower_add (j : Fin d) (c c' : ℤ_[p]) :
    onePlusXPadicPow p j (c + c') = onePlusXPadicPow p j c * onePlusXPadicPow p j c' := by
  apply mvPowerSeries_map_padicInt_injective p
  rw [map_mul, map_binomialPower_eq_binomialPowerOver, map_binomialPower_eq_binomialPowerOver, map_binomialPower_eq_binomialPowerOver, binomialPowerOver_add]

theorem binomialPower_natCast (j : Fin d) (n : ℕ) : onePlusXPadicPow p j (n : ℤ_[p]) = (1 + X j) ^ n := by
  apply mvPowerSeries_map_padicInt_injective p
  rw [map_binomialPower_eq_binomialPowerOver, map_pow, map_add, map_one, map_X]
  unfold binomialPowerOver
  rw [padicBinomialSeries_natCast, subst_pow (hasSubst_const_X j), subst_add (hasSubst_const_X j),
    subst_X (hasSubst_const_X j), mvPowerSeries_subst_one (hasSubst_const_X j)]

theorem prime_pow_sub_dvd_of_dvd_natCast_mul {k n : ℕ} (hn : 1 ≤ n) {t : ℤ_[p]}
    (h : (p : ℤ_[p]) ^ k ∣ (n : ℤ_[p]) * t) : (p : ℤ_[p]) ^ (k - n) ∣ t := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨v, u, hu, hnu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) p hp.ne_one
  have hvn : v < n := by
    have h1 : p ^ v ≤ n := by
      rw [hnu]; exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (by rintro rfl; simp at hu))
    exact (Nat.pow_lt_pow_iff_right hp.one_lt).1 (lt_of_le_of_lt h1 (Nat.lt_pow_self hp.one_lt))
  have huU : IsUnit (u : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
    exact (Nat.Prime.coprime_iff_not_dvd hp).2 hu
  rw [hnu, Nat.cast_mul, Nat.cast_pow, mul_comm ((p : ℤ_[p]) ^ v), mul_assoc,
    IsUnit.dvd_mul_left huU] at h
  by_cases hkv : k ≤ v
  · rw [show k - n = 0 by omega, pow_zero]; exact one_dvd _
  · have hpv : (p : ℤ_[p]) ^ v ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero)
    rw [show k = v + (k - v) by omega, pow_add] at h
    have h2 := (mul_dvd_mul_iff_left hpv).1 h
    exact (pow_dvd_pow _ (by omega)).trans h2

theorem choose_dvd (k : ℕ) (b : ℤ_[p]) {n : ℕ} (hn : 1 ≤ n) :
    (p : ℤ_[p]) ^ (k - n) ∣ Ring.choose ((p : ℤ_[p]) ^ k * b) n := by
  apply prime_pow_sub_dvd_of_dvd_natCast_mul p hn
  have h := Ring.choose_smul_choose ((p : ℤ_[p]) ^ k * b) hn
  rw [Nat.choose_one_right, Ring.choose_one_right, nsmul_eq_mul] at h
  rw [h, mul_assoc]
  exact dvd_mul_right _ _

theorem binomialPower_pow_mul_sub_one_mem_pow (j : Fin d) (k : ℕ) (b : ℤ_[p]) :
    onePlusXPadicPow p j ((p : ℤ_[p]) ^ k * b) - 1 ∈ padicSeriesMaximalIdeal p d ^ k := by
  classical
  rw [mem_maximalIdeal_pow_iff_dvd_coeff₂]
  intro M
  rw [map_sub, coeff_binomialPower_eq_choose, coeff_one]
  by_cases hM : M = Finsupp.single j (M j)
  · rw [if_pos hM]
    by_cases h0 : M j = 0
    · have : M = 0 := by rw [hM, h0, Finsupp.single_zero]
      rw [if_pos this, h0, Ring.choose_zero_right, sub_self]
      exact dvd_zero _
    · have hM0 : M ≠ 0 := fun h => h0 (by rw [h]; rfl)
      rw [if_neg hM0, sub_zero]
      have hdeg : M.degree = M j := by
        conv_lhs => rw [hM]
        simp
      rw [hdeg]
      exact choose_dvd p k b (Nat.one_le_iff_ne_zero.2 h0)
  · have hM0 : M ≠ 0 := fun h => hM (by rw [h]; simp)
    rw [if_neg hM, if_neg hM0, sub_zero]
    exact dvd_zero _

theorem binomialPower_sub_mem_pow_of_dvd_sub (j : Fin d) (k : ℕ) {c c' : ℤ_[p]} (h : (p : ℤ_[p]) ^ k ∣ c - c') :
    onePlusXPadicPow p j c - onePlusXPadicPow p j c' ∈ padicSeriesMaximalIdeal p d ^ k := by
  obtain ⟨b, hb⟩ := h
  have hc : c = c' + (p : ℤ_[p]) ^ k * b := by rw [← hb]; ring
  rw [hc, binomialPower_add, show onePlusXPadicPow p j c' * onePlusXPadicPow p j ((p : ℤ_[p]) ^ k * b) - onePlusXPadicPow p j c' =
    onePlusXPadicPow p j c' * (onePlusXPadicPow p j ((p : ℤ_[p]) ^ k * b) - 1) by ring]
  exact Ideal.mul_mem_left _ _ (binomialPower_pow_mul_sub_one_mem_pow p j k b)

theorem one_add_X_pow_sub_one_mem_maximalIdeal_pow (j : Fin d) (k : ℕ) :
    (1 + X j : padicIntMvPowerSeries p d) ^ (p ^ k) - 1 ∈ padicSeriesMaximalIdeal p d ^ k := by
  have h := binomialPower_sub_mem_pow_of_dvd_sub p j k (c := ((p ^ k : ℕ) : ℤ_[p])) (c' := ((0 : ℕ) : ℤ_[p]))
    (by rw [Nat.cast_zero, sub_zero, Nat.cast_pow])
  rwa [binomialPower_natCast, binomialPower_natCast, pow_zero] at h

theorem galoisSubst_binomialPower (a : padicInertiaSubgroup p → Matrix (Fin d) (Fin d) ℤ_[p]) (σ : padicInertiaSubgroup p) (i : Fin d)
    (c : ℤ_[p]) : galoisSubst p a σ (onePlusXPadicPow p i c) = ∏ j, onePlusXPadicPow p j (c * a σ i j) := by
  apply mvPowerSeries_map_padicInt_injective p
  rw [map_galoisSubst_eq_subst, map_binomialPower_eq_binomialPowerOver, subst_binomialPowerOver_eq_prod, map_prod]
  simp only [map_binomialPower_eq_binomialPowerOver]

theorem mem_maximalIdeal_of_constantCoeff_eq_zero {f : padicIntMvPowerSeries p d} (hf : constantCoeff f = 0) : f ∈ padicSeriesMaximalIdeal p d := by
  have h := (mem_maximalIdeal_pow_iff_dvd_coeff₂ p 1 f).2 fun M => by
    by_cases hM : M = 0
    · rw [hM, coeff_zero_eq_constantCoeff_apply, hf]; exact dvd_zero _
    · have : 1 ≤ M.degree := by
        rw [Nat.one_le_iff_ne_zero]
        intro h0
        exact hM ((Finsupp.degree_eq_zero_iff M).1 h0)
      rw [show 1 - M.degree = 0 by omega, pow_zero]; exact one_dvd _
  rwa [pow_one] at h

theorem galoisSubst_mem_maximalIdeal_pow (a : padicInertiaSubgroup p → Matrix (Fin d) (Fin d) ℤ_[p]) (σ : padicInertiaSubgroup p) (k : ℕ)
    {f : padicIntMvPowerSeries p d} (hf : f ∈ padicSeriesMaximalIdeal p d ^ k) : galoisSubst p a σ f ∈ padicSeriesMaximalIdeal p d ^ k := by
  set φ : padicIntMvPowerSeries p d →+* padicIntMvPowerSeries p d :=
    (substAlgHom (R := ℤ_[p]) (galoisSubstSeries_hasSubst a σ)).toRingHom with hφ
  have hφe : ∀ g, galoisSubst p a σ g = φ g := fun g => by
    rw [galoisSubst_ringHom]; rfl
  have hmap : Ideal.map φ (padicSeriesMaximalIdeal p d) ≤ padicSeriesMaximalIdeal p d := by
    rw [padicSeriesMaximalIdeal, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨g, hg, rfl⟩
    rcases hg with rfl | ⟨i, rfl⟩
    · have : φ (C (p : ℤ_[p])) = C (p : ℤ_[p]) := by
        rw [← hφe, galoisSubst, subst_C]
      rw [this]
      exact Ideal.subset_span (Set.mem_insert _ _)
    · rw [← hφe, galoisSubst, subst_X (galoisSubstSeries_hasSubst a σ)]
      exact mem_maximalIdeal_of_constantCoeff_eq_zero p (galoisSubstSeries_const a σ i)
  rw [hφe]
  have h1 : φ f ∈ Ideal.map φ (padicSeriesMaximalIdeal p d ^ k) := Ideal.mem_map_of_mem φ hf
  rw [Ideal.map_pow] at h1
  exact Ideal.pow_right_mono hmap k h1

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices
