import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.CharacterTwists
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.WeierstrassInvariant.LatticeLowerBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.SmallExponentSubgroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.CoefficientDensity

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm MvPowerSeries
  Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G)

theorem exp_factor_le (hpC : ‖(p : Cp)‖ = (p : ℝ)⁻¹) {x : Cp} {r q : ℝ} (hr : 0 < r) (hq : r * ‖x‖ ≤ q * expConvergenceRadius p)
    (k : ℕ) : ‖x ^ k / (k.factorial : Cp)‖ * r ^ k ≤ q ^ k := by
  have hom := componentDecomposition_lemma1 (p := p)
  have hf : (0 : ℝ) < ‖((k.factorial : ℕ) : Cp)‖ :=
    norm_pos_iff.2 (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
  have hq0 : 0 ≤ q := by
    have : 0 ≤ q * expConvergenceRadius p := (mul_nonneg hr.le (norm_nonneg x)).trans hq
    exact nonneg_of_mul_nonneg_left this hom
  rw [norm_div, norm_pow, div_mul_eq_mul_div, ← mul_pow, div_le_iff₀ hf]
  calc (‖x‖ * r) ^ k ≤ (q * expConvergenceRadius p) ^ k :=
        pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) hr.le) (by rw [mul_comm]; exact hq) _
    _ = q ^ k * expConvergenceRadius p ^ k := mul_pow _ _ _
    _ ≤ q ^ k * ‖((k.factorial : ℕ) : Cp)‖ :=
        mul_le_mul_of_nonneg_left (componentDecomposition_lemma2 hpC k) (pow_nonneg hq0 _)

theorem norm_coeff_expLin_mul_le_prod {t : padicRationalSpace p S.h} (J : Fin S.g →₀ ℕ) :
    ‖coeff J (S.expLin (S.lin t))‖ * J.prod (S.rad · ^ ·) ≤
      ∏ i, (S.gnorm t / expConvergenceRadius p) ^ (J i) := by
  have hom := componentDecomposition_lemma1 (p := p)
  rw [aedeca_coeff_expLin, norm_prod, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ => mul_nonneg (norm_nonneg _)
    (pow_nonneg (aedeca_rad_pos S i).le _)) (fun i _ => ?_)
  refine exp_factor_le S.norm_p (aedeca_rad_pos S i) ?_ _
  rw [div_mul_cancel₀ _ hom.ne']
  exact gnorm_term_le S t i

theorem expLin_mem {t : padicRationalSpace p S.h} (ht : t ∈ S.T) : S.expLin (S.lin t) ∈ S.PolydiscTateAlgebra ⊤ := by
  refine Subring.mem_inf.2 ⟨?_, fun _ => Subfield.mem_top _⟩
  have hom := componentDecomposition_lemma1 (p := p)
  set q := S.gnorm t / expConvergenceRadius p with hqdef
  have hq0 : 0 ≤ q := div_nonneg (Real.iSup_nonneg fun i =>
    mul_nonneg (aedeca_rad_pos S i).le (norm_nonneg _)) hom.le
  have hq1 : q < 1 := by rw [hqdef, div_lt_one hom]; exact ht
  show Tendsto _ cofinite (𝓝 0)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε hq1
  have hfin : Set.Finite (Set.Iic (Finsupp.equivFunOnFinite.symm fun _ : Fin S.g => K)) :=
    Set.finite_Iic _
  refine Filter.mem_of_superset hfin.compl_mem_cofinite ?_
  · intro J hJ
    have hJ' : ¬ J ≤ Finsupp.equivFunOnFinite.symm (fun _ : Fin S.g => K) := hJ
    rw [Finsupp.le_def] at hJ'
    push_neg at hJ'
    obtain ⟨i, hi0⟩ := hJ'
    have hi : K < J i := by simpa using hi0
    have h0 : 0 ≤ ‖coeff J (S.expLin (S.lin t))‖ * J.prod (S.rad · ^ ·) :=
      mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun j _ => pow_nonneg (aedeca_rad_pos S j).le _)
    simp only [Set.mem_setOf_eq, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg h0]
    calc _ ≤ ∏ j, q ^ (J j) := norm_coeff_expLin_mul_le_prod S J
      _ ≤ q ^ (J i) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
          exact mul_le_of_le_one_right (pow_nonneg hq0 _)
            (Finset.prod_le_one₀ (fun j _ => pow_nonneg hq0 _) fun j _ => pow_le_one₀ hq0 hq1.le)
      _ ≤ q ^ K := pow_le_pow_of_le_one hq0 hq1.le hi.le
      _ < ε := hK

theorem isOpen_smallExponents : IsOpen S.T := isOpen_lt (AbsoluteGrothendieck.PadicPeriodAnalysis.R.gnorm_cont S) continuous_const

theorem coe_lat_eq_closedBall (n : ℕ) :
    (S.lat n : Set (padicRationalSpace p S.h)) = Metric.closedBall 0 ((p : ℝ) ^ n) := by
  ext a
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
  rfl

theorem lat_compact (n : ℕ) : CompactSpace (S.lat n) :=
  isCompact_iff_compactSpace.mp (by rw [coe_lat_eq_closedBall]; exact isCompact_closedBall _ _)

abbrev latticeModSmallSubgroup (n : ℕ) : Type := S.lat n ⧸ (smallNormSubgroup S).addSubgroupOf (S.lat n)

theorem latticeModSmallSubgroup_finite (n : ℕ) : Finite (latticeModSmallSubgroup S n) := by
  haveI := lat_compact S n
  refine AddSubgroup.quotient_finite_of_isOpen _ ?_
  rw [AddSubgroup.coe_addSubgroupOf]
  exact (isOpen_smallExponents S).preimage continuous_subtype_val

theorem mk_latticeModSmallSubgroup_eq_zero_iff {n : ℕ} (a : S.lat n) :
    (QuotientAddGroup.mk a : latticeModSmallSubgroup S n) = 0 ↔ (a : padicRationalSpace p S.h) ∈ S.T := by
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
  rfl

abbrev latticeQuotientCharacters (n : ℕ) : Type := Multiplicative (latticeModSmallSubgroup S n) →* Cpˣ

theorem hasEnoughRootsOfUnity_latticeModSmallSubgroup (n : ℕ) :
    HasEnoughRootsOfUnity Cp (Monoid.exponent (Multiplicative (latticeModSmallSubgroup S n))) := by
  haveI := latticeModSmallSubgroup_finite S n
  haveI : NeZero ((Monoid.exponent (Multiplicative (latticeModSmallSubgroup S n)) : ℕ) : Cp) :=
    ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  infer_instance

theorem card_Q_pos (n : ℕ) : 0 < Nat.card (latticeModSmallSubgroup S n) := by
  haveI := latticeModSmallSubgroup_finite S n
  exact Nat.card_pos

theorem card_latticeQuotientCharacters (n : ℕ) : Nat.card (latticeQuotientCharacters S n) = Nat.card (latticeModSmallSubgroup S n) := by
  haveI := latticeModSmallSubgroup_finite S n
  haveI := hasEnoughRootsOfUnity_latticeModSmallSubgroup S n
  rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity]
  rfl

theorem latticeQuotientCharacters_finite (n : ℕ) : Finite (latticeQuotientCharacters S n) :=
  Nat.finite_of_card_ne_zero (by rw [card_latticeQuotientCharacters]; exact (card_Q_pos S n).ne')

open Classical in
theorem sum_character_latticeModSmallSubgroup (n : ℕ) [Fintype (latticeQuotientCharacters S n)] (q : latticeModSmallSubgroup S n) :
    ∑ χ : latticeQuotientCharacters S n, ((χ (Multiplicative.ofAdd q) : Cpˣ) : Cp) =
      if q = 0 then (Nat.card (latticeModSmallSubgroup S n) : Cp) else 0 := by
  split_ifs with hq
  · subst hq
    simp only [ofAdd_zero, map_one, Units.val_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
    rw [← Nat.card_eq_fintype_card, card_latticeQuotientCharacters]
  · haveI := latticeModSmallSubgroup_finite S n
    haveI := hasEnoughRootsOfUnity_latticeModSmallSubgroup S n
    obtain ⟨χ0, hχ0⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity
      (Multiplicative (latticeModSmallSubgroup S n)) Cp (a := Multiplicative.ofAdd q) (by simpa using hq)
    have hs : (∑ χ : latticeQuotientCharacters S n, ((χ (Multiplicative.ofAdd q) : Cpˣ) : Cp)) =
        ((χ0 (Multiplicative.ofAdd q) : Cpˣ) : Cp) *
          ∑ χ : latticeQuotientCharacters S n, ((χ (Multiplicative.ofAdd q) : Cpˣ) : Cp) := by
      have key := Equiv.sum_comp (Equiv.mulLeft χ0) (fun χ : latticeQuotientCharacters S n => ((χ (Multiplicative.ofAdd q) : Cpˣ) : Cp))
      refine key.symm.trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun χ _ => ?_
      simp [Equiv.coe_mulLeft, MonoidHom.mul_apply, Units.val_mul]
    have h1 : ((χ0 (Multiplicative.ofAdd q) : Cpˣ) : Cp) ≠ 1 := by
      intro h; exact hχ0 (Units.val_eq_one.1 h)
    have : (1 - ((χ0 (Multiplicative.ofAdd q) : Cpˣ) : Cp)) *
        ∑ χ : latticeQuotientCharacters S n, ((χ (Multiplicative.ofAdd q) : Cpˣ) : Cp) = 0 := by
      rw [sub_mul, one_mul, ← hs, sub_self]
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (Ne.symm h1))

def unitsDivisibleBy : DivisibleBy (Additive Cpˣ) ℤ :=
  divisibleByOfSMulRightSurj _ _ fun {k} hk u => by
    have hm : 0 < k.natAbs := Int.natAbs_pos.2 hk
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq ((Additive.toMul u : Cpˣ) : Cp) hm
    have hw0 : w ≠ 0 := by
      rintro rfl
      rw [zero_pow hm.ne'] at hw
      exact (Additive.toMul u).ne_zero hw.symm
    rcases Int.natAbs_eq k with hk' | hk'
    · refine ⟨Additive.ofMul (Units.mk0 w hw0), ?_⟩
      apply Additive.toMul.injective
      rw [toMul_zsmul, toMul_ofMul, hk', zpow_natCast]
      ext
      simp [hw]
    · refine ⟨Additive.ofMul (Units.mk0 w hw0)⁻¹, ?_⟩
      apply Additive.toMul.injective
      rw [toMul_zsmul, toMul_ofMul, hk', zpow_neg, zpow_natCast, inv_pow, inv_inv]
      ext
      simp [hw]

theorem exists_character_extension_latticeModSmall (n : ℕ) (χ : latticeQuotientCharacters S n) :
    ∃ ψ : Multiplicative (padicRationalSpace p S.h) →* Cpˣ, ∀ (a : padicRationalSpace p S.h) (ha : a ∈ S.lat n),
      ψ (Multiplicative.ofAdd a) = χ (Multiplicative.ofAdd (QuotientAddGroup.mk ⟨a, ha⟩)) := by
  haveI := unitsDivisibleBy (Cp := Cp)
  let g : S.lat n →+ Additive Cpˣ :=
    (MonoidHom.toAdditiveLeft χ).comp (QuotientAddGroup.mk' _)
  obtain ⟨h, hh⟩ := (Module.Baer.of_divisible (Additive Cpˣ)).extension_property_addMonoidHom
    (S.lat n).subtype Subtype.val_injective g
  refine ⟨AddMonoidHom.toMultiplicativeLeft h, fun a ha => ?_⟩
  have h1 := DFunLike.congr_fun hh ⟨a, ha⟩
  exact h1

theorem exists_nsmul_mem_lat (n : ℕ) (a : padicRationalSpace p S.h) :
    ∃ k : ℕ, 0 < k ∧ k • a ∈ S.lat n := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (∑ i, ‖a i‖) hp
  refine ⟨p ^ m, pow_pos (Fact.out : p.Prime).pos _, fun i => ?_⟩
  have hai : ‖a i‖ ≤ (p : ℝ) ^ m :=
    (Finset.single_le_sum (fun j _ => norm_nonneg (a j)) (Finset.mem_univ i)).trans hm.le
  show ‖((p ^ m) • a) i‖ ≤ (p : ℝ) ^ n
  rw [Pi.smul_apply, nsmul_eq_mul, norm_mul, Nat.cast_pow, norm_pow, Padic.norm_p,
    inv_pow]
  calc ((p : ℝ) ^ m)⁻¹ * ‖a i‖ ≤ ((p : ℝ) ^ m)⁻¹ * (p : ℝ) ^ m :=
        mul_le_mul_of_nonneg_left hai (by positivity)
    _ = 1 := inv_mul_cancel₀ (by positivity)
    _ ≤ (p : ℝ) ^ n := one_le_pow₀ hp.le

theorem norm_character_extension_eq_one (n : ℕ) (χ : latticeQuotientCharacters S n) (ψ : Multiplicative (padicRationalSpace p S.h) →* Cpˣ)
    (hψ : ∀ (a : padicRationalSpace p S.h) (ha : a ∈ S.lat n),
      ψ (Multiplicative.ofAdd a) = χ (Multiplicative.ofAdd (QuotientAddGroup.mk ⟨a, ha⟩)))
    (a : Multiplicative (padicRationalSpace p S.h)) : ‖((ψ a : Cpˣ) : Cp)‖ = 1 := by
  haveI := latticeModSmallSubgroup_finite S n
  obtain ⟨k, hk, hka⟩ := exists_nsmul_mem_lat S n a.toAdd
  set N := Nat.card (latticeModSmallSubgroup S n)
  have h1 : (ψ a) ^ (k * N) = 1 := by
    rw [pow_mul]
    have : ψ a ^ k = ψ (Multiplicative.ofAdd (k • a.toAdd)) := by
      rw [ofAdd_nsmul, map_pow]; rfl
    rw [this, hψ _ hka, ← map_pow, ← ofAdd_nsmul, card_nsmul_eq_zero', ofAdd_zero, map_one]
  have h2 : ‖((ψ a : Cpˣ) : Cp)‖ ^ (k * N) = 1 := by
    rw [← norm_pow, ← Units.val_pow_eq_pow_val, h1, Units.val_one, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _)
    (Nat.mul_ne_zero hk.ne' (card_Q_pos S n).ne')).1 h2

theorem character_extension_eq_one_of_mem_small {n : ℕ} (hT : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h))) (χ : latticeQuotientCharacters S n)
    (ψ : Multiplicative (padicRationalSpace p S.h) →* Cpˣ)
    (hψ : ∀ (a : padicRationalSpace p S.h) (ha : a ∈ S.lat n),
      ψ (Multiplicative.ofAdd a) = χ (Multiplicative.ofAdd (QuotientAddGroup.mk ⟨a, ha⟩)))
    (t : padicRationalSpace p S.h) (ht : t ∈ S.T) : ψ (Multiplicative.ofAdd t) = 1 := by
  rw [hψ t (hT ht), (mk_latticeModSmallSubgroup_eq_zero_iff S ⟨t, hT ht⟩).2 ht, ofAdd_zero, map_one]

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem
