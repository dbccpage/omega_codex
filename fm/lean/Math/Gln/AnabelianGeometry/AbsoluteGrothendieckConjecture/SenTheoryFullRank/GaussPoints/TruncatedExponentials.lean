import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.TranslationGroupRing
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.Basic

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.F2Exp

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.ComponentTranslation MvPowerSeries Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G)

def truncExpSeries (K : ℕ) (f : S.PS) : S.PS :=
  ∑ m ∈ range (K + 1), C ((m.factorial : Cp)⁻¹) * f ^ m

theorem term_monomial (i : Fin S.g) (c μ : Cp) (m k : ℕ) :
    (C μ * X i : S.PS) ^ k * C c ^ (m - k) * ((m.choose k : ℕ) : S.PS) =
      monomial (Finsupp.single i k) (μ ^ k * c ^ (m - k) * ((m.choose k : ℕ) : Cp)) := by
  rw [mul_pow, ← map_pow, ← map_pow, X_pow_eq, ← map_natCast (C (σ := Fin S.g) (R := Cp))]
  rw [← monomial_zero_eq_C_apply, ← monomial_zero_eq_C_apply, ← monomial_zero_eq_C_apply,
    monomial_mul_monomial, monomial_mul_monomial, monomial_mul_monomial]
  simp

theorem coeff_C_add_C_mul_X_pow (i : Fin S.g) (c μ : Cp) (m : ℕ) (I : Fin S.g →₀ ℕ) :
    coeff I ((C c + C μ * X i : S.PS) ^ m) =
      if I = Finsupp.single i (I i) ∧ I i ≤ m then
        μ ^ (I i) * c ^ (m - I i) * ((m.choose (I i) : ℕ) : Cp) else 0 := by
  classical
  rw [add_comm, add_pow, map_sum]
  simp_rw [term_monomial, coeff_monomial]
  by_cases h : I = Finsupp.single i (I i) ∧ I i ≤ m
  · rw [if_pos h, Finset.sum_eq_single (I i)]
    · rw [if_pos h.1]
    · intro k _ hk
      rw [if_neg]
      intro hI
      apply hk
      have := congrArg (fun J : Fin S.g →₀ ℕ => J i) hI
      simpa using this.symm
    · intro hk
      exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le h.2)) hk
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [if_neg]
    intro hI
    apply h
    have hk' : I i = k := by
      have := congrArg (fun J : Fin S.g →₀ ℕ => J i) hI
      simpa using this
    refine ⟨by rw [hk']; exact hI, ?_⟩
    rw [hk']
    exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)

theorem coeff_truncatedExp_linearForm (i : Fin S.g) (c μ : Cp) (K : ℕ) (I : Fin S.g →₀ ℕ) :
    coeff I (truncExpSeries S K (C c + C μ * X i)) =
      if I = Finsupp.single i (I i) ∧ I i ≤ K then
        (∑ a ∈ range (K + 1 - I i), c ^ a / (a.factorial : Cp)) *
          (μ ^ (I i) / ((I i).factorial : Cp)) else 0 := by
  classical
  unfold truncExpSeries
  rw [map_sum]
  simp_rw [coeff_C_mul, coeff_C_add_C_mul_X_pow]
  set n := I i with hn
  by_cases h : I = Finsupp.single i n ∧ n ≤ K
  · rw [if_pos h]
    have hsplit : ∀ f : ℕ → Cp, (∀ m, m < n → f m = 0) →
        ∑ m ∈ range (K + 1), f m = ∑ a ∈ range (K + 1 - n), f (n + a) := by
      intro f hf
      rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive f (Nat.zero_le n)
        (Nat.le_succ_of_le h.2), Finset.sum_eq_zero (fun m hm => hf m (Finset.mem_Ico.1 hm).2),
        zero_add, Finset.sum_Ico_eq_sum_range]
    rw [hsplit]
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [if_pos ⟨h.1, Nat.le_add_right n a⟩, Nat.add_sub_cancel_left]
      have key : (((n + a).factorial : ℕ) : Cp) =
          (((n + a).choose n : ℕ) : Cp) * ((n.factorial : Cp) * (a.factorial : Cp)) := by
        rw [← mul_assoc]
        rw [Nat.choose_symm_add]
        exact_mod_cast (Nat.add_choose_mul_factorial_mul_factorial n a).symm
      have h1 : (((n + a).choose n : ℕ) : Cp) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (Nat.le_add_right _ _)).ne'
      have h2 : (n.factorial : Cp) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero n)
      have h3 : (a.factorial : Cp) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero a)
      rw [key]
      field_simp
    · intro m hm
      rw [if_neg (fun h' => absurd h'.2 (by omega)), mul_zero]
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [if_neg, mul_zero]
    intro h'
    exact h ⟨h'.1, h'.2.trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))⟩

theorem coeff_target (i : Fin S.g) (c μ : Cp) (I : Fin S.g →₀ ℕ) :
    coeff I (C (normedFieldExpSeries c) * S.expLin (Pi.single i μ) : S.PS) =
      if I = Finsupp.single i (I i) then normedFieldExpSeries c * (μ ^ (I i) / ((I i).factorial : Cp))
      else 0 := by
  classical
  rw [coeff_C_mul, aedeca_coeff_expLin]
  by_cases h : I = Finsupp.single i (I i)
  · rw [if_pos h, Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      have hI : I j = 0 := by
        rw [h, Finsupp.single_apply, if_neg (Ne.symm hj)]
      simp [hI]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · rw [if_neg h]
    have : ∃ j, j ≠ i ∧ I j ≠ 0 := by
      by_contra hc
      push_neg at hc
      apply h
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · rw [Finsupp.single_apply, if_neg (Ne.symm hj)]; exact hc j hj
    obtain ⟨j, hj, hIj⟩ := this
    rw [Finset.prod_eq_zero (Finset.mem_univ j), mul_zero]
    rw [Pi.single_apply, if_neg hj, zero_pow hIj, zero_div]

theorem norm_exp_sub_partial_sum_le (hpC : ‖(p : Cp)‖ = (p : ℝ)⁻¹) {c : Cp} (hc : ‖c‖ < expConvergenceRadius p) (N : ℕ) :
    ‖normedFieldExpSeries c - ∑ a ∈ range N, c ^ a / (a.factorial : Cp)‖ ≤ (‖c‖ / expConvergenceRadius p) ^ N := by
  have hom := componentDecomposition_lemma1 (p := p)
  have hq0 : 0 ≤ ‖c‖ / expConvergenceRadius p := div_nonneg (norm_nonneg _) hom.le
  have hq1 : ‖c‖ / expConvergenceRadius p < 1 := (div_lt_one hom).2 hc
  set f : ℕ → Cp := fun n => c ^ n / (n.factorial : Cp) with hf
  have hs : Summable f := summable_pow_div_factorial_of_lt_radius hpC hc
  have hsum := hs.sum_add_tsum_nat_add N
  have e : normedFieldExpSeries c - ∑ a ∈ range N, f a = ∑' a, f (a + N) := by
    have h1 : normedFieldExpSeries c = ∑' n, f n := by simp only [normedFieldExpSeries, hf]
    rw [h1, ← hsum, add_sub_cancel_left]
  rw [e]
  have hs' : Summable fun a => f (a + N) := (summable_nat_add_iff N).2 hs
  refine ultrametric_norm_tsum_le_of_forall_le hs' (pow_nonneg hq0 _) fun a => ?_
  refine (norm_pow_div_factorial_le_div_radius_pow hpC c (a + N)).trans ?_
  exact pow_le_pow_of_le_one hq0 hq1.le (Nat.le_add_left N a)

theorem truncExpSeries_approx (i : Fin S.g) {c μ : Cp} (hc : ‖c‖ < expConvergenceRadius p)
    (hμ : S.rad i * ‖μ‖ < expConvergenceRadius p) (K : ℕ) :
    S.gauss (truncExpSeries S K (C c + C μ * X i) - C (normedFieldExpSeries c) * S.expLin (Pi.single i μ)) ≤
      (max ‖c‖ (S.rad i * ‖μ‖) / expConvergenceRadius p) ^ (K + 1) := by
  classical
  have hom := componentDecomposition_lemma1 (p := p)
  set q := max ‖c‖ (S.rad i * ‖μ‖) / expConvergenceRadius p with hq
  have hq0 : 0 ≤ q := div_nonneg (le_max_of_le_left (norm_nonneg _)) hom.le
  have hq1 : q < 1 := (div_lt_one hom).2 (max_lt hc hμ)
  have hcq : ‖c‖ / expConvergenceRadius p ≤ q := div_le_div_of_nonneg_right (le_max_left _ _) hom.le
  have hμq : S.rad i * ‖μ‖ / expConvergenceRadius p ≤ q := div_le_div_of_nonneg_right (le_max_right _ _) hom.le
  have hri := (aedeca_rad_pos S i).le
  have hμn : ∀ n : ℕ, ‖μ ^ n / (n.factorial : Cp)‖ * S.rad i ^ n ≤ q ^ n := fun n => by
    calc ‖μ ^ n / (n.factorial : Cp)‖ * S.rad i ^ n ≤ (‖μ‖ / expConvergenceRadius p) ^ n * S.rad i ^ n :=
          mul_le_mul_of_nonneg_right (norm_pow_div_factorial_le_div_radius_pow S.norm_p μ n) (pow_nonneg hri _)
      _ = (S.rad i * ‖μ‖ / expConvergenceRadius p) ^ n := by rw [← mul_pow]; ring_nf
      _ ≤ q ^ n := pow_le_pow_left₀ (div_nonneg (mul_nonneg hri (norm_nonneg _)) hom.le) hμq n
  show AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.polyradiusGaussNorm S.rad _ ≤ _
  refine AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_le_of_forall_le (pow_nonneg hq0 _) fun I => ?_
  rw [map_sub, coeff_truncatedExp_linearForm, coeff_target]
  set n := I i with hn
  by_cases h : I = Finsupp.single i n
  · have hprod : I.prod (S.rad · ^ ·) = S.rad i ^ n := by
      conv_lhs => rw [h]
      exact Finsupp.prod_single_index (h := fun x1 x2 => S.rad x1 ^ x2) (pow_zero _)
    rw [if_pos h, hprod]
    by_cases hK : n ≤ K
    · rw [if_pos ⟨h, hK⟩, ← sub_mul, norm_mul, mul_assoc, ← norm_neg, neg_sub]
      have ht := norm_exp_sub_partial_sum_le S.norm_p hc (K + 1 - n)
      calc ‖normedFieldExpSeries c - ∑ a ∈ range (K + 1 - n), c ^ a / (a.factorial : Cp)‖ *
            (‖μ ^ n / (n.factorial : Cp)‖ * S.rad i ^ n)
          ≤ q ^ (K + 1 - n) * q ^ n :=
            mul_le_mul (ht.trans (pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hom.le) hcq _))
              (hμn n) (mul_nonneg (norm_nonneg _) (pow_nonneg hri _)) (pow_nonneg hq0 _)
        _ = q ^ (K + 1) := by rw [← pow_add]; congr 1; omega
    · rw [if_neg (fun h' => hK h'.2), zero_sub, norm_neg, norm_mul, norm_normedFieldExpSeries S.norm_p hc,
        one_mul]
      exact (hμn n).trans (pow_le_pow_of_le_one hq0 hq1.le (by omega))
  · rw [if_neg (fun h' => h h'.1), if_neg h, sub_zero, norm_zero, zero_mul]
    exact pow_nonneg hq0 _

theorem expLin_restricted {lam : Fin S.g → Cp} (hl : ∀ i, S.rad i * ‖lam i‖ < expConvergenceRadius p) :
    MvPowerSeries.IsRestricted S.rad (S.expLin lam) := by
  have hom := componentDecomposition_lemma1 (p := p)
  obtain ⟨i0, hi0⟩ := exists_eq_ciSup_of_finite (f := fun i => S.rad i * ‖lam i‖ / expConvergenceRadius p)
  set q := ⨆ i, S.rad i * ‖lam i‖ / expConvergenceRadius p with hq
  have hqi : ∀ i, S.rad i * ‖lam i‖ / expConvergenceRadius p ≤ q :=
    fun i => le_ciSup (f := fun i => S.rad i * ‖lam i‖ / expConvergenceRadius p) (Set.finite_range _).bddAbove i
  have hq0 : 0 ≤ q := (div_nonneg (mul_nonneg (aedeca_rad_pos S i0).le (norm_nonneg _))
    hom.le).trans (hqi i0)
  have hq1 : q < 1 := by rw [← hi0, div_lt_one hom]; exact hl i0
  unfold MvPowerSeries.IsRestricted
  refine squeeze_zero (fun I => mul_nonneg (norm_nonneg _)
    (by rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
        exact prod_nonneg fun i _ => pow_nonneg (aedeca_rad_pos S i).le _)) (fun I => ?_)
    (pow_deg_tendsto hq0 hq1)
  rw [aedeca_coeff_expLin, Finsupp.prod_fintype _ _ (fun i => pow_zero _), norm_prod,
    ← prod_mul_distrib, ← prod_pow_eq_pow_sum]
  refine prod_le_prod₀ (fun i _ => mul_nonneg (norm_nonneg _)
    (pow_nonneg (aedeca_rad_pos S i).le _)) (fun i _ => ?_)
  have h1 := norm_pow_div_factorial_le_div_radius_pow S.norm_p (lam i) (I i)
  calc ‖lam i ^ I i / ((I i).factorial : Cp)‖ * S.rad i ^ I i
      ≤ (‖lam i‖ / expConvergenceRadius p) ^ I i * S.rad i ^ I i :=
        mul_le_mul_of_nonneg_right h1 (pow_nonneg (aedeca_rad_pos S i).le _)
    _ = (S.rad i * ‖lam i‖ / expConvergenceRadius p) ^ I i := by rw [← mul_pow]; ring_nf
    _ ≤ q ^ I i := pow_le_pow_left₀ (div_nonneg (mul_nonneg (aedeca_rad_pos S i).le
        (norm_nonneg _)) hom.le) (hqi i) _

theorem C_exp_mul_expLin_mem_OP (i : Fin S.g) {c μ : Cp} (hμ : S.rad i * ‖μ‖ < expConvergenceRadius p) :
    (C (normedFieldExpSeries c) * S.expLin (Pi.single i μ) : S.PS) ∈ S.PolydiscTateAlgebra ⊤ := by
  refine Subring.mul_mem _ (C_mem_OP S _) ⟨expLin_restricted S fun j => ?_,
    fun _ => Subfield.mem_top _⟩
  by_cases hj : j = i
  · subst hj; simpa using hμ
  · rw [Pi.single_apply, if_neg hj, norm_zero, mul_zero]; exact componentDecomposition_lemma1 (p := p)

theorem truncExpSeries_mem (K : ℕ) {f : S.PS} (hf : f ∈ S.PolydiscTateAlgebra ⊤) : truncExpSeries S K f ∈ S.PolydiscTateAlgebra ⊤ :=
  Subring.sum_mem _ fun m _ => Subring.mul_mem _ (C_mem_OP S _) (Subring.pow_mem _ hf m)

theorem C_add_C_mul_X_mem_OP (i : Fin S.g) (c μ : Cp) : (C c + C μ * X i : S.PS) ∈ S.PolydiscTateAlgebra ⊤ :=
  Subring.add_mem _ (C_mem_OP S _)
    (Subring.mul_mem _ (C_mem_OP S _) (AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift.X_mem_OP_top S i))

theorem gauss_C_exp_mul_expLin_le_one (i : Fin S.g) {c μ : Cp} (hc : ‖c‖ < expConvergenceRadius p)
    (hμ : S.rad i * ‖μ‖ < expConvergenceRadius p) :
    S.gauss (C (normedFieldExpSeries c) * S.expLin (Pi.single i μ)) ≤ 1 := by
  classical
  have hom := componentDecomposition_lemma1 (p := p)
  show AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.polyradiusGaussNorm S.rad _ ≤ _
  refine AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_le_of_forall_le zero_le_one fun I => ?_
  rw [coeff_target]
  split_ifs with h
  · have hprod : I.prod (S.rad · ^ ·) = S.rad i ^ (I i) := by
      conv_lhs => rw [h]
      exact Finsupp.prod_single_index (h := fun x1 x2 => S.rad x1 ^ x2) (pow_zero _)
    rw [hprod, norm_mul, norm_normedFieldExpSeries S.norm_p hc, one_mul]
    have hri := (aedeca_rad_pos S i).le
    calc ‖μ ^ (I i) / ((I i).factorial : Cp)‖ * S.rad i ^ (I i)
        ≤ (‖μ‖ / expConvergenceRadius p) ^ (I i) * S.rad i ^ (I i) :=
          mul_le_mul_of_nonneg_right (norm_pow_div_factorial_le_div_radius_pow S.norm_p μ _) (pow_nonneg hri _)
      _ = (S.rad i * ‖μ‖ / expConvergenceRadius p) ^ (I i) := by rw [← mul_pow]; ring_nf
      _ ≤ 1 := pow_le_one₀ (div_nonneg (mul_nonneg hri (norm_nonneg _)) hom.le)
          ((div_lt_one hom).2 hμ).le
  · rw [norm_zero, zero_mul]; exact zero_le_one

theorem truncExpSeries_le (i : Fin S.g) {c μ : Cp} (hc : ‖c‖ < expConvergenceRadius p)
    (hμ : S.rad i * ‖μ‖ < expConvergenceRadius p) (K : ℕ) :
    S.gauss (truncExpSeries S K (C c + C μ * X i)) ≤ 1 := by
  have hom := componentDecomposition_lemma1 (p := p)
  have hT := C_exp_mul_expLin_mem_OP S i (c := c) hμ
  have hA := truncExpSeries_mem S K (C_add_C_mul_X_mem_OP S i c μ)
  have e : truncExpSeries S K (C c + C μ * X i) =
      (truncExpSeries S K (C c + C μ * X i) - C (normedFieldExpSeries c) * S.expLin (Pi.single i μ)) +
        C (normedFieldExpSeries c) * S.expLin (Pi.single i μ) := by ring
  rw [e]
  refine (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.gauss_add_le_max S (Subring.sub_mem _ hA hT) hT).trans (max_le ?_
    (gauss_C_exp_mul_expLin_le_one S i hc hμ))
  refine (truncExpSeries_approx S i hc hμ K).trans (pow_le_one₀ ?_ ?_)
  · exact div_nonneg (le_max_of_le_left (norm_nonneg _)) hom.le
  · exact ((div_lt_one hom).2 (max_lt hc hμ)).le

theorem gauss_prod_sub_prod_le {ι : Type} (s : Finset ι) (A T : ι → S.PS)
    (hA : ∀ i ∈ s, A i ∈ S.PolydiscTateAlgebra ⊤ ∧ S.gauss (A i) ≤ 1) (hT : ∀ i ∈ s, T i ∈ S.PolydiscTateAlgebra ⊤ ∧ S.gauss (T i) ≤ 1)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ i ∈ s, S.gauss (A i - T i) ≤ B) :
    S.gauss (∏ i ∈ s, A i - ∏ i ∈ s, T i) ≤ B ∧ (∏ i ∈ s, T i) ∈ S.PolydiscTateAlgebra ⊤ ∧
      S.gauss (∏ i ∈ s, T i) ≤ 1 ∧ (∏ i ∈ s, A i) ∈ S.PolydiscTateAlgebra ⊤ ∧ S.gauss (∏ i ∈ s, A i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty, sub_self]
    refine ⟨by rw [AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.gauss_zero₂]; exact hB, Subring.one_mem _, ?_,
      Subring.one_mem _, ?_⟩ <;>
    · show AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.polyradiusGaussNorm S.rad (1 : S.PS) ≤ 1
      refine AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_le_of_forall_le zero_le_one fun I => ?_
      rw [coeff_one]
      split_ifs with hI
      · subst hI; simp
      · simp
  | insert a s ha ih =>
    obtain ⟨h1, hTm, hTl, hAm, hAl⟩ := ih (fun i hi => hA i (mem_insert_of_mem hi))
      (fun i hi => hT i (mem_insert_of_mem hi)) (fun i hi => h i (mem_insert_of_mem hi))
    obtain ⟨hAa, hAa1⟩ := hA a (mem_insert_self a s)
    obtain ⟨hTa, hTa1⟩ := hT a (mem_insert_self a s)
    rw [prod_insert ha, prod_insert ha]
    have e : A a * ∏ i ∈ s, A i - T a * ∏ i ∈ s, T i =
        A a * (∏ i ∈ s, A i - ∏ i ∈ s, T i) + (A a - T a) * ∏ i ∈ s, T i := by ring
    have hdiff : (∏ i ∈ s, A i - ∏ i ∈ s, T i) ∈ S.PolydiscTateAlgebra ⊤ := Subring.sub_mem _ hAm hTm
    have hda : (A a - T a) ∈ S.PolydiscTateAlgebra ⊤ := Subring.sub_mem _ hAa hTa
    refine ⟨?_, Subring.mul_mem _ hTa hTm, ?_, Subring.mul_mem _ hAa hAm, ?_⟩
    · rw [e]
      refine (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.gauss_add_le_max S (Subring.mul_mem _ hAa hdiff)
        (Subring.mul_mem _ hda hTm)).trans (max_le ?_ ?_)
      · refine (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.gauss_mul_le₂ S hAa hdiff).trans ?_
        calc S.gauss (A a) * S.gauss (∏ i ∈ s, A i - ∏ i ∈ s, T i) ≤ 1 * B :=
              mul_le_mul hAa1 h1 (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.gauss_nonneg₂ S _) zero_le_one
          _ = B := one_mul B
      · refine (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.gauss_mul_le₂ S hda hTm).trans ?_
        calc S.gauss (A a - T a) * S.gauss (∏ i ∈ s, T i) ≤ B * 1 :=
              mul_le_mul (h a (mem_insert_self a s)) hTl
                (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.gauss_nonneg₂ S _) hB
          _ = B := mul_one B
    · refine (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.gauss_mul_le₂ S hTa hTm).trans ?_
      calc S.gauss (T a) * S.gauss (∏ i ∈ s, T i) ≤ 1 * 1 :=
            mul_le_mul hTa1 hTl (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.gauss_nonneg₂ S _) zero_le_one
        _ = 1 := one_mul 1
    · refine (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.gauss_mul_le₂ S hAa hAm).trans ?_
      calc S.gauss (A a) * S.gauss (∏ i ∈ s, A i) ≤ 1 * 1 :=
            mul_le_mul hAa1 hAl (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.gauss_nonneg₂ S _) zero_le_one
        _ = 1 := one_mul 1

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.F2Exp
