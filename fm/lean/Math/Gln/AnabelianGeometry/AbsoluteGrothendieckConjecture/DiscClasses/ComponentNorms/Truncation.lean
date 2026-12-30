import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.ComponentNorms.HolomorphicParts

namespace AbsoluteGrothendieck.DiscClassDeformation.ComponentNorms
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf MvPowerSeries Filter Topology
noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CharZero CC] {m h : ℕ} {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ}
  {Ξ : Fin (m + 1) → Finset (Fin h → ℤ_[p])}

abbrev transverseTruncation (i : ℕ) (f : PS m CC) : PS m CC := exponentRestriction (fun I => dg I < i) f
abbrev expFirstVariable (y : Fin (m + 1) → CC) : PS m CC := ex (Pi.single 0 (y 0))
abbrev expTransverseVariables (y : Fin (m + 1) → CC) : PS m CC := ex (Function.update y 0 0)

theorem dg_add₂ (I J : Fin (m + 1) →₀ ℕ) : dg (I + J) = dg I + dg J := by simp [dg, Finset.sum_add_distrib]
theorem dg_single_zero (k : ℕ) : dg (Finsupp.single 0 k : Fin (m + 1) →₀ ℕ) = 0 := by simp [dg]
theorem exp_eq_expFirstVariable_mul_expTransverseVariables (y : Fin (m + 1) → CC) : (ex y : PS m CC) = expFirstVariable y * expTransverseVariables y := by
  rw [expSeries_mul_expSeries]; congr 1; funext i
  by_cases hi : i = 0
  · subst hi; simp
  · simp [hi]
theorem e0_coeff (y : Fin (m + 1) → CC) (I : Fin (m + 1) →₀ ℕ) (hI : dg I ≠ 0) : coeff I (expFirstVariable y) = 0 := by
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hI
  rw [coeff_expSeries]
  exact Finset.prod_eq_zero (Finset.mem_univ j.succ) (by simp [hj])
theorem coeff_expTransverseVariables_eq_zero (y : Fin (m + 1) → CC) (I : Fin (m + 1) →₀ ℕ) (hI : I 0 ≠ 0) : coeff I (expTransverseVariables y) = 0 := by
  rw [coeff_expSeries]
  exact Finset.prod_eq_zero (Finset.mem_univ 0) (by simp [hI])
theorem T_e0 (i : ℕ) (y : Fin (m + 1) → CC) (u : PS m CC) : transverseTruncation i (expFirstVariable y * u) = expFirstVariable y * transverseTruncation i u :=
  exponentRestriction_lt_mul_of_degree_zero dg dg_add₂ i (e0_coeff y) u
theorem transverseTruncation_exp_mul (i : ℕ) (y : Fin (m + 1) → CC) (u : PS m CC) :
    transverseTruncation i (ex y * u) = expFirstVariable y * transverseTruncation i (expTransverseVariables y * u) := by
  rw [exp_eq_expFirstVariable_mul_expTransverseVariables y, mul_assoc, T_e0]
theorem transverseTruncation_X_pow_mul (i k : ℕ) (u : PS m CC) : transverseTruncation i (X 0 ^ k * u) = X 0 ^ k * transverseTruncation i u := by
  classical
  refine exponentRestriction_lt_mul_of_degree_zero dg dg_add₂ i (fun I hI => ?_) u
  rw [coeff_X_pow, if_neg]
  rintro rfl; exact hI (dg_single_zero k)
theorem T_e1_restr (r : Fin (m + 1) → ℝ) (i : ℕ) (y : Fin (m + 1) → CC) : IsRestricted r (transverseTruncation i (expTransverseVariables y)) := by
  refine tendsto_nhds_of_eventually_eq (eventually_cofinite.mpr ((Finsupp.finite_of_degree_le i).subset ?_))
  intro I hI
  simp only [Set.mem_ofPred_eq] at hI ⊢
  by_contra hc
  apply hI
  rw [coeff_exponentRestriction]
  split_ifs with h1
  · rw [coeff_expTransverseVariables_eq_zero, norm_zero, zero_mul]
    intro h0
    apply hc
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ, h0, zero_add]
    exact h1.le
  · simp
theorem normLe_transverseTruncation_expTransverseVariables_mul (hr : ∀ i, 0 ≤ r i) (i : ℕ) {ι : Type} (s : Finset ι) (y : ι → Fin (m + 1) → CC) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ s, ∀ (u : PS m CC) (K : ℝ), HasGaussNormLe r u K → HasGaussNormLe r (transverseTruncation i (expTransverseVariables (y a) * u)) (C * K) := by
  choose L hL0 hL using fun a => Le_of_restr (T_e1_restr r i (y a))
  have h0 : 0 ≤ ∑ a ∈ s, L a := Finset.sum_nonneg fun a _ => hL0 a
  refine ⟨∑ a ∈ s, L a + 1, by linarith, fun a ha u K hu => ?_⟩
  rw [transverseTruncation, M_mul_left dg dg_add₂]
  refine M_Le hr _ (gaussLe_mul hr (gaussLe_mono (hL a) ?_) hu)
  have := Finset.single_le_sum (f := L) (fun a _ => hL0 a) ha
  linarith
theorem T_HLe (hR : Rg β r) (i : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (g : PS m CC) (K : ℝ), 0 ≤ K → HLe β r g K →
    HLe β r (transverseTruncation i g) (C * K) := by
  obtain ⟨Ξ, hS⟩ := sys_exists hR
  obtain ⟨C, hC, hb⟩ := normLe_transverseTruncation_expTransverseVariables_mul (additiveBoundedGenericRadii_forall_nonneg hR) i (Fintype.piFinset Ξ) (fun a j => β j (a j))
  refine ⟨C, hC, fun g K hK hg => ?_⟩
  obtain ⟨c, rfl, hc⟩ := exists_components_normLe_of_holomorphicNormLe hR hS hK hg
  rw [transverseTruncation, exponentRestriction_sum]
  refine Finset.sum_induction _ (fun f => HLe β r f (C * K))
    (fun _ _ h1 h2 => by simpa using HLe_add (additiveBoundedGenericRadii_forall_nonneg hR) h1 h2) HLe_zero fun a ha => ?_
  have e : (Pi.single 0 (β 0 (a 0)) : Fin (m + 1) → CC) =
      fun j => β j ((Pi.single 0 (a 0) : Fin (m + 1) → Fin h → ℤ_[p]) j) := by
    funext j
    by_cases hj : j = 0
    · subst hj; simp
    · simp [hj, additiveForm_apply_zero hR.add]
  have := HLe_ex (β := β) (Pi.single 0 (a 0)) (hb a ha _ K (hc a))
  rw [← e] at this
  show HLe β r (transverseTruncation i (ex (fun j => β j (a j)) * c a)) (C * K)
  rw [transverseTruncation_exp_mul]
  exact this

def laurentTruncation (i : ℕ) (x : LeafSeriesFractionField m CC) : LeafSeriesFractionField m CC :=
  ik (transverseTruncation i (Classical.epsilon fun q : ℕ × PS m CC => x * sK m CC ^ q.1 = ik q.2).2) /
    sK m CC ^ (Classical.epsilon fun q : ℕ × PS m CC => x * sK m CC ^ q.1 = ik q.2).1
theorem fieldTruncation_mul_pow_eq (i : ℕ) {x : LeafSeriesFractionField m CC} {B : ℕ} {g : PS m CC} (e : x * sK m CC ^ B = ik g) :
    laurentTruncation i x * sK m CC ^ B = ik (transverseTruncation i g) := by
  have hq := Classical.epsilon_spec (p := fun q : ℕ × PS m CC => x * sK m CC ^ q.1 = ik q.2) ⟨(B, g), e⟩
  unfold laurentTruncation
  generalize (Classical.epsilon fun q : ℕ × PS m CC => x * sK m CC ^ q.1 = ik q.2) = q at hq ⊢
  have h1 := congrArg (fun u => (ik (transverseTruncation i u) : LeafSeriesFractionField m CC)) (X_pow_mul_eq_of_two_representations e hq)
  simp only [transverseTruncation_X_pow_mul, ik_X_zero_pow_mul] at h1
  have hs : sK m CC ≠ 0 := fractionCoord_ne_zero
  field_simp
  linear_combination -h1
theorem exists_fieldTruncation_norm_le (hR : Rg β r) (i : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (x : LeafSeriesFractionField m CC) (K : ℝ), 0 ≤ K → NLe β r x K →
    NLe β r (laurentTruncation i x) (C * K) := by
  obtain ⟨C, hC, hb⟩ := T_HLe hR i
  refine ⟨C, hC, fun x K hK ⟨B, g, e, hg⟩ => ⟨B, _, fieldTruncation_mul_pow_eq i e, ?_⟩⟩
  rw [mul_assoc]
  exact hb g _ (mul_nonneg hK (pow_nonneg (additiveBoundedGenericRadii_forall_nonneg hR 0) B)) hg
theorem fieldTruncation_sub (hR : Rg β r) (i : ℕ) {x y : LeafSeriesFractionField m CC} (hx : MemLocalizationAwayS β r x) (hy : MemLocalizationAwayS β r y) :
    laurentTruncation i (x - y) = laurentTruncation i x - laurentTruncation i y := by
  obtain ⟨B, f, g, -, -, e, e'⟩ := exists_common_s_pow_denominator hR hx hy
  refine mul_right_cancel₀ (pow_ne_zero B (fractionCoord_ne_zero (m := m) (CC := CC))) ?_
  rw [fieldTruncation_mul_pow_eq i (g := f - g) (by rw [sub_mul, e, e', map_sub]), sub_mul, fieldTruncation_mul_pow_eq i e, fieldTruncation_mul_pow_eq i e', transverseTruncation,
    exponentRestriction_sub, map_sub]
theorem fieldTruncation_zpow_mul (i : ℕ) (c : ℤ) {x : LeafSeriesFractionField m CC} {B : ℕ} {g : PS m CC} (e : x * sK m CC ^ B = ik g) :
    laurentTruncation i (sK m CC ^ c * x) = sK m CC ^ c * laurentTruncation i x := by
  have hs : sK m CC ≠ 0 := fractionCoord_ne_zero
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg c
  · refine mul_right_cancel₀ (pow_ne_zero B hs) ?_
    rw [fieldTruncation_mul_pow_eq i (g := X 0 ^ n * g) (by rw [ik_X_zero_pow_mul, ← e, zpow_natCast, mul_assoc]), transverseTruncation_X_pow_mul, ik_X_zero_pow_mul,
      ← fieldTruncation_mul_pow_eq i e, zpow_natCast, mul_assoc]
  · refine mul_right_cancel₀ (pow_ne_zero (B + n) hs) ?_
    rw [fieldTruncation_mul_pow_eq i (g := g) (by rw [← e, zpow_neg, zpow_natCast]; field_simp; ring), ← fieldTruncation_mul_pow_eq i e, zpow_neg,
      zpow_natCast]
    field_simp; ring

end
end AbsoluteGrothendieck.DiscClassDeformation.ComponentNorms
