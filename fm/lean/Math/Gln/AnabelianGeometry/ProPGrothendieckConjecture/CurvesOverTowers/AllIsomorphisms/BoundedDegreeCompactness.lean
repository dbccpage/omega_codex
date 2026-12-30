import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.ClassesWithoutForms

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Polynomial
open scoped Topology

private theorem exists_mem_ultrafilter_le_nhds_of_tendsto_prod_sub {E : Type} [NormedField E] (F : Ultrafilter E) (s : Multiset E) :
    Tendsto (fun z => (s.map fun a => z - a).prod) F (𝓝 0) → ∃ a ∈ s, (F : Filter E) ≤ 𝓝 a := by
  induction s using Multiset.induction_on with
  | empty =>
    intro h
    simp only [Multiset.map_zero, Multiset.prod_zero] at h
    exact absurd (tendsto_nhds_unique h tendsto_const_nhds) zero_ne_one
  | cons a s ih =>
    intro h
    by_cases ha : (F : Filter E) ≤ 𝓝 a
    · exact ⟨a, Multiset.mem_cons_self a s, ha⟩
    · obtain ⟨ε, hε, hb⟩ : ∃ ε > 0, Metric.ball a ε ∉ F := by
        by_contra hc
        push Not at hc
        exact ha (Metric.nhds_basis_ball.ge_iff.2 hc)
      have hc : (Metric.ball a ε)ᶜ ∈ F := Ultrafilter.compl_mem_iff_notMem.2 hb
      have h2 : Tendsto (fun z => (s.map fun a => z - a).prod) F (𝓝 0) := by
        have h3 : Tendsto (fun z => ε⁻¹ * ‖(z - a) * (s.map fun a => z - a).prod‖) F (𝓝 0) := by
          have := (h.norm).const_mul ε⁻¹
          simpa using this
        refine squeeze_zero_norm' ?_ h3
        filter_upwards [hc] with z hz
        have hz' : ε ≤ ‖z - a‖ := by
          simpa [Metric.mem_ball, dist_eq_norm] using hz
        rw [norm_mul]
        calc ‖(s.map fun a => z - a).prod‖ = ε⁻¹ * (ε * ‖(s.map fun a => z - a).prod‖) := by
              field_simp
          _ ≤ _ := by gcongr
      obtain ⟨b, hb, hF⟩ := ih h2
      exact ⟨b, Multiset.mem_cons_of_mem hb, hF⟩

variable {p : ℕ} [Fact p.Prime]

private theorem encard_galois_orbit_le_iff_collision (U : OpenSubgroup (padicAbsGaloisGroup p)) (d : ℕ) (z : Qb p) :
    {y | ∃ σ ∈ U, σ z = y}.encard ≤ d ↔
      ∀ σ : Fin (d + 1) → padicAbsGaloisGroup p, (∀ i, σ i ∈ U) → ∃ i j, i ≠ j ∧ σ i z = σ j z := by
  constructor
  · intro h σ hσ
    by_contra hc
    push Not at hc
    have hi : Function.Injective fun i => σ i z := fun i j hij => by
      by_contra hne
      exact hc i j hne hij
    have h1 := hi.encard_range.ge
    have h2 : (Set.range fun i => σ i z).encard ≤ {y | ∃ σ ∈ U, σ z = y}.encard :=
      Set.encard_le_encard (by rintro _ ⟨i, rfl⟩; exact ⟨σ i, hσ i, rfl⟩)
    have h3 : ((d + 1 : ℕ) : ℕ∞) ≤ d := by simpa using h1.trans (h2.trans h)
    exact absurd (Nat.cast_le.1 h3) (by omega)
  · intro h
    by_contra hc
    have hc' : ((d + 1 : ℕ) : ℕ∞) ≤ {y | ∃ σ ∈ U, σ z = y}.encard := by
      rw [not_le] at hc
      exact_mod_cast Order.add_one_le_of_lt hc
    obtain ⟨t, ht, htc⟩ := Set.exists_subset_encard_eq hc'
    have hfin : t.Finite := Set.finite_of_encard_eq_coe htc
    have hcard : hfin.toFinset.card = d + 1 := by
      have := hfin.encard_eq_coe_toFinset_card
      rw [htc] at this
      exact_mod_cast this.symm
    let e := (hfin.toFinset.equivFinOfCardEq hcard).symm
    have hm : ∀ i, ∃ σ ∈ U, σ z = (e i : Qb p) := fun i => ht (hfin.mem_toFinset.1 (e i).2)
    choose σ hσ hσz using hm
    obtain ⟨i, j, hij, he⟩ := h σ hσ
    rw [hσz, hσz] at he
    exact hij (e.injective (Subtype.ext he))

private theorem isClosed_setOf_norm_le_one_encard_orbit_le (U : OpenSubgroup (padicAbsGaloisGroup p)) (d : ℕ) :
    IsClosed {z : Qb p | ‖z‖ ≤ 1 ∧ {y | ∃ σ ∈ U, σ z = y}.encard ≤ d} := by
  have hs : {z : Qb p | ‖z‖ ≤ 1 ∧ {y | ∃ σ ∈ U, σ z = y}.encard ≤ d} = {z : Qb p | ‖z‖ ≤ 1} ∩
      ⋂ σ : Fin (d + 1) → padicAbsGaloisGroup p, ⋂ _ : ∀ i, σ i ∈ U, ⋃ i, ⋃ j, {z | i ≠ j ∧ σ i z = σ j z} := by
    ext z
    simp only [Set.mem_ofPred_eq, encard_galois_orbit_le_iff_collision, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion]
  rw [hs]
  refine (isClosed_le continuous_norm continuous_const).inter (isClosed_iInter fun σ =>
    isClosed_iInter fun _ => isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j => ?_)
  by_cases hij : i = j
  · simp [hij]
  · simp only [ne_eq, hij, not_false_eq_true, true_and]
    exact isClosed_eq (isometry_bar (σ i)).continuous (isometry_bar (σ j)).continuous

private theorem natDegree_minpoly_le_orbit_mul_index (U : OpenSubgroup (padicAbsGaloisGroup p)) (d : ℕ) (z : Qb p)
    (h : {y | ∃ σ ∈ U, σ z = y}.encard ≤ d) :
    (minpoly ℚ_[p] z).natDegree ≤ d * (U : Subgroup (padicAbsGaloisGroup p)).index := by
  have hint : IsIntegral ℚ_[p] z := Algebra.IsIntegral.isIntegral z
  have hroot : (minpoly ℚ_[p] z).rootSet (Qb p) = MulAction.orbit (padicAbsGaloisGroup p) z := by
    ext y
    rw [← isConjRoot_iff_mem_minpoly_rootSet hint, IsConjRoot.comm, isConjRoot_iff_orbitRel,
      MulAction.orbitRel_apply]
  have hdeg : (minpoly ℚ_[p] z).natDegree = (MulAction.orbit (padicAbsGaloisGroup p) z).ncard := by
    rw [← hroot, ← card_rootSet_eq_natDegree (K := Qb p) (Algebra.IsSeparable.isSeparable ℚ_[p] z)
      (IsAlgClosed.splits _), Set.ncard_eq_toFinset_card', Set.toFinset_card]
  have horb : {y | ∃ σ ∈ U, σ z = y} = MulAction.orbit (U : Subgroup (padicAbsGaloisGroup p)) z := by
    ext y
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨⟨σ, hσ⟩, rfl⟩
    · rintro ⟨σ, rfl⟩
      exact ⟨σ.1, σ.2, rfl⟩
  have e1 : (MulAction.stabilizer (padicAbsGaloisGroup p) z).relIndex (U : Subgroup (padicAbsGaloisGroup p)) =
      {y | ∃ σ ∈ U, σ z = y}.ncard := by
    rw [horb, ← MulAction.index_stabilizer]
    rfl
  have e2 : (MulAction.stabilizer (padicAbsGaloisGroup p) z).index ∣
      (MulAction.stabilizer (padicAbsGaloisGroup p) z).relIndex (U : Subgroup (padicAbsGaloisGroup p)) *
        (U : Subgroup (padicAbsGaloisGroup p)).index := by
    rw [← Subgroup.inf_relIndex_right, Subgroup.relIndex_mul_index inf_le_right]
    exact Subgroup.index_dvd_of_le inf_le_left
  have : Finite (padicAbsGaloisGroup p ⧸ (U : Subgroup (padicAbsGaloisGroup p))) :=
    Subgroup.quotient_finite_of_isOpen _ U.isOpen
  have : (U : Subgroup (padicAbsGaloisGroup p)).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hU : 0 < (U : Subgroup (padicAbsGaloisGroup p)).index :=
    Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  have hfin : {y | ∃ σ ∈ U, σ z = y}.Finite := Set.finite_of_encard_le_coe h
  have hpos : 0 < {y | ∃ σ ∈ U, σ z = y}.ncard :=
    (Set.ncard_pos hfin).2 ⟨z, 1, U.one_mem, rfl⟩
  have hle : {y | ∃ σ ∈ U, σ z = y}.ncard ≤ d := ENat.toNat_le_of_le_natCast h
  rw [hdeg, ← MulAction.index_stabilizer]
  rw [e1] at e2
  exact (Nat.le_of_dvd (Nat.mul_pos hpos hU) e2).trans (Nat.mul_le_mul_right _ hle)

private theorem exists_monic_integral_equation_of_encard_orbit_le (U : OpenSubgroup (padicAbsGaloisGroup p)) (d : ℕ) (z : Qb p) (hz : ‖z‖ ≤ 1)
    (h : {y | ∃ σ ∈ U, σ z = y}.encard ≤ d) : ∃ c : ℕ → ℤ_[p],
      z ^ (d * (U : Subgroup (padicAbsGaloisGroup p)).index) +
        ∑ i ∈ Finset.range (d * (U : Subgroup (padicAbsGaloisGroup p)).index),
          algebraMap ℚ_[p] (Qb p) (c i : ℚ_[p]) * z ^ i = 0 := by
  have hn := natDegree_minpoly_le_orbit_mul_index U d z h
  set D := d * (U : Subgroup (padicAbsGaloisGroup p)).index with hD
  have hm : (minpoly ℚ_[p] z).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral z)
  have hc : ∀ n, ‖(minpoly ℚ_[p] z).coeff n‖ ≤ 1 := (spectralValue_le_one_iff hm).1 hz
  have hq : (minpoly ℚ_[p] z * X ^ (D - (minpoly ℚ_[p] z).natDegree)).Monic :=
    hm.mul (monic_X_pow _)
  have hqd : (minpoly ℚ_[p] z * X ^ (D - (minpoly ℚ_[p] z).natDegree)).natDegree = D := by
    rw [hm.natDegree_mul (monic_X_pow _), natDegree_X_pow]
    omega
  have hqc : ∀ n, ‖(minpoly ℚ_[p] z * X ^ (D - (minpoly ℚ_[p] z).natDegree)).coeff n‖ ≤ 1 := by
    intro n
    rw [coeff_mul_X_pow']
    split_ifs
    · exact hc _
    · simp
  have h0 : aeval z (minpoly ℚ_[p] z * X ^ (D - (minpoly ℚ_[p] z).natDegree)) = 0 := by
    simp [minpoly.aeval]
  rw [aeval_eq_sum_range, hqd, Finset.sum_range_succ] at h0
  have h1 := hq.coeff_natDegree
  rw [hqd] at h1
  rw [h1, one_smul, add_comm] at h0
  refine ⟨fun i => ⟨_, hqc i⟩, ?_⟩
  simpa only [Algebra.smul_def] using h0

theorem boundedOrbitCompactness_holds : BoundedOrbitCompactness := by
  intro p _ _ U d
  rw [isCompact_iff_ultrafilter_le_nhds]
  intro F hF
  have hKF : {z : Qb p | ‖z‖ ≤ 1 ∧ {y | ∃ σ ∈ U, σ z = y}.encard ≤ d} ∈ F := le_principal_iff.1 hF
  set D := d * (U : Subgroup (padicAbsGaloisGroup p)).index with hD
  have hex : ∀ z : Qb p, ∃ c : ℕ → ℤ_[p], (‖z‖ ≤ 1 ∧ {y | ∃ σ ∈ U, σ z = y}.encard ≤ d) →
      z ^ D + ∑ i ∈ Finset.range D, algebraMap ℚ_[p] (Qb p) (c i : ℚ_[p]) * z ^ i = 0 := fun z => by
    by_cases hz : ‖z‖ ≤ 1 ∧ {y | ∃ σ ∈ U, σ z = y}.encard ≤ d
    · obtain ⟨c, hc⟩ := exists_monic_integral_equation_of_encard_orbit_le U d z hz.1 hz.2
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose c hc using hex
  obtain ⟨c₀, hlim⟩ : ∃ c₀, Tendsto c F (𝓝 c₀) := ⟨(F.map c).lim, (F.map c).le_nhds_lim⟩
  obtain ⟨P, hP⟩ : ∃ P : (Qb p)[X], P = X ^ D + ∑ i ∈ Finset.range D,
      C (algebraMap ℚ_[p] (Qb p) (c₀ i : ℚ_[p])) * X ^ i := ⟨_, rfl⟩
  have hPm : P.Monic := by
    rw [hP, Finset.sum_range]
    exact monic_X_pow_add (degree_sum_fin_lt fun i : Fin D => algebraMap ℚ_[p] (Qb p) (c₀ i : ℚ_[p]))
  have hev : ∀ z, P.eval z =
      z ^ D + ∑ i ∈ Finset.range D, algebraMap ℚ_[p] (Qb p) (c₀ i : ℚ_[p]) * z ^ i := by
    intro z
    simp [hP, eval_finsetSum]
  have hprod : ∀ z, P.eval z = (P.roots.map fun a => z - a).prod := by
    intro z
    conv_lhs => rw [(IsAlgClosed.splits P).eq_prod_roots_of_monic hPm]
    rw [eval_multiset_prod, Multiset.map_map]
    simp
  have ht : Tendsto (fun z => P.eval z) F (𝓝 0) := by
    have hb : Tendsto (fun z => ∑ i ∈ Finset.range D, ‖c₀ i - c z i‖) F (𝓝 0) := by
      have h1 : Tendsto (fun z => ∑ i ∈ Finset.range D, ‖c₀ i - c z i‖) F
          (𝓝 (∑ i ∈ Finset.range D, ‖c₀ i - c₀ i‖)) :=
        tendsto_finsetSum _ fun i _ => (tendsto_const_nhds.sub ((tendsto_pi_nhds.1 hlim) i)).norm
      simpa using h1
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [hKF] with z hz
    have h2 : P.eval z = ∑ i ∈ Finset.range D,
        algebraMap ℚ_[p] (Qb p) ((c₀ i - c z i : ℤ_[p]) : ℚ_[p]) * z ^ i := by
      rw [hev, ← sub_zero (z ^ D + _), ← hc z hz, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [PadicInt.coe_sub, map_sub, sub_mul]
    rw [h2]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, norm_pow, norm_algebraMap', ← PadicInt.norm_def]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz.1)
  obtain ⟨a, -, ha⟩ := exists_mem_ultrafilter_le_nhds_of_tendsto_prod_sub F P.roots (by simpa only [hprod] using ht)
  exact ⟨a, isClosed_iff_ultrafilter.1 (isClosed_setOf_norm_le_one_encard_orbit_le U d) a F ha hKF, ha⟩

end ProPGrothendieck.CurvesOverTowers
