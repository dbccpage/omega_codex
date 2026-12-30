import Gln.ArtinConjecture.GaloisFields.Families.HidaSeparation.PolynomialStatements
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGaloisProofs.PointSeparation
open ArtinGalois.Fam ArtinGalois.Fam.HidaExistenceSeparation ArtinGalois.Fam.PointSeparation
open DworkFamily.St (Ql)
set_option maxHeartbeats 800000

lemma near_root {K : Type} [NormedField K] [IsAlgClosed K] (R : K[X]) (hR : R.Monic) (a : K)
    (hk : 0 < R.natDegree) : ∃ β, R.IsRoot β ∧ ‖a - β‖ ^ R.natDegree ≤ ‖R.eval a‖ := by
  have hc : Multiset.card R.roots = R.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hne : R.roots.toFinset.Nonempty := by
    rw [Multiset.toFinset_nonempty]
    intro h
    rw [h, Multiset.card_zero] at hc
    omega
  obtain ⟨β, hβ, hmin⟩ := R.roots.toFinset.exists_min_image (fun β => ‖a - β‖₊) hne
  refine ⟨β, (mem_roots hR.ne_zero).1 (Multiset.mem_toFinset.1 hβ), ?_⟩
  have he : R.eval a = (R.roots.map fun β => a - β).prod := by
    conv_lhs => rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hR hc]
    rw [eval_multiset_prod, Multiset.map_map]
    simp
  have h2 : ‖(R.roots.map fun β => a - β).prod‖₊ = (R.roots.map fun β => ‖a - β‖₊).prod := by
    have := map_multiset_prod (nnnormHom : K →*₀ NNReal) (R.roots.map fun β => a - β)
    simpa [Multiset.map_map, Function.comp_def] using this
  have h3 := Multiset.pow_card_le_prod (s := R.roots.map fun β => ‖a - β‖₊) (a := ‖a - β‖₊) (by
    intro x hx
    obtain ⟨β', hβ', rfl⟩ := Multiset.mem_map.1 hx
    exact hmin β' (Multiset.mem_toFinset.2 hβ'))
  rw [Multiset.card_map, hc, ← h2, ← he] at h3
  have h4 := NNReal.coe_le_coe.2 h3
  simpa using h4

lemma tend_eval {K : Type} [NormedField K] (P : ℕ → K[X]) (P0 : K[X]) (N : ℕ) (x : ℕ → K) (x0 : K)
    (hP : ∀ᶠ n in NatHyperfilter₂, (P n).natDegree ≤ N) (hP0 : P0.natDegree ≤ N)
    (hc : ∀ i, Tendsto (fun n => (P n).coeff i) NatHyperfilter₂ (𝓝 (P0.coeff i))) (hx : Tendsto x NatHyperfilter₂ (𝓝 x0)) :
    Tendsto (fun n => (P n).eval (x n)) NatHyperfilter₂ (𝓝 (P0.eval x0)) := by
  rw [eval_eq_sum_range' (n := N + 1) (by omega)]
  refine (tendsto_finsetSum _ fun i _ => (hc i).mul (hx.pow i)).congr' ?_
  filter_upwards [hP] with n hn
  exact (eval_eq_sum_range' (by omega) _).symm

theorem roots_holds : QRoots := by
  unfold QRoots
  intro p _ Q Q0 r r0 hQ0 hev hco hr huniq hd
  set m := Q0.natDegree with hm
  have hdeg : ∀ᶠ n in NatHyperfilter₂, (Q n).natDegree ≤ m := hev.mono fun n hn => hn.2.1.le
  have hroot : ∀ᶠ n in NatHyperfilter₂, (Q n).IsRoot (r n) := hev.mono fun n hn =>
    (rootMultiplicity_pos hn.1.ne_zero).1 (by rw [hn.2.2]; exact one_pos)
  have h0 : Q0.eval r0 = 0 := by
    have ht := tend_eval Q Q0 m r r0 hdeg le_rfl hco hr
    refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
    filter_upwards [hroot] with n hn
    exact hn.symm
  have hcod : ∀ i, Tendsto (fun n => (derivative (Q n)).coeff i) NatHyperfilter₂ (𝓝 ((derivative Q0).coeff i)) := by
    intro i
    simp only [coeff_derivative]
    exact (hco (i + 1)).mul_const _
  have htd := tend_eval (fun n => derivative (Q n)) (derivative Q0) m r r0
    (hdeg.mono fun n hn => (natDegree_derivative_le _).trans (by omega))
    ((natDegree_derivative_le _).trans (by omega)) hcod hr
  rw [hd] at htd
  have hm2 : 2 ≤ m := by
    have h1 : 1 < Q0.rootMultiplicity r0 := (one_lt_rootMultiplicity_iff_isRoot hQ0.ne_zero).2 ⟨h0, hd⟩
    have h2 : Q0.rootMultiplicity r0 ≤ m := by
      rw [← count_roots]
      exact (Multiset.count_le_card _ _).trans (card_roots' Q0)
    omega
  have hR : ∀ n, ∃ β : Ql p, ((Q n).Monic ∧ (Q n).natDegree = m ∧ (Q n).rootMultiplicity (r n) = 1) →
      (Q n /ₘ (X - C (r n))).IsRoot β ∧ ‖r n - β‖ ^ (m - 1) ≤ ‖(derivative (Q n)).eval (r n)‖ := by
    intro n
    by_cases hn : (Q n).Monic ∧ (Q n).natDegree = m ∧ (Q n).rootMultiplicity (r n) = 1
    · have hrt : (Q n).IsRoot (r n) := (rootMultiplicity_pos hn.1.ne_zero).1 (by rw [hn.2.2]; exact one_pos)
      have hfac := (mul_divByMonic_eq_iff_isRoot (p := Q n)).2 hrt
      have hmon : (Q n /ₘ (X - C (r n))).Monic :=
        (monic_X_sub_C (r n)).of_mul_monic_left (by rw [hfac]; exact hn.1)
      have hnd : (Q n /ₘ (X - C (r n))).natDegree = m - 1 := by
        rw [natDegree_divByMonic _ (monic_X_sub_C _), natDegree_X_sub_C, hn.2.1]
      have hder : (derivative (Q n)).eval (r n) = (Q n /ₘ (X - C (r n))).eval (r n) := by
        conv_lhs => rw [← hfac]
        simp [derivative_mul]
      obtain ⟨β, hβ, hle⟩ := near_root _ hmon (r n) (by omega)
      rw [hnd] at hle
      exact ⟨β, fun _ => ⟨hβ, by rw [hder]; exact hle⟩⟩
    · exact ⟨0, fun h => absurd h hn⟩
  choose ρ hρ using hR
  have hρroot : ∀ᶠ n in NatHyperfilter₂, (Q n).IsRoot (ρ n) := by
    filter_upwards [hev] with n hn
    have hrt : (Q n).IsRoot (r n) := (rootMultiplicity_pos hn.1.ne_zero).1 (by rw [hn.2.2]; exact one_pos)
    have hfac := (mul_divByMonic_eq_iff_isRoot (p := Q n)).2 hrt
    rw [IsRoot, ← hfac, eval_mul, (hρ n hn).1.eq_zero, mul_zero]
  have hρt : Tendsto ρ NatHyperfilter₂ (𝓝 r0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hε2 : 0 < ε / 2 := by positivity
    have hpow : 0 < (ε / 2) ^ (m - 1) := by positivity
    filter_upwards [hev, (Metric.tendsto_nhds.1 hr) _ hε2, (Metric.tendsto_nhds.1 htd) _ hpow] with n hn h1 h2
    rw [dist_eq_norm] at h1 h2 ⊢
    rw [sub_zero] at h2
    have h3 : ‖r n - ρ n‖ < ε / 2 :=
      lt_of_pow_lt_pow_left₀ (m - 1) hε2.le (lt_of_le_of_lt (hρ n hn).2 h2)
    calc ‖ρ n - r0‖ = ‖(r n - r0) - (r n - ρ n)‖ := by ring_nf
      _ ≤ ‖r n - r0‖ + ‖r n - ρ n‖ := norm_sub_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h3
      _ = ε := by ring
  obtain ⟨n, hn, he⟩ := (hev.and (huniq ρ hρroot hρt)).exists
  have hrt : (Q n).IsRoot (r n) := (rootMultiplicity_pos hn.1.ne_zero).1 (by rw [hn.2.2]; exact one_pos)
  have hfac := (mul_divByMonic_eq_iff_isRoot (p := Q n)).2 hrt
  have hder : (derivative (Q n)).IsRoot (r n) := by
    rw [IsRoot, ← hfac]
    have := (hρ n hn).1
    rw [he] at this
    simp [derivative_mul, this.eq_zero]
  have := (one_lt_rootMultiplicity_iff_isRoot hn.1.ne_zero).2 ⟨hrt, hder⟩
  omega

end ArtinGaloisProofs.PointSeparation
