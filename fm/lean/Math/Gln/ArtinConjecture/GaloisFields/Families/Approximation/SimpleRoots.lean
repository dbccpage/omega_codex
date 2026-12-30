import Gln.ArtinConjecture.GaloisFields.Statements.Families.CommutativeAlgebraLemmas
set_option autoImplicit false
open Filter Topology Polynomial
noncomputable section
namespace ArtinGaloisProofs.f7_73h
open DworkFamily.St (Ql)
variable {p : ℕ} [Fact p.Prime]

theorem norm_aut (σ : Ql p ≃ₐ[ℚ_[p]] Ql p) (x : Ql p) : ‖σ x‖ = ‖x‖ := by
  rw [← PadicAlgCl.spectralNorm_eq p (σ x), ← PadicAlgCl.spectralNorm_eq p x]
  exact (spectralNorm_eq_of_equiv σ x).symm

theorem exists_near {e : ℕ} (he : e ≠ 0) (P : (Ql p)[X]) (hm : P.Monic) (hd : P.natDegree = e)
    (α : Ql p) : ∃ b, P.IsRoot b ∧ ‖α - b‖ ^ e ≤ ‖P.eval α‖ := by
  classical
  have hs : P.Splits := IsAlgClosed.splits P
  have hc : Multiset.card P.roots = e := by rw [← hd]; exact hs.natDegree_eq_card_roots.symm
  have hne : P.roots.toFinset.Nonempty := by
    rw [Multiset.toFinset_nonempty]; intro h; simp [h] at hc; exact he hc.symm
  obtain ⟨b, hb, hmin⟩ := P.roots.toFinset.exists_min_image (fun r => ‖α - r‖) hne
  refine ⟨b, isRoot_of_mem_roots (Multiset.mem_toFinset.1 hb), ?_⟩
  have h := Multiset.prod_map_le_prod_map₀ (s := P.roots) (fun _ => ‖α - b‖) (fun r => ‖α - r‖)
    (fun _ _ => norm_nonneg _) (fun r hr => hmin r (Multiset.mem_toFinset.2 hr))
  simp only [Multiset.map_const', Multiset.prod_replicate, hc] at h
  refine h.trans (le_of_eq ?_)
  rw [hs.eval_eq_prod_roots_of_monic hm]
  have h2 := map_multiset_prod (normHom : Ql p →*₀ ℝ) (P.roots.map fun r => α - r)
  simp only [Multiset.map_map, Function.comp_def, normHom_apply] at h2
  exact h2.symm

theorem eval_sub_eval_eq_sum_mul_sub (P : (Ql p)[X]) {N : ℕ} (hN : P.natDegree < N) (u v : Ql p) :
    P.eval u - P.eval v =
      (∑ i ∈ Finset.range N, P.coeff i * ∑ k ∈ Finset.range i, u ^ k * v ^ (i - 1 - k)) * (u - v) := by
  rw [eval_eq_sum_range' hN, eval_eq_sum_range' hN, ← Finset.sum_sub_distrib, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, geom_sum₂_mul, mul_sub]

theorem deriv_eval (P : (Ql p)[X]) {N : ℕ} (hN : P.natDegree < N) (a : Ql p) :
    ∑ i ∈ Finset.range N, P.coeff i * ∑ k ∈ Finset.range i, a ^ k * a ^ (i - 1 - k) =
      (derivative P).eval a := by
  conv_rhs => rw [P.as_sum_range' N hN]
  rw [derivative_sum, eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [geom_sum₂_self, derivative_monomial, eval_monomial]
  ring

end ArtinGaloisProofs.f7_73h

open ArtinGaloisProofs.f7_73h in
theorem ArtinGalois.Fam.boundedSeqSimpleRootLift_holds : ArtinGalois.Fam.BoundedSeqSimpleRootLift := by
  unfold ArtinGalois.Fam.BoundedSeqSimpleRootLift
  intro p _ e P Q α hP hlim hα hdα
  have hQd : Q.natDegree ≤ e := natDegree_le_iff_coeff_eq_zero.2 fun i hi => by
    refine tendsto_nhds_unique (hlim i) (tendsto_const_nhds.congr fun n => ?_)
    exact (coeff_eq_zero_of_natDegree_lt (by rw [(hP n).2]; exact hi)).symm
  have hQe : Q.coeff e = 1 := by
    refine tendsto_nhds_unique (hlim e) (tendsto_const_nhds.congr fun n => ?_)
    have := (hP n).1.coeff_natDegree
    rw [(hP n).2] at this
    exact this.symm
  have he : e ≠ 0 := by
    intro h0; subst h0
    have hQ : Q = C (Q.coeff 0) := eq_C_of_natDegree_le_zero hQd
    rw [hQe] at hQ
    rw [hQ] at hα
    simp at hα
  have hN : Q.natDegree < e + 1 := by omega
  have hNP : ∀ n, (P n).natDegree < e + 1 := fun n => by rw [(hP n).2]; omega
  choose β hβ using fun n => exists_near he (P n) (hP n).1 (hP n).2 α
  have hev : Tendsto (fun n => (P n).eval α) NatHyperfilter₂ (𝓝 0) := by
    have h := tendsto_finsetSum (Finset.range (e + 1)) fun i _ => (hlim i).mul_const (α ^ i)
    rw [← eval_eq_sum_range' hN, hα.eq_zero] at h
    exact h.congr fun n => (eval_eq_sum_range' (hNP n) α).symm
  have hβt : Tendsto β NatHyperfilter₂ (𝓝 α) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [Metric.tendsto_nhds.1 hev (ε ^ e) (pow_pos hε e)] with n hn
    rw [dist_zero_right] at hn
    rw [dist_eq_norm, norm_sub_rev]
    exact lt_of_pow_lt_pow_left₀ e hε.le ((hβ n).2.trans_lt hn)
  refine ⟨β, Eventually.of_forall fun n => (hβ n).1, hβt, ?_⟩
  intro E _ hαE hcE
  classical
  have hG : IsGalois ℚ_[p] (DworkFamily.St.Ql p) := inferInstance
  have hσ : ∀ n, ∃ σ : DworkFamily.St.Ql p ≃ₐ[ℚ_[p]] DworkFamily.St.Ql p, σ ∈ E.fixingSubgroup ∧ (σ (β n) = β n → β n ∈ E) := by
    intro n
    by_cases h : β n ∈ E
    · exact ⟨1, one_mem _, fun _ => h⟩
    · have h' : β n ∉ IntermediateField.fixedField E.fixingSubgroup := by
        rwa [InfiniteGalois.fixedField_fixingSubgroup E]
      simp only [IntermediateField.mem_fixedField_iff, not_forall] at h'
      obtain ⟨σ, hσE, hne⟩ := h'
      exact ⟨σ, hσE, fun h2 => absurd h2 hne⟩
  choose σ hσE hσm using hσ
  have hfix : ∀ n, ∀ x ∈ E, σ n x = x := fun n x hx =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 (hσE n) x hx
  have hroot : ∀ n, (P n).eval (σ n (β n)) = 0 := by
    intro n
    have h : σ n ((P n).eval (β n)) = (P n).eval (σ n (β n)) := by
      simp only [eval_eq_sum_range, map_sum, map_mul, map_pow, hfix n _ (hcE n _)]
    rw [← h, (hβ n).1.eq_zero, map_zero]
  have hσt : Tendsto (fun n => σ n (β n)) NatHyperfilter₂ (𝓝 α) := by
    rw [tendsto_iff_norm_sub_tendsto_zero] at hβt ⊢
    refine hβt.congr fun n => ?_
    rw [← norm_aut (σ n) (β n - α), map_sub, hfix n α hαE]
  have hsum := tendsto_finsetSum (Finset.range (e + 1)) fun i _ =>
    (hlim i).mul (tendsto_finsetSum (Finset.range i) fun k _ =>
      (hσt.pow k).mul (hβt.pow (i - 1 - k)))
  rw [deriv_eval Q hN α] at hsum
  filter_upwards [hsum.eventually_ne hdα] with n hn
  apply hσm n
  have h := eval_sub_eval_eq_sum_mul_sub (P n) (hNP n) (σ n (β n)) (β n)
  rw [hroot n, (hβ n).1.eq_zero, sub_zero] at h
  exact sub_eq_zero.1 ((mul_eq_zero.1 h.symm).resolve_left hn)
