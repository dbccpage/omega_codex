import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Siegel.Noether
open IsLocalRing

section valued
variable {K : Type} [Field K] [IsAlgClosed K]

theorem infinite_residueField (O : ValuationSubring K) : Infinite (ResidueField O) := by
  suffices IsAlgClosed (ResidueField O) from inferInstance
  refine IsAlgClosed.of_exists_root _ fun P hP hirr => ?_
  obtain ⟨Q, rfl, hdeg, hQ⟩ := Polynomial.lifts_and_degree_eq_and_monic
    (Polynomial.map_surjective _ (residue_surjective (R := O)) P) hP
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero K Q (hdeg ▸ hirr.degree_pos.ne')
  obtain ⟨x, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := O) (K := K) ⟨Q, hQ, hx⟩
  have h : Q.eval x = 0 := by
    rwa [Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, FaithfulSMul.algebraMap_eq_zero_iff] at hx
  exact ⟨residue O x, by rw [Polynomial.eval_map_apply, h, map_zero]⟩

variable {v : AbsoluteValue K ℝ}

theorem exists_polydisc_eval_ne_zero (hv : IsNonarchimedean v) {ι : Type} {P : MvPolynomial ι K}
    (hP : P ≠ 0) :
    ∃ c : ι → K, (∀ i, v (c i) ≤ 1) ∧ ∀ u : ι → K, (∀ i, v (u i - c i) < 1) → P.eval u ≠ 0 := by
  let w : Valuation K NNReal :=
    { toFun x := ⟨v x, v.nonneg x⟩
      map_zero' := NNReal.eq v.map_zero
      map_one' := NNReal.eq v.map_one
      map_mul' x y := NNReal.eq (v.map_mul x y)
      map_add_le_max' x y := hv x y }
  let O := w.valuationSubring
  have := infinite_residueField O
  obtain ⟨m, hm, hmax⟩ := P.support.exists_max_image (fun m => v (P.coeff m))
    (MvPolynomial.support_nonempty.2 hP)
  rw [MvPolynomial.mem_support_iff] at hm
  obtain ⟨Q, hQ⟩ : (P.coeff m)⁻¹ • P ∈ Set.range (MvPolynomial.map O.subtype) := by
    refine MvPolynomial.mem_range_map_iff_coeffs_subset.2 fun x hx => ?_
    obtain ⟨n, hn, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hx
    refine ⟨⟨(P.coeff m)⁻¹ * P.coeff n, show v _ ≤ 1 from ?_⟩, rfl⟩
    rw [map_mul, map_inv₀]
    exact inv_mul_le_one_of_le₀ (hmax n (MvPolynomial.support_smul hn)) (v.nonneg _)
  have hQm : Q.coeff m = 1 := by
    simpa [MvPolynomial.coeff_map, hm] using congrArg (fun R : MvPolynomial ι K => R.coeff m) hQ
  obtain ⟨c, hc⟩ : ∃ c, (Q.map (residue O)).eval c ≠ 0 := by
    by_contra! h
    have h0 : Q.map (residue O) = 0 := MvPolynomial.funext fun c => by rw [h, map_zero]
    simpa [MvPolynomial.coeff_map, hQm] using congrArg (fun R : MvPolynomial ι _ => R.coeff m) h0
  obtain ⟨c, rfl⟩ := (residue_surjective (R := O)).comp_left c
  refine ⟨fun i => c i, fun i => (c i).2, fun u hu h0 => hc ?_⟩
  let u' : ι → O := fun i => ⟨u i, by
    simpa using O.add_mem (u i - c i) _ (hu i).le (c i).2⟩
  have hres : residue O ∘ u' = residue O ∘ c := funext fun i =>
    Ideal.Quotient.eq.2 ((Valuation.mem_maximalIdeal_iff K w).2 (hu i))
  have hzero : Q.eval u' = 0 := O.subtype_injective <| by
    rw [MvPolynomial.map_eval, hQ, MvPolynomial.smul_eval, show O.subtype ∘ u' = u from rfl, h0]
    simp
  change (Q.map (residue O)).eval (residue O ∘ c) = 0
  rw [← hres, ← MvPolynomial.map_eval, hzero, map_zero]

theorem exists_projection (hv : IsNonarchimedean v) {n : ℕ} {P : MvPolynomial (Fin (n + 2)) K}
    (hP : P ≠ 0) :
    ∃ c : Fin (n + 1) → K, (∀ i, v (c i) ≤ 1) ∧ ∀ x : Fin (n + 2) → K, (∀ a : K, P.eval (a • x) = 0) →
      ∀ j, ∃ i, v (x j) ≤ v (x i.succ - c i * x 0) := by
  obtain ⟨c, hc, hne⟩ := exists_polydisc_eval_ne_zero hv (mul_ne_zero hP (MvPolynomial.X_ne_zero 0))
  have hc0 : v (c 0) = 1 := by
    refine (hc 0).eq_of_not_lt fun h => hne (Function.update c 0 0) (fun i => ?_) (by simp)
    by_cases hi : i = 0 <;> simp [hi, h]
  have hc0' : c 0 ≠ 0 := fun h => by simp [h] at hc0
  have hle (i : Fin (n + 1)) : v (c i.succ / c 0) ≤ 1 := by simpa [hc0] using hc i.succ
  refine ⟨fun i => c i.succ / c 0, hle, fun x hx j => ?_⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin (n + 1), v (x 0) ≤ v (x i.succ - c i.succ / c 0 * x 0) := by
    by_contra! h
    have hx0 : x 0 ≠ 0 := v.pos_iff.1 ((v.nonneg _).trans_lt (h 0))
    refine hne ((c 0 / x 0) • x) (Fin.cases (by simp [hx0]) fun i => ?_) (by simp [hx])
    have : ((c 0 / x 0) • x) i.succ - c i.succ = c 0 * ((x i.succ - c i.succ / c 0 * x 0) / x 0) := by
      simp only [Pi.smul_apply, smul_eq_mul]; field_simp
    rw [this, map_mul, hc0, one_mul, map_div₀]
    exact (div_lt_one (v.pos hx0)).2 (h i)
  refine Fin.cases ⟨i₀, hi₀⟩ (fun j => ?_) j
  have := hv (x j.succ - c j.succ / c 0 * x 0) (c j.succ / c 0 * x 0)
  rw [sub_add_cancel, le_max_iff, map_mul] at this
  rcases this with h | h
  · exact ⟨j, h⟩
  · exact ⟨i₀, h.trans ((mul_le_of_le_one_left (v.nonneg _) (hle j)).trans hi₀)⟩

theorem exists_dominating_family (hv : IsNonarchimedean v) {E : Type} [AddCommGroup E] [Module K E]
    {M : Set E} {Z : Set (E → K)} {n : ℕ} (hne : M.Nonempty)
    (hM : ∀ f ∈ M, ∀ g ∈ M, ∀ c : K, v c ≤ 1 → f - c • g ∈ M)
    (hZ : ∀ ξ ∈ Z, ∀ f ∈ M, ∀ g ∈ M, ∀ c : K, ξ (f - c • g) = ξ f - c * ξ g)
    (hrel : ∀ f : Fin (n + 2) → E, (∀ i, f i ∈ M) →
      ∃ P : MvPolynomial (Fin (n + 2)) K, P ≠ 0 ∧ ∀ ξ ∈ Z, ∀ a : K, P.eval (a • ξ ∘ f) = 0)
    {S : Set E} (hS : S.Finite) (hSM : S ⊆ M) :
    ∃ f : Fin (n + 1) → E, (∀ i, f i ∈ M) ∧ ∀ ξ ∈ Z, ∀ g ∈ S, ∃ i, v (ξ g) ≤ v (ξ (f i)) := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨fun _ => hne.some, fun _ => hne.some_mem, by simp⟩
  | @insert g S _ _ ih =>
    obtain ⟨hg, hSM⟩ := Set.insert_subset_iff.1 hSM
    obtain ⟨f, hf, hdom⟩ := ih hSM
    obtain ⟨P, hP, hzero⟩ := hrel (Fin.cons g f) (Fin.cases hg hf)
    obtain ⟨c, hc, hproj⟩ := exists_projection hv hP
    refine ⟨fun i => f i - c i • g, fun i => hM _ (hf i) _ hg _ (hc i), fun ξ hξ g' hg' => ?_⟩
    simp only [hZ ξ hξ _ (hf _) _ hg]
    rcases hg' with rfl | hg'
    · exact hproj _ (hzero ξ hξ) 0
    · obtain ⟨j, hj⟩ := hdom ξ hξ g' hg'
      exact (hproj _ (hzero ξ hξ) j.succ).imp fun _ => hj.trans

end valued

section derivations
variable {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] {t : Set F}
  [Algebra.IsAlgebraic (IntermediateField.adjoin K t) F]

theorem derivation_eq_zero {D : Derivation K F F} (hD : ∀ s ∈ t, D s = 0) (f : F) : D f = 0 := by
  let L := IntermediateField.adjoin K t
  have hL (x : F) (hx : x ∈ L) : D x = 0 := by
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx => exact hD x hx
    | algebraMap c => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | inv x _ hx => simp [Derivation.leibniz_inv, hx]
    | mul x y _ _ hx hy => simp [hx, hy]
  let D' : Derivation L F F :=
    { toFun := D
      map_add' := map_add D
      map_smul' c x := by simp [Algebra.smul_def, hL c c.2]
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := D.leibniz }
  have h := D'.map_aeval (minpoly L f) f
  rw [minpoly.aeval, map_zero] at h
  exact (smul_eq_zero.1 h.symm).resolve_left
    ((Algebra.IsSeparable.isSeparable L f).aeval_derivative_ne_zero (minpoly.aeval L f))

variable (K) in
theorem exists_relation_derivation (ht : t.Finite) :
    ∃ n : ℕ, ∀ f : Fin (n + 2) → F, ∃ P : MvPolynomial (Fin (n + 2)) K, P ≠ 0 ∧
      ∀ D : Derivation K F F, P.aeval (fun i => D (f i)) = 0 := by
  have := ht.fintype
  let d (f : F) : Derivation K F F →ₗ[F] F := ⟨⟨fun D => D f, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hform (f : F) : ∃ Q : MvPolynomial t F, ∀ D : Derivation K F F, Q.eval (fun s : t => D s) = D f := by
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun F).1
      (mem_span_of_iInf_ker_le_ker (L := fun s : t => d s) (K := d f) fun D hD =>
        derivation_eq_zero (t := t) (fun s hs => (Submodule.mem_iInf _).1 hD ⟨s, hs⟩) f)
    exact ⟨∑ s, a s • MvPolynomial.X s, fun D => by simpa [d] using LinearMap.congr_fun ha D⟩
  choose Q hQ using hform
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Algebra.trdeg K (MvPolynomial t F) = n := by
    have : Algebra.IsAlgebraic (Algebra.adjoin K t) F :=
      IntermediateField.isAlgebraic_adjoin_iff_top.1 inferInstance
    rw [← Cardinal.lt_aleph0, ← trdeg_add_eq K F]
    exact Cardinal.add_lt_aleph0 ((Algebra.IsAlgebraic.trdeg_le_cardinalMk K t).trans_lt ht.lt_aleph0)
      (by simp)
  refine ⟨n, fun f => ?_⟩
  have hdep : ¬ AlgebraicIndependent K fun i => Q (f i) := fun h => by
    have := h.cardinalMk_le_trdeg
    rw [hn, Cardinal.mk_fin, Nat.cast_le] at this
    omega
  simp only [algebraicIndependent_iff, not_forall] at hdep
  obtain ⟨P, hP, hP0⟩ := hdep
  refine ⟨P, hP0, fun D => ?_⟩
  have := congrArg ((MvPolynomial.aeval (R := F) fun s : t => D s).restrictScalars K) hP
  rw [MvPolynomial.comp_aeval_apply] at this
  simpa [hQ] using this

end derivations
end MainClauses.AnabelianReciprocity.Forms.Siegel.Noether
