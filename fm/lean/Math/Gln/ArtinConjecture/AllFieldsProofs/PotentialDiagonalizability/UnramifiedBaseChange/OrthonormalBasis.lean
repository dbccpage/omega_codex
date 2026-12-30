import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.UnramifiedBaseChange.RootsOfUnity
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.RootOfUnityAdjunction
open PadicHodge Polynomial
open scoped Classical
variable {p : ℕ} [Fact p.Prime]

theorem adj_norm_le {d : ℕ} (V : Matrix (Fin d) (Fin d) (Qp p)) (hV : ∀ i j, ‖V i j‖ ≤ 1) (i j : Fin d) :
    ‖V.adjugate i j‖ ≤ 1 := by
  let R := OE (⊤ : PadicCoeffField p)
  let V' : Matrix (Fin d) (Fin d) R := fun a b => ⟨V a b, ⟨IntermediateField.mem_top, hV a b⟩⟩
  have hmap : (R.val.toRingHom).mapMatrix V' = V := by ext a b; rfl
  have := RingHom.map_adjugate (R.val.toRingHom) V'
  rw [hmap] at this
  rw [← this]
  exact (V'.adjugate i j).2.2

theorem ortho (F : PadicCoeffField p) {ζ : Qp p} {N : ℕ} (hN : 0 < N) (hp : ¬ p ∣ N) (hζ : ζ ^ N = 1)
    {y : Qp p} (hy : y ∈ IntermediateField.adjoin F {ζ}) :
    ∃ a : ℕ → F, y = ∑ i ∈ Finset.range (minpoly F ζ).natDegree, (a i : Qp p) * ζ ^ i ∧
      ∀ i, ‖(a i : Qp p)‖ ≤ ‖y‖ := by
  have hint : IsIntegral F ζ := ⟨X ^ N - 1, monic_X_pow_sub_C 1 hN.ne', by simp [hζ]⟩
  set g := minpoly F ζ with hg
  set d := g.natDegree with hd
  have hgm : g.Monic := minpoly.monic hint
  have hy' : y ∈ Algebra.adjoin F {ζ} := by
    rw [← IntermediateField.adjoin_toSubalgebra {ζ}]; exact hy
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hy'
  obtain ⟨q, rfl⟩ := hy'
  set r := q %ₘ g with hr
  have hrζ : aeval ζ r = aeval ζ q := aeval_modByMonic_eq_self_of_root (minpoly.aeval F ζ)
  have hd0 : 0 < d := minpoly.natDegree_pos hint
  have hrd : r.natDegree < d := by
    rcases eq_or_ne r 0 with h0 | h0
    · rw [h0, natDegree_zero]; exact hd0
    · exact natDegree_lt_natDegree h0 (degree_modByMonic_lt _ hgm)
  have hsum : aeval ζ q = ∑ i ∈ Finset.range d, ((r.coeff i : F) : Qp p) * ζ ^ i := by
    rw [← hrζ, aeval_eq_sum_range' hrd]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def]; rfl
  refine ⟨fun i => r.coeff i, hsum, ?_⟩
  have hsep : g.Separable := Algebra.IsSeparable.isSeparable F ζ
  have hspl : (g.map (algebraMap F (Qp p))).Splits := IsAlgClosed.splits _
  have hcard : Fintype.card (g.rootSet (Qp p)) = d := card_rootSet_eq_natDegree hsep hspl
  let e : Fin d ≃ g.rootSet (Qp p) := (Fintype.equivFinOfCardEq hcard).symm
  let ρ : Fin d → Qp p := fun c => (e c : Qp p)
  have hρinj : Function.Injective ρ := fun a b h => e.injective (Subtype.ext h)
  have hρroot : ∀ c, aeval (ρ c) g = 0 := fun c => by
    have := (e c).2
    rw [mem_rootSet] at this
    exact this.2
  have hdvd : g ∣ X ^ N - 1 := minpoly.dvd F ζ (by simp [hζ])
  have hρN : ∀ c, ρ c ^ N = 1 := fun c => by
    obtain ⟨k, hk⟩ := hdvd
    have := congrArg (aeval (ρ c)) hk
    rw [map_mul, hρroot c, zero_mul] at this
    simpa [sub_eq_zero] using this
  have hconj : ∀ c, ∃ σ : Qp p ≃ₐ[F] Qp p, σ ζ = ρ c := fun c => by
    obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root (K := F) (L := Qp p) hint.isAlgebraic (hρroot c)
    exact ⟨σ.symm, by rw [← hσ, AlgEquiv.symm_apply_apply]⟩
  set y := aeval ζ q with hyq
  let a' : Fin d → Qp p := fun i => ((r.coeff i : F) : Qp p)
  let V : Matrix (Fin d) (Fin d) (Qp p) := Matrix.vandermonde ρ
  have hw : ∀ c, ‖(V.mulVec a') c‖ = ‖y‖ := fun c => by
    obtain ⟨σ, hσ⟩ := hconj c
    have e1 : (V.mulVec a') c = σ y := by
      rw [hsum, map_sum]
      simp only [Matrix.mulVec, dotProduct, V, Matrix.vandermonde_apply, a']
      rw [Finset.sum_range (fun i => σ (((r.coeff i : F) : Qp p) * ζ ^ i))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow, hσ, mul_comm]
      congr 1
      exact (σ.commutes (r.coeff i)).symm
    rw [e1]
    exact norm_gal (σ.restrictScalars ℚ_[p]) y
  have hdet : ‖V.det‖ = 1 := by
    rw [Matrix.det_vandermonde, norm_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [norm_prod]
    refine Finset.prod_eq_one fun j hj => ?_
    have hij : i ≠ j := fun h => by simp [h] at hj
    exact norm_sub_eq_one_of_pow_eq_one_of_ne hN hp (hρN j) (hρN i) (fun h => hij (hρinj h).symm)
  have hdet0 : V.det ≠ 0 := fun h => by rw [h, norm_zero] at hdet; exact zero_ne_one hdet
  have hU : IsUnit V.det := isUnit_iff_ne_zero.2 hdet0
  have ha' : a' = V⁻¹.mulVec (V.mulVec a') := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul V hU, Matrix.one_mulVec]
  have hinv : ∀ i c, ‖V⁻¹ i c‖ ≤ 1 := fun i c => by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, norm_mul, Ring.inverse_eq_inv', norm_inv, hdet,
      inv_one, one_mul]
    refine adj_norm_le V (fun a b => ?_) i c
    simp only [V, Matrix.vandermonde_apply, norm_pow, norm_eq_one_of_pow_eq_one₇ hN (hρN a), one_pow, le_refl]
  intro i
  by_cases hi : i < d
  · have : ((r.coeff i : F) : Qp p) = a' ⟨i, hi⟩ := rfl
    show ‖((r.coeff i : F) : Qp p)‖ ≤ ‖y‖
    rw [this, ha']
    show ‖∑ c, V⁻¹ ⟨i, hi⟩ c * (V.mulVec a') c‖ ≤ ‖y‖
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun c _ => ?_
    rw [norm_mul, hw c]
    calc ‖V⁻¹ ⟨i, hi⟩ c‖ * ‖y‖ ≤ 1 * ‖y‖ := by gcongr; exact hinv _ _
      _ = ‖y‖ := one_mul _
  · have : r.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hrd (not_lt.1 hi))
    show ‖((r.coeff i : F) : Qp p)‖ ≤ ‖y‖
    rw [this]; simp

end ArtinAllFieldsProofs.RootOfUnityAdjunction
