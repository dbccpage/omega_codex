import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.UnramifiedCoefficientExtension.RootsOfUnityNorm
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.UnramifiedCyclotomicExtension
open Polynomial
variable {p : ℕ} [Fact p.Prime]


theorem norm_sub_le_max_padicAlgCl (a b : (PadicAlgCl p)) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (by rw [norm_neg])

def HasIntegralCoeffs₆ (f : (PadicAlgCl p)[X]) : Prop := ∀ n, ‖f.coeff n‖ ≤ 1

theorem hasIntegralCoeffs_mul₃ {f g : (PadicAlgCl p)[X]} (hf : HasIntegralCoeffs₆ f) (hg : HasIntegralCoeffs₆ g) : HasIntegralCoeffs₆ (f * g) := fun n => by
  rw [coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x _ => ?_
  rw [norm_mul]; exact mul_le_one₀ (hf _) (norm_nonneg _) (hg _)

theorem hasIntegralCoeffs_one₂ : HasIntegralCoeffs₆ (1 : (PadicAlgCl p)[X]) := fun n => by
  rw [coeff_one]; split_ifs <;> simp

theorem hasIntegralCoeffs_prod {ι : Type} (s : Finset ι) (f : ι → (PadicAlgCl p)[X]) (h : ∀ i ∈ s, HasIntegralCoeffs₆ (f i)) :
    HasIntegralCoeffs₆ (∏ i ∈ s, f i) :=
  Finset.prod_induction f HasIntegralCoeffs₆ (fun _ _ => hasIntegralCoeffs_mul₃) hasIntegralCoeffs_one₂ h

theorem hasIntegralCoeffs_basisDivisor {x y : (PadicAlgCl p)} (hxy : ‖x - y‖ = 1) (hy : ‖y‖ ≤ 1) :
    HasIntegralCoeffs₆ (Lagrange.basisDivisor x y) := fun n => by
  rw [Lagrange.basisDivisor, coeff_C_mul, norm_mul, norm_inv, hxy, inv_one, one_mul, coeff_sub, coeff_X, coeff_C]
  refine (norm_sub_le_max_padicAlgCl _ _).trans (max_le ?_ ?_)
  · split_ifs <;> simp
  · split_ifs
    · exact hy
    · simp

theorem coeff_le_of_eval {s : Finset (PadicAlgCl p)} (hs : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ‖x - y‖ = 1) (hs1 : ∀ x ∈ s, ‖x‖ ≤ 1)
    {f : (PadicAlgCl p)[X]} (hdeg : f.degree < s.card) {C : ℝ} (hC : 0 ≤ C) (hev : ∀ x ∈ s, ‖f.eval x‖ ≤ C) (n : ℕ) :
    ‖f.coeff n‖ ≤ C := by
  classical
  have hf := Lagrange.eq_interpolate (s := s) (v := id) (Set.injOn_id _) hdeg
  rw [show f.coeff n = (Lagrange.interpolate s id (fun i => f.eval (id i))).coeff n from
    congrArg (fun g : (PadicAlgCl p)[X] => g.coeff n) hf, Lagrange.interpolate_apply, finset_sum_coeff]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun x hx => ?_
  rw [coeff_C_mul, norm_mul]
  have hb : HasIntegralCoeffs₆ (Lagrange.basis s id x) := by
    unfold Lagrange.basis
    exact hasIntegralCoeffs_prod _ _ fun y hy => hasIntegralCoeffs_basisDivisor
      (hs x hx y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy).symm) (hs1 y (Finset.mem_of_mem_erase hy))
  calc ‖f.eval (id x)‖ * ‖(Lagrange.basis s id x).coeff n‖ ≤ C * 1 :=
        mul_le_mul (hev x hx) (hb n) (norm_nonneg _) hC
    _ = C := mul_one C


theorem norm_gal_K (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (τ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (y : PadicAlgCl p) : ‖τ y‖ = ‖y‖ :=
  PadicHodge.norm_gal (τ.restrictScalars ℚ_[p]) y

theorem isIntegral_root (K : IntermediateField ℚ_[p] (PadicAlgCl p)) {m : ℕ} (hm0 : 0 < m) {ζ : (PadicAlgCl p)} (hζ : ζ ^ m = 1) : IsIntegral K ζ := by
  have : IsIntegral K (ζ ^ m) := by rw [hζ]; exact isIntegral_one
  exact IsIntegral.of_pow hm0 this

theorem coeff_norm_le (K : IntermediateField ℚ_[p] (PadicAlgCl p)) {m : ℕ} (hm0 : 0 < m) (hm : ¬ p ∣ m) {ζ : (PadicAlgCl p)} (hζ : ζ ^ m = 1) (h : K[X])
    (hd : h.natDegree < (minpoly K ζ).natDegree) (i : ℕ) : ‖((h.coeff i : K) : (PadicAlgCl p))‖ ≤ ‖aeval ζ h‖ := by
  classical
  have hint : IsIntegral K ζ := isIntegral_root K hm0 hζ
  have : Normal K (PadicAlgCl p) := IntermediateField.normal ℚ_[p] (PadicAlgCl p) K
  have hg0 : minpoly K ζ ≠ 0 := minpoly.ne_zero hint
  have hgm : minpoly K ζ ∣ (X ^ m - 1 : K[X]) := minpoly.dvd K ζ (by simp [hζ])
  have hG0 : (minpoly K ζ).map (algebraMap K (PadicAlgCl p)) ≠ 0 := Polynomial.map_ne_zero hg0
  have hmem : ∀ r ∈ ((minpoly K ζ).map (algebraMap K (PadicAlgCl p))).roots.toFinset, aeval r (minpoly K ζ) = 0 := by
    intro r hr
    rw [Multiset.mem_toFinset, mem_roots hG0, IsRoot, eval_map_algebraMap] at hr
    exact hr
  have hroot : ∀ r ∈ ((minpoly K ζ).map (algebraMap K (PadicAlgCl p))).roots.toFinset, r ^ m = 1 := by
    intro r hr
    obtain ⟨q, hq⟩ := hgm
    have := congrArg (aeval r) hq
    rw [map_mul, hmem r hr, zero_mul, map_sub, map_pow, aeval_X, map_one] at this
    exact sub_eq_zero.1 this
  have hcard : ((minpoly K ζ).map (algebraMap K (PadicAlgCl p))).roots.toFinset.card = (minpoly K ζ).natDegree := by
    have hsep : ((minpoly K ζ).map (algebraMap K (PadicAlgCl p))).Separable := (minpoly.irreducible hint).separable.map
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep), IsAlgClosed.card_roots_eq_natDegree, natDegree_map]
  have hconj : ∀ r ∈ ((minpoly K ζ).map (algebraMap K (PadicAlgCl p))).roots.toFinset, ‖aeval r h‖ = ‖aeval ζ h‖ := by
    intro r hr
    have hmin : minpoly K r = minpoly K ζ :=
      (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) (hmem r hr) (minpoly.monic hint)).symm
    obtain ⟨τ, hτ⟩ := (Normal.minpoly_eq_iff_mem_orbit (PadicAlgCl p)).1 hmin
    have hτ' : τ ζ = r := hτ
    rw [← hτ', aeval_algHom_apply τ ζ h]
    exact norm_gal_K K τ _
  have hdeg : (h.map (algebraMap K (PadicAlgCl p))).degree < ((minpoly K ζ).map (algebraMap K (PadicAlgCl p))).roots.toFinset.card := by
    rw [hcard]
    refine degree_le_natDegree.trans_lt ?_
    rw [natDegree_map]; exact_mod_cast hd
  have key := coeff_le_of_eval (s := ((minpoly K ζ).map (algebraMap K (PadicAlgCl p))).roots.toFinset)
    (fun x hx y hy hxy => norm_sub_roots hm0 hm (hroot x hx) (hroot y hy) hxy)
    (fun x hx => (norm_root_eq_one hm0 (hroot x hx)).le) hdeg (norm_nonneg (aeval ζ h))
    (fun x hx => by rw [eval_map_algebraMap, hconj x hx]) i
  rw [coeff_map] at key
  exact key

theorem norm_aeval_le (K : IntermediateField ℚ_[p] (PadicAlgCl p)) {ζ : (PadicAlgCl p)} (hζ : ‖ζ‖ ≤ 1) (h : K[X]) {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ i, ‖((h.coeff i : K) : (PadicAlgCl p))‖ ≤ C) : ‖aeval ζ h‖ ≤ C := by
  rw [aeval_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun i _ => ?_
  rw [Algebra.smul_def, norm_mul, norm_pow]
  calc ‖algebraMap K (PadicAlgCl p) (h.coeff i)‖ * ‖ζ‖ ^ i ≤ C * 1 :=
        mul_le_mul (hc i) (pow_le_one₀ (norm_nonneg _) hζ) (by positivity) hC
    _ = C := mul_one C

theorem exists_poly (K : IntermediateField ℚ_[p] (PadicAlgCl p)) {ζ : (PadicAlgCl p)} (hint : IsIntegral K ζ) {y : (PadicAlgCl p)} (hy : y ∈ IntermediateField.adjoin K {ζ}) :
    ∃ h : K[X], h.natDegree < (minpoly K ζ).natDegree ∧ aeval ζ h = y := by
  have hy' : y ∈ Algebra.adjoin K {ζ} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic]; exact hy
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hy'
  obtain ⟨h₀, rfl⟩ := hy'
  exact ⟨h₀ %ₘ minpoly K ζ, natDegree_modByMonic_lt _ (minpoly.monic hint) (minpoly.ne_one K ζ),
    aeval_modByMonic_eq_self_of_root (minpoly.aeval K ζ)⟩

end ArtinAllFieldsProofs.UnramifiedCyclotomicExtension
