import Gln.ArtinConjecture.GaloisFields.LFunctions.InducedFunctionalEquation.MeromorphicContinuation
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField ArtinGalois.Par Filter Finset
open LocalCorrespondence (lf WD)
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InductionFunctionalEquation

theorem geom_bd (z : ℂ) (hz : ‖z‖ ≤ 1) (h1 : z ≠ 1) (N : ℕ) : ‖∑ m ∈ range N, z ^ (m + 1)‖ ≤ 2 / ‖z - 1‖ := by
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.2 h1
  have e : ∑ m ∈ range N, z ^ (m + 1) = z * ((z ^ N - 1) / (z - 1)) := by
    rw [← geom_sum_eq h1, Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
  rw [e, norm_mul, norm_div]
  have hzN : ‖z ^ N - 1‖ ≤ 2 := by
    calc ‖z ^ N - 1‖ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by rw [norm_pow, norm_one]; gcongr; exact pow_le_one₀ (norm_nonneg _) hz
      _ = 2 := by norm_num
  have hp : 0 < ‖z - 1‖ := norm_pos_iff.2 hz1
  calc ‖z‖ * (‖z ^ N - 1‖ / ‖z - 1‖) ≤ 1 * (2 / ‖z - 1‖) := by
        gcongr
    _ = 2 / ‖z - 1‖ := one_mul _

theorem geom_r_bd {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (N : ℕ) : ∑ m ∈ range N, r ^ (m + 1) ≤ 1 / (1 - r) := by
  have h1 : ∑ m ∈ range N, r ^ (m + 1) ≤ ∑ m ∈ range (N + 1), r ^ m := by
    rw [Finset.sum_range_succ']; simp
  refine h1.trans ?_
  rw [geom_sum_eq hr1.ne, show (r ^ (N + 1) - 1) / (r - 1) = (1 - r ^ (N + 1)) / (1 - r) by
    rw [← neg_sub, ← neg_sub 1 r, neg_div_neg_eq]]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr (N + 1)]) (by linarith)

theorem eig_bound {T : Finset ℂ} (d : ℂ → ℕ) (hd : ∀ μ ∈ T, 1 ≤ d μ) {C R : ℝ} (hR : 0 < R)
    (h : ∀ m : ℕ, 1 ≤ m → ‖∑ μ ∈ T, (d μ : ℂ) * μ ^ m‖ ≤ C * R ^ m) : ∀ μ ∈ T, ‖μ‖ ≤ R := by
  by_contra hc
  push Not at hc
  obtain ⟨μ0, hμ0, hR0⟩ := hc
  obtain ⟨μ1, hμ1, hmax⟩ := Finset.exists_max_image T (fun μ => ‖μ‖) ⟨μ0, hμ0⟩
  set M := ‖μ1‖ with hM
  have hMR : R < M := hR0.trans_le (hmax μ0 hμ0)
  have hM0 : 0 < M := hR.trans hMR
  have hμ1ne : μ1 ≠ 0 := norm_pos_iff.1 hM0
  set c : ℂ := starRingEnd ℂ μ1 / (M : ℂ) ^ 2 with hc
  have hcn : ‖c‖ = 1 / M := by
    rw [hc, norm_div, Complex.norm_conj, norm_pow, Complex.norm_real, Real.norm_of_nonneg hM0.le, ← hM]
    field_simp
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM0.ne'
  have hz1 : μ1 * c = 1 := by
    rw [hc, mul_div_assoc', Complex.mul_conj, Complex.normSq_eq_norm_sq, ← hM]; push_cast
    field_simp
  have hzn : ∀ μ ∈ T, ‖μ * c‖ ≤ 1 := fun μ hμ => by
    rw [norm_mul, hcn, mul_one_div]; exact (div_le_one hM0).2 (hmax μ hμ)
  have hzne : ∀ μ ∈ T, μ ≠ μ1 → μ * c ≠ 1 := fun μ _ hne he => by
    apply hne
    have hc0 : c ≠ 0 := fun h0 => by rw [h0, mul_zero] at hz1; exact zero_ne_one hz1
    exact mul_right_cancel₀ hc0 (he.trans hz1.symm)
  set r := R / M with hr
  have hr0 : 0 ≤ r := div_nonneg hR.le hM0.le
  have hr1 : r < 1 := (div_lt_one hM0).2 hMR
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (h 1 le_rfl)
    exact nonneg_of_mul_nonneg_left this (by positivity)
  have ha : ∀ m : ℕ, ‖∑ μ ∈ T, (d μ : ℂ) * (μ * c) ^ (m + 1)‖ ≤ C * r ^ (m + 1) := fun m => by
    have e : ∑ μ ∈ T, (d μ : ℂ) * (μ * c) ^ (m + 1) = (∑ μ ∈ T, (d μ : ℂ) * μ ^ (m + 1)) * c ^ (m + 1) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun μ _ => by ring
    rw [e, norm_mul, norm_pow, hcn, hr]
    calc ‖∑ μ ∈ T, (d μ : ℂ) * μ ^ (m + 1)‖ * (1 / M) ^ (m + 1) ≤ C * R ^ (m + 1) * (1 / M) ^ (m + 1) := by
          gcongr; exact h _ (by omega)
      _ = C * (R / M) ^ (m + 1) := by rw [div_pow, div_pow, one_pow]; ring
  set K := ∑ μ ∈ T.erase μ1, (d μ : ℝ) * (2 / ‖μ * c - 1‖)
  obtain ⟨N, hN⟩ := exists_nat_gt (C / (1 - r) + K)
  have hsum : ∑ k ∈ range N, ∑ μ ∈ T, (d μ : ℂ) * (μ * c) ^ (k + 1) =
      (d μ1 : ℂ) * N + ∑ μ ∈ T.erase μ1, (d μ : ℂ) * ∑ k ∈ range N, (μ * c) ^ (k + 1) := by
    rw [Finset.sum_comm, ← Finset.add_sum_erase T _ hμ1]
    congr 1
    · simp [hz1]; ring
    · exact Finset.sum_congr rfl fun μ _ => by rw [Finset.mul_sum]
  have hb1 : ‖∑ k ∈ range N, ∑ μ ∈ T, (d μ : ℂ) * (μ * c) ^ (k + 1)‖ ≤ C / (1 - r) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k ∈ range N, ‖∑ μ ∈ T, (d μ : ℂ) * (μ * c) ^ (k + 1)‖ ≤ ∑ k ∈ range N, C * r ^ (k + 1) :=
          Finset.sum_le_sum fun k _ => ha k
      _ = C * ∑ k ∈ range N, r ^ (k + 1) := by rw [Finset.mul_sum]
      _ ≤ C * (1 / (1 - r)) := by gcongr; exact geom_r_bd hr0 hr1 N
      _ = C / (1 - r) := by ring
  have hb2 : ‖∑ μ ∈ T.erase μ1, (d μ : ℂ) * ∑ k ∈ range N, (μ * c) ^ (k + 1)‖ ≤ K := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ hμ => ?_)
    rw [norm_mul, Complex.norm_natCast]
    gcongr
    exact geom_bd _ (hzn μ (Finset.mem_of_mem_erase hμ)) (hzne μ (Finset.mem_of_mem_erase hμ)
      (Finset.ne_of_mem_erase hμ)) N
  rw [hsum] at hb1
  have h3 : ‖(d μ1 : ℂ) * N‖ ≤ C / (1 - r) + K := by
    have := norm_sub_le ((d μ1 : ℂ) * N + ∑ μ ∈ T.erase μ1, (d μ : ℂ) * ∑ k ∈ range N, (μ * c) ^ (k + 1))
      (∑ μ ∈ T.erase μ1, (d μ : ℂ) * ∑ k ∈ range N, (μ * c) ^ (k + 1))
    rw [add_sub_cancel_right] at this
    linarith
  rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast] at h3
  have h4 : (1 : ℝ) ≤ d μ1 := by exact_mod_cast hd μ1 hμ1
  have h5 : (N : ℝ) ≤ d μ1 * N := le_mul_of_one_le_left (Nat.cast_nonneg _) h4
  linarith

theorem mulVecLin_pow {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) :
    (M.mulVecLin : Module.End ℂ (Fin n → ℂ)) ^ m = (M ^ m).mulVecLin := by
  induction m with
  | zero => ext; simp
  | succ k ih => rw [pow_succ, ih, pow_succ, Matrix.mulVecLin_mul]; rfl

theorem trace_pow_eq_sum_roots_of_isSemisimple {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (hM : Module.End.IsSemisimple M.mulVecLin) (m : ℕ) :
    (M ^ m).trace = (M.charpoly.roots.map (· ^ m)).sum := by
  set f : Module.End ℂ (Fin n → ℂ) := M.mulVecLin with hf
  have hind := Module.End.eigenspaces_iSupIndep f
  have hds := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind hM.iSup_eigenspace_eq_top
  have hfin : {μ | f.eigenspace μ ≠ ⊥}.Finite := WellFoundedGT.finite_ne_bot_of_iSupIndep hind
  have hpow : ∀ μ (v : Fin n → ℂ), v ∈ f.eigenspace μ → (f ^ m) v = μ ^ m • v := fun μ v hv => by
    rw [Module.End.mem_eigenspace_iff] at hv
    induction m with
    | zero => simp
    | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hv, smul_smul, pow_succ]
  have hmaps : ∀ μ, Set.MapsTo (f ^ m) (f.eigenspace μ) (f.eigenspace μ) := fun μ v hv => by
    rw [SetLike.mem_coe, hpow μ v hv]; exact Submodule.smul_mem _ _ hv
  have htr := LinearMap.trace_eq_sum_trace_restrict' hds hfin hmaps
  have hres : ∀ μ, LinearMap.trace ℂ _ ((f ^ m).restrict (hmaps μ)) =
      μ ^ m * Module.finrank ℂ (f.eigenspace μ) := fun μ => by
    have : (f ^ m).restrict (hmaps μ) = μ ^ m • LinearMap.id := LinearMap.ext fun v => Subtype.ext (by
      show (f ^ m) v = _
      rw [hpow μ v v.2]; rfl)
    rw [this, map_smul, LinearMap.trace_id, smul_eq_mul]
  have hlhs : (M ^ m).trace = LinearMap.trace ℂ _ (f ^ m) := by
    rw [hf, mulVecLin_pow, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin n)), LinearMap.toMatrix_eq_toMatrix',
      ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin']
  have hcp : f.charpoly = M.charpoly := Matrix.charpoly_toLin' M
  have hset : hfin.toFinset = M.charpoly.roots.toFinset := by
    ext μ
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Multiset.mem_toFinset, Polynomial.mem_roots (Matrix.charpoly_monic M).ne_zero,
      ← hcp, ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
    rfl
  have hcount : ∀ μ, M.charpoly.roots.count μ = Module.finrank ℂ (f.eigenspace μ) := fun μ => by
    rw [Polynomial.count_roots, ← hcp, ← LinearMap.finrank_maxGenEigenspace_eq,
      hM.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace]
  rw [hlhs, htr, hset, Finset.sum_multiset_map_count]
  exact Finset.sum_congr rfl fun μ _ => by rw [hres, hcount, nsmul_eq_mul, mul_comm]

theorem det_one_sub {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (t : ℂ) :
    (1 - t • M).det = (M.charpoly.roots.map fun l => 1 - t * l).prod := by
  by_cases ht : t = 0
  · subst ht; simp
  have hs := IsAlgClosed.splits M.charpoly
  have hcard : Multiset.card M.charpoly.roots = n := by
    rw [Polynomial.splits_iff_card_roots.1 hs, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hsc : Matrix.scalar (Fin n) t⁻¹ = t⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]
  have h1 : (1 : Matrix (Fin n) (Fin n) ℂ) - t • M = t • (Matrix.scalar (Fin n) t⁻¹ - M) := by
    rw [hsc, smul_sub, smul_smul, mul_inv_cancel₀ ht, one_smul]
  have htn : t ^ n = (M.charpoly.roots.map fun _ => t).prod := by
    rw [Multiset.map_const', Multiset.prod_replicate, hcard]
  rw [h1, Matrix.det_smul, ← Matrix.eval_charpoly, hs.eval_eq_prod_roots_of_monic (Matrix.charpoly_monic M),
    Fintype.card_fin, htn, ← Multiset.prod_map_mul]
  congr 1
  refine Multiset.map_congr rfl fun l _ => ?_
  field_simp

theorem roots_bd {x : LocalCorrespondence.LF} {n : ℕ} (V : WD x n) (Φ : x.W) {C R : ℝ} (hR : 0 < R)
    (h : ∀ m : ℕ, 1 ≤ m → ‖V.tr (Φ ^ m)‖ ≤ C * R ^ m) : ∀ l ∈ (V.ρ Φ).charpoly.roots, ‖l‖ ≤ R := by
  set S := (V.ρ Φ).charpoly.roots
  have key := eig_bound (T := S.toFinset) (fun μ => S.count μ)
    (fun μ hμ => Multiset.count_pos.2 (Multiset.mem_toFinset.1 hμ)) hR (C := C) (fun m hm => by
      have e : ∑ μ ∈ S.toFinset, ((S.count μ : ℕ) : ℂ) * μ ^ m = V.tr (Φ ^ m) := by
        rw [LocalCorrespondence.WD.tr, map_pow, trace_pow_eq_sum_roots_of_isSemisimple _ (V.ss Φ), Finset.sum_multiset_map_count]
        exact Finset.sum_congr rfl fun μ _ => by rw [nsmul_eq_mul]
      rw [e]; exact h m hm)
  exact fun l hl => key l (Multiset.mem_toFinset.2 hl)

theorem prod_bd_aux (S : Multiset ℂ) (t : ℂ) (R : ℝ) (hR : 0 ≤ R) (hS : ∀ l ∈ S, ‖l‖ ≤ R) (hδ : ‖t‖ * R ≤ 1 / 2) :
    ‖(S.map fun l => 1 - t * l).prod - 1‖ ≤ 3 ^ Multiset.card S * (‖t‖ * R) ∧
      (1 / 2 : ℝ) ^ Multiset.card S ≤ ‖(S.map fun l => 1 - t * l).prod‖ := by
  induction S using Multiset.induction_on with
  | empty => simp; positivity
  | cons a S ih =>
    obtain ⟨h1, h2⟩ := ih fun l hl => hS l (Multiset.mem_cons_of_mem hl)
    have ha : ‖t * a‖ ≤ ‖t‖ * R := by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hS a (Multiset.mem_cons_self a S)) (norm_nonneg _)
    have hR0 : 0 ≤ ‖t‖ * R := (norm_nonneg _).trans ha
    set P := (S.map fun l => 1 - t * l).prod
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ]
    constructor
    · have e : (1 - t * a) * P - 1 = (1 - t * a) * (P - 1) - t * a := by ring
      rw [e]
      have hn1 : ‖1 - t * a‖ ≤ 2 := by
        calc ‖1 - t * a‖ ≤ ‖(1 : ℂ)‖ + ‖t * a‖ := norm_sub_le _ _
          _ ≤ 1 + 1 / 2 := by rw [norm_one]; linarith
          _ ≤ 2 := by norm_num
      calc ‖(1 - t * a) * (P - 1) - t * a‖ ≤ ‖1 - t * a‖ * ‖P - 1‖ + ‖t * a‖ := by
            rw [← norm_mul]; exact norm_sub_le _ _
        _ ≤ 2 * (3 ^ Multiset.card S * (‖t‖ * R)) + ‖t‖ * R := by gcongr
        _ ≤ 3 ^ Multiset.card S * 3 * (‖t‖ * R) := by
            have : (1 : ℝ) ≤ 3 ^ Multiset.card S := one_le_pow₀ (by norm_num)
            nlinarith
    · rw [norm_mul]
      have hn2 : 1 / 2 ≤ ‖1 - t * a‖ := by
        have := norm_sub_norm_le (1 : ℂ) (t * a)
        rw [norm_one] at this
        linarith
      calc (1 / 2 : ℝ) ^ Multiset.card S * (1 / 2) ≤ ‖P‖ * ‖1 - t * a‖ := by
            gcongr
        _ = ‖1 - t * a‖ * ‖P‖ := mul_comm _ _

theorem prod_bd (S : Multiset ℂ) (t : ℂ) (R : ℝ) (hR : 0 ≤ R) (hS : ∀ l ∈ S, ‖l‖ ≤ R) (hδ : ‖t‖ * R ≤ 1 / 2) :
    ‖((S.map fun l => 1 - t * l).prod)⁻¹ - 1‖ ≤ 6 ^ Multiset.card S * (‖t‖ * R) := by
  obtain ⟨h1, h2⟩ := prod_bd_aux S t R hR hS hδ
  set P := (S.map fun l => 1 - t * l).prod
  have hp : 0 < ‖P‖ := lt_of_lt_of_le (by positivity) h2
  have hP0 : P ≠ 0 := norm_pos_iff.1 hp
  have e : P⁻¹ - 1 = (1 - P) / P := by field_simp
  rw [e, norm_div, norm_sub_rev, div_le_iff₀ hp]
  have h6 : (6 : ℝ) ^ Multiset.card S = 3 ^ Multiset.card S * 2 ^ Multiset.card S := by
    rw [← mul_pow]; norm_num
  have hR0 : 0 ≤ ‖t‖ * R := by positivity
  have h22 : (2 : ℝ) ^ Multiset.card S * (1 / 2) ^ Multiset.card S = 1 := by
    rw [← mul_pow]; norm_num
  calc ‖P - 1‖ ≤ 3 ^ Multiset.card S * (‖t‖ * R) := h1
    _ = 3 ^ Multiset.card S * (‖t‖ * R) * (2 ^ Multiset.card S * (1 / 2) ^ Multiset.card S) := by rw [h22, mul_one]
    _ ≤ 3 ^ Multiset.card S * (‖t‖ * R) * (2 ^ Multiset.card S * ‖P‖) := by gcongr
    _ = 6 ^ Multiset.card S * (‖t‖ * R) * ‖P‖ := by rw [h6]; ring

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem regroup (hW : ArtinGalois.EL.WDc) {φ' : Fam K} {φ : Fam F} (h : Ind φ' φ) {Φ : ∀ v : RamanujanSelberg.Pl F, (lf v).W}
    {Φ' : ∀ w : RamanujanSelberg.Pl K, (lf w).W} (hΦ : IsGeometricFrobeniusFamily Φ) (hΦ' : IsGeometricFrobeniusFamily Φ') {S : Finset (RamanujanSelberg.Pl F)} (s y : ℂ)
    (hy : HasProd (fun w : {w // w ∉ PlacesAboveFinset (K := K) S} => ((φ'.fin w.1).WeilDeligneLFactorInv (Φ' w.1) s)⁻¹) y) :
    HasProd (fun v : {v // v ∉ S} => ((φ.fin v.1).WeilDeligneLFactorInv (Φ v.1) s)⁻¹) y := by
  let p : {w : RamanujanSelberg.Pl K // w ∉ PlacesAboveFinset S} → {v : RamanujanSelberg.Pl F // v ∉ S} :=
    fun w => ⟨w.1.under (𝓞 F), fun h' => w.2 (mem_placesAboveFinset.2 h')⟩
  have H := (Equiv.hasProd_iff (Equiv.sigmaFiberEquiv p)).2 hy
  refine H.sigma fun v => ?_
  rw [inverse_lFactor_induced_eq_prod hW h hΦ hΦ' v.1 s, ← Finset.prod_inv_distrib]
  let e : {w // p w = v} ≃ {w : RamanujanSelberg.Pl K // w ∈ fib v.1} :=
    { toFun := fun c => ⟨c.1.1, mem_fib.2 (congrArg Subtype.val c.2)⟩
      invFun := fun w => ⟨⟨w.1, fun h' => v.2 (by rw [← mem_fib.1 w.2]; exact mem_placesAboveFinset.1 h')⟩,
        Subtype.ext (mem_fib.1 w.2)⟩
      left_inv := fun c => rfl
      right_inv := fun w => rfl }
  exact (e.hasProd_iff (f := fun w : {w : RamanujanSelberg.Pl K // w ∈ fib v.1} => ((φ'.fin w.1).WeilDeligneLFactorInv (Φ' w.1) s)⁻¹)).2
    (Finset.hasProd (fib v.1) fun w => ((φ'.fin w).WeilDeligneLFactorInv (Φ' w) s)⁻¹)

theorem deg_pow {x : LocalCorrespondence.LF} (g : x.W) (m : ℕ) : LocalCorrespondence.LF.deg (g ^ m) = m * LocalCorrespondence.LF.deg g := by
  simp [LocalCorrespondence.LF.deg]

theorem euler_summable {φ' : Fam K} (hp : Poly φ') {Φ' : ∀ w : RamanujanSelberg.Pl K, (lf w).W} (hΦ' : IsGeometricFrobeniusFamily Φ') :
    ∃ x₁ : ℝ, ∀ s : ℂ, x₁ < s.re → Summable fun w : RamanujanSelberg.Pl K => ((φ'.fin w).WeilDeligneLFactorInv (Φ' w) s)⁻¹ - 1 := by
  obtain ⟨B, hB⟩ := hp
  set B' := max B 0 with hB'
  refine ⟨B' + 2, fun s hs => ?_⟩
  have hsum : Summable fun w : RamanujanSelberg.Pl K => (6 : ℝ) ^ φ'.n * SymplecticTransfer.qv w ^ (-(s.re - B')) :=
    (SymplecticTransfer.summable_residueCard_rpow_neg₂ (F := K) (by linarith)).mul_left _
  refine Summable.of_norm_bounded_eventually hsum ?_
  filter_upwards [hB, φ'.unr] with w hw hu
  have hq1 : (1 : ℝ) < (lf w).q := ArtinGaloisProofs.DegreeOneTowerBaseChange.q_gt (lf w)
  have hq0 : (0 : ℝ) < (lf w).q := zero_lt_one.trans hq1
  set R : ℝ := ((lf w).q : ℝ) ^ B' with hR
  have hR0 : 0 < R := Real.rpow_pos_of_pos hq0 _
  have htr : ∀ m : ℕ, 1 ≤ m → ‖(φ'.fin w).tr (Φ' w ^ m)‖ ≤ (φ'.n : ℝ) * R ^ m := fun m _ => by
    refine (hw (Φ' w ^ m)).trans ?_
    rw [deg_pow, hΦ' w]
    have e1 : |((m * (-1 : ℤ) : ℤ) : ℝ)| = m := by push_cast; simp
    rw [e1, hR, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1.le
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg m))) (Nat.cast_nonneg _)
  have hroots := roots_bd (φ'.fin w) (Φ' w) hR0 htr
  have hcard : Multiset.card ((φ'.fin w).ρ (Φ' w)).charpoly.roots = φ'.n := by
    rw [Polynomial.splits_iff_card_roots.1 (IsAlgClosed.splits _), Matrix.charpoly_natDegree_eq_dim,
      Fintype.card_fin]
  have hnorm : ‖((lf w).q : ℂ) ^ (-s)‖ = ((lf w).q : ℝ) ^ (-s.re) := by
    rw [Complex.norm_natCast_cpow_of_pos (by exact_mod_cast hq0)]; simp
  have hδ' : ‖((lf w).q : ℂ) ^ (-s)‖ * R = ((lf w).q : ℝ) ^ (-(s.re - B')) := by
    rw [hnorm, hR, ← Real.rpow_add hq0]; congr 1; ring
  have hδ : ‖((lf w).q : ℂ) ^ (-s)‖ * R ≤ 1 / 2 := by
    rw [hδ']
    calc ((lf w).q : ℝ) ^ (-(s.re - B')) ≤ ((lf w).q : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hq1.le (by linarith)
      _ ≤ 1 / 2 := by
          rw [Real.rpow_neg_one]
          have : (2 : ℝ) ≤ (lf w).q := by exact_mod_cast (show 2 ≤ (lf w).q by exact_mod_cast hq1)
          rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) this
  rw [ArtinGaloisProofs.FunctionalEquationGammaDivision.inverse_lFactor_unramified_eq_det _ hu, det_one_sub]
  refine (prod_bd _ _ R hR0.le hroots hδ).trans (le_of_eq ?_)
  rw [hcard, hδ']
  rfl

theorem isLS_above_of_isLS_induced (hW : ArtinGalois.EL.WDc) {φ' : Fam K} {φ : Fam F} (h : Ind φ' φ) (hp : Poly φ') {Φ : ∀ v : RamanujanSelberg.Pl F, (lf v).W}
    {Φ' : ∀ w : RamanujanSelberg.Pl K, (lf w).W} (hΦ : IsGeometricFrobeniusFamily Φ) (hΦ' : IsGeometricFrobeniusFamily Φ') {S : Finset (RamanujanSelberg.Pl F)} {Λ : ℂ → ℂ}
    (hL : IsPartialLFunction₃ Φ S φ Λ) : IsPartialLFunction₃ Φ' (PlacesAboveFinset S) φ' Λ := by
  obtain ⟨x₀, hx⟩ := hL
  obtain ⟨x₁, hx₁⟩ := euler_summable hp hΦ'
  refine ⟨max x₀ x₁, fun s hs => ⟨?_, (hx s (lt_of_le_of_lt (le_max_left _ _) hs)).2⟩⟩
  have hsm := (hx₁ s (lt_of_le_of_lt (le_max_right _ _) hs)).subtype {w | w ∉ PlacesAboveFinset (K := K) S}
  have hm : Multipliable fun w : {w // w ∉ PlacesAboveFinset (K := K) S} => ((φ'.fin w.1).WeilDeligneLFactorInv (Φ' w.1) s)⁻¹ := by
    have hsm' : Summable fun w : {w // w ∉ PlacesAboveFinset (K := K) S} => ((φ'.fin w.1).WeilDeligneLFactorInv (Φ' w.1) s)⁻¹ - 1 := hsm
    have := Complex.multipliable_one_add_of_summable hsm'
    simpa using this
  obtain ⟨y, hy⟩ := hm
  have hF := regroup hW h hΦ hΦ' s y hy
  have e := hF.unique (hx s (lt_of_le_of_lt (le_max_left _ _) hs)).1
  rw [← e]; exact hy

end ArtinGaloisProofs.InductionFunctionalEquation
