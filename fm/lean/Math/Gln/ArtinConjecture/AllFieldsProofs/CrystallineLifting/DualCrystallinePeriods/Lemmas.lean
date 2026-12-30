import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableBase.Main
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineCharacters.Restriction
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open PadicHodge
open scoped Matrix Polynomial
namespace ArtinAllFieldsProofs.DualCrystallineWeights
variable {p : ℕ} [Fact p.Prime]

theorem map_inv_of {R S : Type} [CommRing R] [CommRing S] {n : ℕ} (f : R →+* S) (W : GL (Fin n) R) :
    W.val.map f * (W⁻¹).val.map f = 1 ∧ (W⁻¹).val.map f * W.val.map f = 1 := by
  constructor <;> rw [← Matrix.map_mul, ← Units.val_mul] <;> simp

theorem frobeniusMatrix_dual {H : Subgroup (Γ p)} {n f : ℕ} {ρ τ : LRep p n} {A : Matrix (Fin n) (Fin n) (Qp p)}
    (e : ∀ g ∈ H, (τ g).val = ((ρ g)⁻¹).valᵀ) (hA : IsUnit A) (h : EichlerShimuraIwahori.HasFrobeniusMatrix H ρ f A) : EichlerShimuraIwahori.HasFrobeniusMatrix H τ f (A⁻¹)ᵀ := by
  obtain ⟨W, h1, h2⟩ := h
  obtain ⟨u, rfl⟩ := hA
  refine ⟨⟨(W⁻¹).valᵀ, W.valᵀ, by rw [← Matrix.transpose_mul, W.mul_inv, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, W.inv_mul, Matrix.transpose_one]⟩, fun g hg => ?_, ?_⟩
  · have a := h1 g hg
    simp only [act, e g hg] at a ⊢
    set α := algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)
    obtain ⟨r1, -⟩ := map_inv_of α (ρ g)
    set t := algClosureTensorMap (p := p) (R := ℤ_[p]) (σB g)
    obtain ⟨t1, -⟩ := map_inv_of t.toRingHom W
    rw [Matrix.transpose_map, Matrix.transpose_map, ← Matrix.transpose_mul]
    refine congrArg Matrix.transpose ?_
    refine (left_inv_eq_right_inv (a := W.val) W.inv_mul ?_).symm
    conv_lhs => rw [← a]
    calc _ = (ρ g).val.map α * (W.val.map t * (W⁻¹).val.map t) * ((ρ g)⁻¹).val.map α := by simp only [mul_assoc]
      _ = 1 := by rw [show W.val.map t * (W⁻¹).val.map t = 1 from t1, mul_one, r1]
  · change ((W⁻¹).valᵀ).map _ = (W⁻¹).valᵀ * _
    rw [← AlgHom.coe_pow] at h2 ⊢
    set φ := (coeffTensorMap (Qp p) (φB (p := p))) ^ f
    set α := algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)
    obtain ⟨t1, -⟩ := map_inv_of (RingHomClass.toRingHom φ) W
    obtain ⟨-, u2⟩ := map_inv_of α u
    rw [← Matrix.coe_units_inv, Matrix.transpose_map, Matrix.transpose_map, ← Matrix.transpose_mul]
    refine congrArg Matrix.transpose ?_
    refine (left_inv_eq_right_inv (a := W.val.map φ) ?_ t1).symm
    rw [h2]
    calc _ = (u⁻¹).val.map α * ((W⁻¹).val * W.val) * u.val.map α := by simp only [mul_assoc]
      _ = 1 := by rw [W.inv_mul, mul_one, u2]

theorem charpoly_inv_transpose {n : ℕ} {K : Type} [Field K] {A : Matrix (Fin n) (Fin n) K} {a : Fin n → K}
    (hA : A.charpoly = ∏ l, (Polynomial.X - Polynomial.C (a l))) (ha : ∀ l, a l ≠ 0) (hi : Function.Injective a) :
    IsUnit A ∧ ((A⁻¹)ᵀ).charpoly = ∏ l, (Polynomial.X - Polynomial.C (a l)⁻¹) := by
  classical
  have hu : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_eq_sign_charpoly_coeff, hA,
      Polynomial.coeff_zero_eq_eval_zero]
    simp [Polynomial.eval_prod, Finset.prod_ne_zero_iff, ha]
  refine ⟨hu, ?_⟩
  rw [Matrix.charpoly_transpose]
  obtain ⟨u, rfl⟩ := hu
  rw [← Matrix.coe_units_inv]
  have root : ∀ l, (u⁻¹).val.charpoly.IsRoot (a l)⁻¹ := fun l => by
    have : (a l) ∈ spectrum K u.val := by
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hA]
      simp [Polynomial.eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]
    rw [← Matrix.mem_spectrum_iff_isRoot_charpoly]
    have := (spectrum.inv_mem_iff (r := Units.mk0 _ (ha l)) (a := u)).1 this
    simpa using this
  have hinj : Function.Injective fun l => (a l)⁻¹ := inv_injective.comp hi
  have dvd : (∏ l, (Polynomial.X - Polynomial.C (a l)⁻¹)) ∣ (u⁻¹).val.charpoly :=
    Finset.prod_dvd_of_coprime ((Polynomial.pairwise_coprime_X_sub_C hinj).set_pairwise _)
      fun l _ => Polynomial.dvd_iff_isRoot.2 (root l)
  refine (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (Polynomial.monic_prod_of_monic _ _ fun l _ => Polynomial.monic_X_sub_C _) (Matrix.charpoly_monic _) dvd
    (le_of_eq ?_))
  rw [Matrix.charpoly_natDegree_eq_dim, Polynomial.natDegree_prod _ _ fun l _ => Polynomial.X_sub_C_ne_zero _]
  simp

theorem hasPer_reindex {A : Type} [CommRing A] [Algebra ℤ_[p] A] {ι κ : Type} [Fintype ι] [Fintype κ] {E : PadicCoeffField p}
    [FiniteDimensional ℚ_[p] E] {H : Subgroup (Γ p)} {V : Γ p → Matrix ι ι A} {W : Γ p → Matrix κ κ A}
    {o : OE E →ₐ[ℤ_[p]] A} {g : ℕ} {k : Sg E → ℕ} (e : ι ≃ κ) (h : ∀ s ∈ H, ∀ i j, V s i j = W s (e i) (e j))
    (hW : PeriodModule.HasPer H W o g k) : PeriodModule.HasPer H V o g k := by
  obtain ⟨x, ⟨h1, h2, h3⟩, hx⟩ := hW
  refine ⟨fun i => x (e i), ⟨fun i => h1 (e i), fun s hs => ?_, fun σ i => h3 σ (e i)⟩,
    fun h0 => hx (funext fun j => by simpa using congrFun h0 (e.symm j))⟩
  funext i
  refine Eq.trans ?_ (congrFun (h2 s hs) (e i))
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, h s hs]
  exact e.sum_comp (fun j => BreuilKisin.aB A (W s (e i) j) * BreuilKisin.gB A s (x j))

theorem map_eq_zero_of_idem {n : ℕ} {M : Matrix (Fin n) (Fin n) (Qp p)} (hs : ∀ i j, ‖M i j‖ < 1)
    (he : M * M = M ∨ M * M = -M) : M = 0 := by
  by_contra h0
  obtain ⟨i₀, j₀, hne⟩ : ∃ i j, M i j ≠ 0 := by
    by_contra h; push Not at h; exact h0 (Matrix.ext h)
  haveI : Nonempty (Fin n × Fin n) := ⟨(i₀, j₀)⟩
  obtain ⟨⟨i, k⟩, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun q : Fin n × Fin n => ‖M q.1 q.2‖)
    Finset.univ_nonempty
  have pos : 0 < ‖M i k‖ := lt_of_lt_of_le (norm_pos_iff.2 hne) (hmax (i₀, j₀) (Finset.mem_univ _))
  have e : ‖(M * M) i k‖ = ‖M i k‖ := by rcases he with he | he <;> rw [he] <;> simp
  rw [Matrix.mul_apply] at e
  haveI : Nonempty (Fin n) := ⟨i⟩
  obtain ⟨j, -, hj⟩ := IsUltrametricDist.exists_norm_finsetSum_le Finset.univ fun j => M i j * M j k
  rw [e, norm_mul] at hj
  have h2 : ‖M i j‖ * ‖M j k‖ ≤ ‖M i j‖ * ‖M i k‖ :=
    mul_le_mul_of_nonneg_left (hmax (j, k) (Finset.mem_univ _)) (norm_nonneg _)
  nlinarith [hs i j, norm_nonneg (M i j)]

theorem eventually_congruent_one_of_continuous {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {n : ℕ} {F : H → Matrix (Fin n) (Fin n) (Qp p)}
    (hc : Continuous F) (h1 : F 1 = 1) (k : ℕ) :
    ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧
      ∀ g ∈ U, ∀ hg : g ∈ H, ∀ a b, ‖(F ⟨g, hg⟩ - 1) a b‖ ≤ ‖(p : Qp p)‖ ^ k := by
  have pos : (0 : ℝ) < ‖(p : Qp p)‖ ^ k := pow_pos (norm_pos_iff.2 G.natCast_p_ne_zero_algClosure) k
  have hev : ∀ᶠ s in nhds (1 : H), ∀ a b, ‖(F s - 1) a b‖ ≤ ‖(p : Qp p)‖ ^ k := by
    rw [Filter.eventually_all]; intro a
    rw [Filter.eventually_all]; intro b
    have hab : Continuous fun s => F s a b := hc.matrix_elem a b
    filter_upwards [hab.continuousAt.preimage_mem_nhds (Metric.closedBall_mem_nhds (F 1 a b) pos)] with s hs
    simpa [dist_eq_norm, h1] using hs
  rw [nhds_induced, Filter.eventually_comap] at hev
  obtain ⟨K, hK, hsub⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 hev
  exact ⟨K.fixingSubgroup, K.fixingSubgroup_isOpen, fun g hg hgH => hsub hg ⟨g, hgH⟩ rfl⟩

theorem natCast_norm_lt : ‖(p : Qp p)‖ < 1 := by
  have : ‖(algebraMap ℚ_[p] (Qp p)) (p : ℚ_[p])‖ = ‖(p : ℚ_[p])‖ := norm_algebraMap' _ _
  rw [map_natCast] at this
  rw [this, Padic.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

theorem zpow_norm_inj {a b : ℤ} (h : ‖(p : Qp p) ^ a‖ = ‖(p : Qp p) ^ b‖) : a = b := by
  rw [norm_zpow, norm_zpow] at h
  exact zpow_right_injective₀ (norm_pos_iff.2 G.natCast_p_ne_zero_algClosure) natCast_norm_lt.ne h

theorem dbs_comp_sort_monotone {n : ℕ} {ρ : LRep p n} {δ : Γ p} {w : Fin n → ℤ} (h : PhiModuleTheory.T.DBs ρ δ w) :
    Monotone (w ∘ Tuple.sort w) ∧ PhiModuleTheory.T.DBs ρ δ (w ∘ Tuple.sort w) :=
  ⟨Tuple.monotone_sort w, PeriodModule.WeightCountPermutation.deRhamBasis_comp_equiv (Tuple.sort w) h⟩

theorem partialWeightSum_one {n : ℕ} (w : Fin (n + 1) → ℤ) : PeriodModule.partialWeightSum w 1 = w 0 := by
  unfold PeriodModule.partialWeightSum
  rw [Finset.sum_eq_single 0]
  · simp
  · intro l _ hl
    rw [if_neg]; intro h; exact hl (Fin.ext (by simp only [Fin.val_zero]; omega))
  · simp

end ArtinAllFieldsProofs.DualCrystallineWeights
