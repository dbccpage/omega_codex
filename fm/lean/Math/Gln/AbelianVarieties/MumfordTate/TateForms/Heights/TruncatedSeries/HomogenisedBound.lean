import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.TruncatedSeries.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TorsionTower.ValueHomomorphism
import Gln.AbelianVarieties.MumfordTate.TateForms.FormalGeometry.SeriesSummation.Basic
open MvPolynomial NumberField Filter
noncomputable section
namespace MumfordTateTateForms.LU.S
open MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw

section lmUs08Tail
variable {R : Type} [CommRing R] {n : ℕ}

lemma mvPolynomial_C_add_X_pow_eq_sum (u : R) (i : Fin n) (k : ℕ) :
    (C u + X i : MvPolynomial (Fin n) R) ^ k =
      ∑ m ∈ Finset.range (k + 1), C (u ^ (k - m) * (k.choose m : R)) * X i ^ m := by
  rw [add_comm, add_pow]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [map_mul, map_pow, map_natCast]
  ring

lemma coeff_prod_C_add_X_pow (u : Fin n → R) (δ β : Fin n →₀ ℕ) :
    (∏ i, (C (u i) + X i : MvPolynomial (Fin n) R) ^ δ i).coeff β =
      ∏ i, (u i ^ (δ i - β i) * ((δ i).choose (β i) : R)) := by
  classical
  simp_rw [mvPolynomial_C_add_X_pow_eq_sum]
  rw [Finset.prod_univ_sum, coeff_sum]
  have key : ∀ κ : Fin n → ℕ, (∏ i, C (u i ^ (δ i - κ i) * ((δ i).choose (κ i) : R)) * X i ^ κ i).coeff β =
      if (⇑β = κ) then ∏ i, (u i ^ (δ i - κ i) * ((δ i).choose (κ i) : R)) else 0 := by
    intro κ
    rw [Finset.prod_mul_distrib, ← map_prod, coeff_C_mul, coeff_prod_X_pow]
    have e : (β = Finsupp.indicator Finset.univ fun i _ => κ i) ↔ ⇑β = κ := by
      constructor
      · rintro rfl; funext i; simp
      · intro h; ext i; simp [← h]
    by_cases h : ⇑β = κ
    · rw [if_pos (e.2 h), if_pos h, mul_one]
    · rw [if_neg (mt e.1 h), if_neg h, mul_zero]
  rw [Finset.sum_congr rfl fun κ _ => key κ, Finset.sum_ite_eq]
  split_ifs with hm
  · rfl
  · symm
    simp only [Fintype.mem_piFinset, Finset.mem_range, not_forall, not_lt] at hm
    obtain ⟨i, hi⟩ := hm
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]

end lmUs08Tail

lemma ultrametric_norm_tsum_le₂ {α E : Type} [NormedAddCommGroup E] [IsUltrametricDist E] {f : α → E} {ε : ℝ}
    (hε : 0 ≤ ε) (h : ∀ a, ‖f a‖ ≤ ε) : ‖∑' a, f a‖ ≤ ε := by
  by_cases hf : Summable f
  · have hc : IsClosed {x : E | ‖x‖ ≤ ε} := isClosed_le continuous_norm continuous_const
    exact hc.mem_of_tendsto hf.hasSum
      (Eventually.of_forall fun s => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε fun a _ => h a)
  · rw [tsum_eq_zero_of_not_summable hf, norm_zero]; exact hε

lemma norm_natCast_padicComplex_le_one₃ {p : ℕ} [Fact p.Prime] (k : ℕ) : ‖(k : ℂ_[p])‖ ≤ 1 := by
  simpa using IsUltrametricDist.norm_intCast_le_one ℂ_[p] (k : ℤ)

lemma exists_poly_mul_geometric_le_inv_pow (p c : ℕ) (hp : 0 < p) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) : ∃ c' : ℕ, ∀ m R : ℕ,
    c' * (R + 1) ≤ m → ((2 * (m : ℝ) + 2)) ^ c * ρ ^ m ≤ ((p : ℝ) ^ R)⁻¹ := by
  set τ : ℝ := (1 + ρ) / 2 with hτ
  have hτ0 : 0 < τ := by rw [hτ]; linarith
  have hτ1 : τ < 1 := by rw [hτ]; linarith
  have hρτ : ρ < τ := by rw [hτ]; linarith
  have hq0 : 0 ≤ ρ / τ := div_nonneg h0 hτ0.le
  have hq1 : ρ / τ < 1 := (div_lt_one hτ0).2 hρτ
  have ht := (tendsto_pow_const_mul_const_pow_of_abs_lt_one c (r := ρ / τ)
    (by rwa [abs_of_nonneg hq0])).const_mul ((4 : ℝ) ^ c)
  rw [mul_zero] at ht
  obtain ⟨m1, hm1⟩ := eventually_atTop.1 (ht.eventually (ge_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
  have hp' : (0 : ℝ) < (p : ℝ)⁻¹ := by positivity
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hp' hτ1
  refine ⟨m1 + 1 + k, fun m R hm => ?_⟩
  have hm1' : m1 + 1 ≤ m := le_trans (by nlinarith) hm
  have hkm : k * R ≤ m := le_trans (by nlinarith) hm
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have e1 : (2 * (m : ℝ) + 2) ^ c ≤ (4 : ℝ) ^ c * (m : ℝ) ^ c := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) c
  have e2 : ρ ^ m = (ρ / τ) ^ m * τ ^ m := by
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hτ0.ne')]
  have e3 : τ ^ m ≤ ((p : ℝ) ^ R)⁻¹ := by
    calc τ ^ m ≤ τ ^ (k * R) := pow_le_pow_of_le_one hτ0.le hτ1.le hkm
      _ = (τ ^ k) ^ R := pow_mul _ _ _
      _ ≤ ((p : ℝ)⁻¹) ^ R := pow_le_pow_left₀ (by positivity) hk.le R
      _ = ((p : ℝ) ^ R)⁻¹ := inv_pow _ _
  have e4 := hm1 m (by omega)
  have e5 : 0 ≤ (ρ / τ) ^ m := pow_nonneg hq0 m
  rw [e2]
  calc (2 * (m : ℝ) + 2) ^ c * ((ρ / τ) ^ m * τ ^ m)
      ≤ ((4 : ℝ) ^ c * (m : ℝ) ^ c) * ((ρ / τ) ^ m * τ ^ m) :=
        mul_le_mul_of_nonneg_right e1 (mul_nonneg e5 (pow_nonneg hτ0.le m))
    _ = ((4 : ℝ) ^ c * ((m : ℝ) ^ c * (ρ / τ) ^ m)) * τ ^ m := by ring
    _ ≤ 1 * ((p : ℝ) ^ R)⁻¹ := mul_le_mul e4 e3 (pow_nonneg hτ0.le m) zero_le_one
    _ = ((p : ℝ) ^ R)⁻¹ := one_mul _

section lmUs08Ht
variable {K₀ : IntermediateField ℚ ℂ} {n g l k : ℕ} {Φ : Raw K₀ n g}

lemma flatSection_eq_sum_prod_period_mul (hfam : Φ.Fam l) {z} (hz : z ∈ Φ.T) (v : TensorCoordinates₂ g k ℂ) (s) (τ : Fin n → ℂ) :
    fl Φ v s τ = ∑ t, (∏ a, (Φ.per τ * (Φ.per z)⁻¹) (s a) (t a)) * fl Φ v t z := by
  have hu : IsUnit (Φ.per z).det := isUnit_iff_ne_zero.mpr (per_det hfam hz)
  set R := Φ.per τ * (Φ.per z)⁻¹ with hR
  have e : Φ.per τ = R * Φ.per z := by
    rw [hR, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
  simp only [fl, slotwiseTensorAction]
  rw [e]
  simp_rw [Matrix.mul_apply, Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.sum_mul, Finset.mul_sum,
    Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun b _ => by ring

lemma hasPolynomialGrowthCoeff_flatSection_series (hfam : Φ.Fam l) {p : ℕ} [Fact p.Prime] (io : ℂ →+* ℂ_[p]) {z} (hz : z ∈ Φ.T) {C₀ : ℕ}
    (hC : Φ.Slow io C₀ z) (v : TensorCoordinates₂ g k ℂ) (s) : HasPolynomialGrowthCoeff (MvPowerSeries.map io (Φ.ser z (fl Φ v s))) := by
  obtain ⟨Rg, hRg, hRC, -⟩ := exists_subring_hasPolynomialGrowthCoeff ℂ_[p] n
  let ψ : AnalyticFunctionRing hfam →+* MvPowerSeries (Fin n) ℂ_[p] := (MvPowerSeries.map io).comp (serHom hfam ⟨z, hz⟩)
  let A : Subring (AnalyticFunctionRing hfam) := Rg.comap ψ
  have hper : ∀ i j, (fun τ : Φ.T => Φ.per τ i j) ∈ AnalyticFunctionRing hfam := fun i j => isAnalytic_restrict hfam (hfam.an.2.1 i j)
  have hrm : ∀ i j, (fun τ : Φ.T => (Φ.per τ * (Φ.per z)⁻¹) i j) ∈ AnalyticFunctionRing hfam := by
    intro i j
    have e : (fun τ : Φ.T => (Φ.per τ * (Φ.per z)⁻¹) i j) =
        ∑ c, (fun τ : Φ.T => Φ.per τ i c) * cst Φ ((Φ.per z)⁻¹ c j) := by
      funext τ
      simp [Matrix.mul_apply, Finset.sum_apply, constFunction_apply_point]
    rw [e]
    exact sum_mem fun c _ => mul_mem (hper i c) (const_mem_analyticSubring hfam _)
  let r : Fin (g + g) → Fin (g + g) → AnalyticFunctionRing hfam := fun i j => ⟨_, hrm i j⟩
  have hr : ∀ i j, r i j ∈ A := by
    intro i j
    show ψ (r i j) ∈ Rg
    rw [hRg]
    refine ⟨1, C₀, fun d => ?_⟩
    have := hC d i j
    change ‖MvPowerSeries.coeff d (MvPowerSeries.map io
      (Φ.ser z (ext Φ fun τ : Φ.T => (Φ.per τ * (Φ.per z)⁻¹) i j)))‖ ≤ _
    rw [ser_res hfam (fun y => (Φ.per y * (Φ.per z)⁻¹) i j) hz, MvPowerSeries.coeff_map, one_mul]
    exact this
  have hc : ∀ c : ℂ, (⟨cst Φ c, const_mem_analyticSubring hfam c⟩ : AnalyticFunctionRing hfam) ∈ A := by
    intro c
    show ψ _ ∈ Rg
    change MvPowerSeries.map io (Φ.ser z (ext Φ (cst Φ c))) ∈ Rg
    rw [ser_cst hfam c ⟨z, hz⟩, MvPowerSeries.map_C]
    exact hRC _
  let F : AnalyticFunctionRing hfam := ∑ t, (∏ a, r (s a) (t a)) * ⟨cst Φ (fl Φ v t z), const_mem_analyticSubring hfam _⟩
  have hF : F ∈ A := sum_mem fun t _ => mul_mem (prod_mem fun a _ => hr _ _) (hc _)
  have hFv : F.1 = fun τ : Φ.T => fl Φ v s τ := by
    funext τ
    rw [flatSection_eq_sum_prod_period_mul hfam hz v s τ]
    simp [F, r, constFunction_apply_point, Finset.sum_apply, Finset.prod_apply]
  have e2 : ψ F = MvPowerSeries.map io (Φ.ser z (fl Φ v s)) := by
    change MvPowerSeries.map io (Φ.ser z (ext Φ F.1)) = _
    rw [hFv, ser_res hfam _ hz]
  rw [← e2, ← hRg]
  exact hF

lemma exists_norm_coeff_flatSection_series_le_pow (hfam : Φ.Fam l) {p : ℕ} [Fact p.Prime] (io : ℂ →+* ℂ_[p]) {z} (hz : z ∈ Φ.T)
    (hg : Φ.Good io z) (v : TensorCoordinates₂ g k ℂ) : ∃ C₁ : ℕ, ∀ s (β : Fin n →₀ ℕ),
    ‖io (MvPowerSeries.coeff β (Φ.ser z (fl Φ v s)))‖ ≤ ((β.degree : ℝ) + 2) ^ C₁ := by
  obtain ⟨C₀, hC₀⟩ := hg.2.2.2
  choose B c hB using fun s => hasPolynomialGrowthCoeff_flatSection_series hfam io hz hC₀ v s
  choose b hb using fun s => pow_unbounded_of_one_lt (B s) (one_lt_two : (1 : ℝ) < 2)
  refine ⟨Finset.univ.sup b + Finset.univ.sup c, fun s β => ?_⟩
  have h1 := hB s β
  rw [MvPowerSeries.coeff_map] at h1
  have h0 : (0 : ℝ) ≤ β.degree := Nat.cast_nonneg _
  have hd : (1 : ℝ) ≤ (β.degree : ℝ) + 2 := by linarith
  have hb' : B s ≤ ((β.degree : ℝ) + 2) ^ (Finset.univ.sup b) :=
    (hb s).le.trans ((pow_le_pow_right₀ one_le_two (Finset.le_sup (Finset.mem_univ s))).trans
      (pow_le_pow_left₀ zero_le_two (by linarith) _))
  have hc' : ((β.degree : ℝ) + 2) ^ c s ≤ ((β.degree : ℝ) + 2) ^ (Finset.univ.sup c) :=
    pow_le_pow_right₀ hd (Finset.le_sup (Finset.mem_univ s))
  calc _ ≤ B s * ((β.degree : ℝ) + 2) ^ c s := h1
    _ ≤ ((β.degree : ℝ) + 2) ^ (Finset.univ.sup b) * ((β.degree : ℝ) + 2) ^ (Finset.univ.sup c) :=
        mul_le_mul hb' hc' (by positivity) (by positivity)
    _ = _ := (pow_add _ _ _).symm

lemma apply_mem_of_mem_regular {K : IntermediateField ℚ ℂ} (hs : Std Φ K l) {z} (hz : z ∈ Φ.T) (hfld : Φ.fld z ≤ K)
    {f : BaseFunction Φ} (hf : f ∈ RegK Φ K) : f ⟨z, hz⟩ ∈ K := by
  let A : Subring (BaseFunction Φ) := K.toSubalgebra.toSubring.comap (Pi.evalRingHom (fun _ : Φ.T => ℂ) ⟨z, hz⟩)
  have m : ∀ f, f ∈ A ↔ f ⟨z, hz⟩ ∈ K := fun f => Iff.rfl
  have hy : ∀ i, Φ.y z i ∈ K := fun i => hfld ((le_sup_right : _ ≤ K₀ ⊔ _)
    (IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)))
  have ha : Φ.a z ∈ K := hfld ((le_sup_right : _ ≤ K₀ ⊔ _)
    (IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)))
  have hP : Pol Φ K ≤ A := pol_ind (fun c hc => (m _).2 (mem_localizedIntegers_one_iff.1 hc).1) fun i => (m _).2 (hy i)
  refine (m f).1 (reg_le hP ((m _).2 ha) ((m _).2 ?_) ((m _).2 ?_) hf)
  · exact inv_mem ((m _).1 (hP (bd_mem hs)))
  · exact inv_mem (natCast_mem K _)

lemma ringHom_map_aeval_int₃ {A B σ : Type} [CommRing A] [CommRing B] (φ : A →+* B) (x : σ → A)
    (Q : MvPolynomial σ ℤ) : φ (aeval x Q) = aeval (fun i => φ (x i)) Q := by
  refine MvPolynomial.induction_on (motive := fun Q => φ (aeval x Q) = aeval (fun i => φ (x i)) Q) Q (fun a => ?_) (fun p q hp hq => ?_) (fun p i hp => ?_)
  · simp
  · simp [hp, hq]
  · simp [hp]

end lmUs08Ht

section lmUs08Bd

lemma degree_le_totalDegree_of_mem_support_int {m : ℕ} {Q : MvPolynomial (Fin m) ℤ} {μ : Fin m →₀ ℕ} (hμ : μ ∈ Q.support) :
    μ.degree ≤ Q.totalDegree := by
  have := MvPolynomial.le_totalDegree hμ
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), ← Finsupp.degree_eq_sum] at this

lemma card_support_le_succ_pow {m : ℕ} (Q : MvPolynomial (Fin m) ℤ) (E : ℕ) (hE : Q.totalDegree ≤ E) :
    Q.support.card ≤ (E + 1) ^ m := by
  classical
  have h := Finset.card_le_card_of_injOn (fun μ : Fin m →₀ ℕ => (⇑μ : Fin m → ℕ))
    (t := Fintype.piFinset fun _ : Fin m => Finset.range (E + 1)) (by
      intro μ hμ
      simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range] at hμ ⊢
      intro i
      have := (Finsupp.le_degree i μ).trans ((degree_le_totalDegree_of_mem_support_int hμ).trans hE)
      omega) (fun a _ b _ hab => DFunLike.coe_injective hab)
  simpa [Fintype.card_piFinset] using h

lemma homogenised_sum_eq_pow_mul_aeval {L : Type} [Field L] {m : ℕ} (Q : MvPolynomial (Fin m) ℤ) (E : ℕ) (hE : Q.totalDegree ≤ E)
    (y : L) (x : Fin m → L) :
    ∑ μ ∈ Q.support, (Q.coeff μ : L) * y ^ (E - μ.degree) * ∏ i, (y * x i) ^ μ i = y ^ E * aeval x Q := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  have hd : μ.degree ≤ E := (degree_le_totalDegree_of_mem_support_int hμ).trans hE
  have e1 : ∏ i, (y * x i) ^ μ i = y ^ μ.degree * ∏ i, x i ^ μ i := by
    rw [Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => mul_pow _ _ _
  rw [e1, algebraMap_int_eq, eq_intCast]
  conv_rhs => rw [← Nat.sub_add_cancel hd, pow_add]
  ring

lemma norm_embedding_homogenised_sum_le {L : Type} [Field L] (σ : L →+* ℂ) {m : ℕ} (Q : MvPolynomial (Fin m) ℤ) (E s H : ℕ)
    (hE : Q.totalDegree ≤ E) (hs : ∀ μ, |Q.coeff μ| ≤ 2 ^ s) (y : L) (x' : Fin m → L)
    (hy : ‖σ y‖ ≤ 2 ^ H) (hx : ∀ i, ‖σ (x' i)‖ ≤ 2 ^ H) :
    ‖σ (∑ μ ∈ Q.support, (Q.coeff μ : L) * y ^ (E - μ.degree) * ∏ i, x' i ^ μ i)‖ ≤
      ((E + 1) ^ m : ℕ) * ((2 : ℝ) ^ s * 2 ^ (H * E)) := by
  have hterm : ∀ μ ∈ Q.support, ‖σ ((Q.coeff μ : L) * y ^ (E - μ.degree) * ∏ i, x' i ^ μ i)‖ ≤
      (2 : ℝ) ^ s * 2 ^ (H * E) := by
    intro μ hμ
    have hd : μ.degree ≤ E := (degree_le_totalDegree_of_mem_support_int hμ).trans hE
    simp only [map_mul, map_pow, map_prod, map_intCast, norm_mul, norm_pow, norm_prod, Complex.norm_intCast]
    have aq : |((Q.coeff μ : ℤ) : ℝ)| ≤ 2 ^ s := by exact_mod_cast hs μ
    have a1 : ‖σ y‖ ^ (E - μ.degree) ≤ ((2 : ℝ) ^ H) ^ (E - μ.degree) := pow_le_pow_left₀ (norm_nonneg _) hy _
    have a2 : ∏ i, ‖σ (x' i)‖ ^ μ i ≤ ((2 : ℝ) ^ H) ^ μ.degree := by
      rw [Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hx i) _
    calc _ ≤ 2 ^ s * ((2 : ℝ) ^ H) ^ (E - μ.degree) * ((2 : ℝ) ^ H) ^ μ.degree :=
          mul_le_mul (mul_le_mul aq a1 (by positivity) (by positivity)) a2 (by positivity) (by positivity)
      _ = 2 ^ s * 2 ^ (H * E) := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hd, ← pow_mul]
  have hc := card_support_le_succ_pow Q E hE
  rw [map_sum]
  calc _ ≤ ∑ μ ∈ Q.support, ‖σ ((Q.coeff μ : L) * y ^ (E - μ.degree) * ∏ i, x' i ^ μ i)‖ := norm_sum_le _ _
    _ ≤ ∑ μ ∈ Q.support, ((2 : ℝ) ^ s * 2 ^ (H * E)) := Finset.sum_le_sum hterm
    _ = (Q.support.card : ℝ) * ((2 : ℝ) ^ s * 2 ^ (H * E)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

end lmUs08Bd

end MumfordTateTateForms.LU.S
