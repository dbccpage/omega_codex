import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.HeckeEigenvalueBound
set_option autoImplicit false
open NumberField Matrix MeasureTheory Finset
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SphericalGodementJacquet
open RankinSelbergTheory.SphericalWhittaker SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.Sph AutomorphicRepresentationsGL
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : RankinSelbergTheory.Pl F}

def orb (i : HermiteFormIndex n v) : Finset (HermiteFormIndex n v) :=
  (HermiteIndicesOfDegree v n (dgr i)).filter fun j => ∃ k ∈ IntegralGLSubgroup v (Fin n), (hr j)⁻¹ * (k * hr i) ∈ IntegralGLSubgroup v (Fin n)

theorem self_orb (i : HermiteFormIndex n v) : i ∈ orb i :=
  mem_filter.2 ⟨mem_Id.2 rfl, 1, one_mem _, by simp⟩

theorem cosetProperty_orb (i : HermiteFormIndex n v) : PermutesCosets (orb i) hr := fun k hk => by
  obtain ⟨σ, b1, b2⟩ := permutesCosets_hermiteIndicesOfDegree (dgr i) k hk
  have m : Set.MapsTo σ (orb i) (orb i) := fun j hj => by
    obtain ⟨hd, k', hk', h⟩ := mem_filter.1 hj
    refine mem_filter.2 ⟨b1.1 hd, k * k', mul_mem hk hk', ?_⟩
    simpa [mul_assoc] using mul_mem (b2 j hd) h
  refine ⟨σ, ((orb i).finite_toSet.injOn_iff_bijOn_of_mapsTo m).1
    (b1.2.1.mono fun j hj => (mem_filter.1 hj).1), fun j hj => b2 j (mem_filter.1 hj).1⟩

variable {f : GLv (Fin n) v → ℂ} {α : Fin n → ℂ} {c : ℂ}

theorem f_orb (hf : ∀ k ∈ IntegralGLSubgroup v (Fin n), ∀ g, f (k * g) = f g ∧ f (g * k) = f g) {i j : HermiteFormIndex n v} (h : j ∈ orb i) :
    f (hr j) = f (hr i) := by
  obtain ⟨-, k, hk, hl⟩ := mem_filter.1 h
  have e : hr j = k * hr i * ((hr j)⁻¹ * (k * hr i))⁻¹ := by group
  rw [e, (hf _ (inv_mem hl) _).2, (hf k hk _).1]

theorem f_le (hf : ∀ k ∈ IntegralGLSubgroup v (Fin n), ∀ g, f (k * g) = f g ∧ f (g * k) = f g)
    (hs : ∀ X : Finset (HermiteFormIndex n v), PermutesCosets X hr → ∑ i ∈ X, f (hr i) = (∑ i ∈ X, iwasawaSphericalFunction α (hr i)) * c)
    {i : HermiteFormIndex n v} {M : ℝ} (hM : ∀ j ∈ orb i, ‖iwasawaSphericalFunction α (hr j)‖ ≤ M) : ‖f (hr i)‖ ≤ M * ‖c‖ := by
  have h := hs _ (cosetProperty_orb i)
  rw [Finset.sum_congr rfl fun j hj => f_orb hf hj, Finset.sum_const, nsmul_eq_mul] at h
  have hp : (0 : ℝ) < (orb i).card := Nat.cast_pos.2 (card_pos.2 ⟨i, self_orb i⟩)
  have h' := congrArg (‖·‖) h
  rw [norm_mul, norm_mul, Complex.norm_natCast] at h'
  have hle : ‖∑ j ∈ orb i, iwasawaSphericalFunction α (hr j)‖ ≤ (orb i).card * M := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hM).trans ?_)
    simp
  refine le_of_mul_le_mul_left ?_ hp
  rw [h', ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)

theorem coset_sum (hf : ∀ k ∈ IntegralGLSubgroup v (Fin n), ∀ g, f (k * g) = f g ∧ f (g * k) = f g)
    (hs : ∀ X : Finset (HermiteFormIndex n v), PermutesCosets X hr → ∑ i ∈ X, f (hr i) = (∑ i ∈ X, iwasawaSphericalFunction α (hr i)) * c) :
    ∃ ε > 0, ∀ X : ℂ, ‖X‖ < ε →
      Summable (fun i : HermiteFormIndex n v => ‖f (hr i) * X ^ dgr i‖) ∧
      HasSum (fun i : HermiteFormIndex n v => f (hr i) * X ^ dgr i)
        ((∏ a, (1 - ((qv v ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ) * (α a * X))⁻¹) * c) ∧
      ∀ a, qv v ^ (((n : ℝ) - 1) / 2) * ‖α a * X‖ < 1 := by
  have q := residueCard_pos₃ v
  have q1 := (one_lt_residueCard₇ v).le
  set A := qv v ^ (((n : ℝ) - 1) / 2) with hA
  have A0 : 0 < A := Real.rpow_pos_of_pos q _
  set x0 : ℝ := (A * (∑ a, ‖α a‖) + 1)⁻¹ with hx0
  have x00 : 0 < x0 := by positivity
  have hx : ∀ (a : Fin n) (y : ℝ), y ≤ x0 → 0 ≤ y → A * (‖α a‖ * y) < 1 := fun a y hy y0 => by
    have h1 : A * (‖α a‖ * y) ≤ A * (∑ b, ‖α b‖) * x0 := by
      rw [← mul_assoc]
      gcongr
      exact single_le_sum (f := fun b => ‖α b‖) (fun b _ => norm_nonneg _) (mem_univ a)
    refine h1.trans_lt ?_
    rw [hx0, ← div_eq_mul_inv, div_lt_one (by positivity)]
    linarith
  have hxn : ‖(x0 : ℂ)‖ = x0 := by rw [Complex.norm_real, Real.norm_of_nonneg x00.le]
  obtain ⟨S1, -⟩ := sph_sum (v := v) α (x0 : ℂ) fun a => by
    rw [norm_mul, hxn]; exact hx a x0 le_rfl x00.le
  have hb : ∀ i : HermiteFormIndex n v, ‖f (hr i)‖ ≤ (∑' j : HermiteFormIndex n v, ‖iwasawaSphericalFunction α (hr j) * (x0 : ℂ) ^ dgr j‖) / x0 ^ dgr i * ‖c‖ :=
    fun i => f_le hf hs fun j hj => by
      rw [le_div_iff₀ (by positivity), ← mem_Id.1 (mem_filter.1 hj).1]
      refine le_of_eq_of_le ?_ (S1.le_tsum j fun _ _ => norm_nonneg _)
      rw [norm_mul, norm_pow, hxn]
  refine ⟨x0 / qv v ^ n, by positivity, fun X hX => ?_⟩
  have hXx : ‖X‖ ≤ x0 := hX.le.trans (div_le_self x00.le (one_le_pow₀ q1))
  have hα : ∀ a, A * ‖α a * X‖ < 1 := fun a => by rw [norm_mul]; exact hx a _ hXx (norm_nonneg _)
  obtain ⟨T1, T2⟩ := sph_sum (v := v) α X hα
  obtain ⟨U1, -⟩ := hasSum_HI (v := v) (n := n) (fun _ => ((‖X‖ / x0 : ℝ) : ℂ)) fun a => by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ q1 (show n - 1 - (a : ℕ) ≤ n by omega))
      (by positivity)) ?_
    rw [lt_div_iff₀ (by positivity)] at hX
    rw [← mul_div_assoc, div_lt_one x00, mul_comm]
    exact hX
  have hsum : Summable (fun i : HermiteFormIndex n v => ‖f (hr i) * X ^ dgr i‖) := by
    refine Summable.of_nonneg_of_le (fun i => norm_nonneg _) (fun i => ?_)
      (U1.mul_left ((∑' j : HermiteFormIndex n v, ‖iwasawaSphericalFunction α (hr j) * (x0 : ℂ) ^ dgr j‖) * ‖c‖))
    rw [norm_mul, norm_pow]
    refine (mul_le_mul_of_nonneg_right (hb i) (by positivity)).trans_eq ?_
    simp only [Finset.prod_pow_eq_pow_sum, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (norm_nonneg X) x00.le), dgr, div_pow]
    ring
  refine ⟨hsum, ?_, hα⟩
  have hT := T2.mul_right c
  obtain ⟨L, hL⟩ := hsum.of_norm
  suffices hLe : (∏ a, (1 - (A : ℂ) * (α a * X))⁻¹) * c = L by rw [hLe]; exact hL
  have e : ∀ d : ℕ, ∀ F : HermiteFormIndex n v → ℂ, ∑' b : (dgr : HermiteFormIndex n v → ℕ) ⁻¹' {d}, F b = ∑ i ∈ HermiteIndicesOfDegree v n d, F i := by
    intro d F
    rw [show (dgr : HermiteFormIndex n v → ℕ) ⁻¹' {d} = (HermiteIndicesOfDegree v n d : Set (HermiteFormIndex n v)) by ext; simp [mem_Id]]
    exact Finset.tsum_subtype' (HermiteIndicesOfDegree v n d) F
  have h1 := hL.tsum_fiberwise (dgr : HermiteFormIndex n v → ℕ)
  have h2 := hT.tsum_fiberwise (dgr : HermiteFormIndex n v → ℕ)
  replace h1 : HasSum (fun d => ∑ i ∈ HermiteIndicesOfDegree v n d, f (hr i) * X ^ dgr i) L := by
    refine Eq.subst (motive := fun G => HasSum G L) ?_ h1
    funext d; exact e d fun i => f (hr i) * X ^ dgr i
  replace h2 := Eq.subst (motive := fun G => HasSum G _) (funext fun d => e d fun i => iwasawaSphericalFunction α (hr i) * X ^ dgr i * c) h2
  refine h2.unique ?_
  convert h1 using 1
  funext d
  have k (g : HermiteFormIndex n v → ℂ) : ∑ i ∈ HermiteIndicesOfDegree v n d, g i * X ^ dgr i = (∑ i ∈ HermiteIndicesOfDegree v n d, g i) * X ^ d := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi => by rw [mem_Id.1 hi]
  rw [← Finset.sum_mul, k (fun i => iwasawaSphericalFunction α (hr i)), k (fun i => f (hr i)), hs _ (permutesCosets_hermiteIndicesOfDegree d)]
  ring

variable [MeasurableSpace (GLv (Fin n) v)] [BorelSpace (GLv (Fin n) v)]

omit [MeasurableSpace (GLv (Fin n) v)] [BorelSpace (GLv (Fin n) v)] in
theorem norm_det_eq_of_mem_coset {i : HermiteFormIndex n v} {g : GLv (Fin n) v} (h : (hr i)⁻¹ * g ∈ IntegralGLSubgroup v (Fin n)) :
    ‖g.val.det‖ = (qv v)⁻¹ ^ dgr i := by
  rw [show g = hr i * ((hr i)⁻¹ * g) by group, Units.val_mul, det_mul, norm_mul, (mem_integralGL_iff_norm_det.1 h).2, mul_one, norm_det_hermiteForm]

theorem cpow_deg (d : ℕ) (z : ℂ) : (((qv v)⁻¹ ^ d : ℝ) : ℂ) ^ z = ((qv v : ℂ) ^ (-z)) ^ d := by
  have q := residueCard_pos₃ v
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, pow_succ, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity), ih,
      Complex.ofReal_inv, Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg q.le]; exact Real.pi_ne_zero.symm),
      Complex.cpow_neg]

theorem int_eq (μ : Measure (GLv (Fin n) v)) [μ.IsMulLeftInvariant] (h1 : μ (IntegralGLSubgroup v (Fin n) : Set (GLv (Fin n) v)) = 1)
    (hf : ∀ k ∈ IntegralGLSubgroup v (Fin n), ∀ g, f (k * g) = f g ∧ f (g * k) = f g)
    (hs : ∀ X : Finset (HermiteFormIndex n v), PermutesCosets X hr → ∑ i ∈ X, f (hr i) = (∑ i ∈ X, iwasawaSphericalFunction α (hr i)) * c) :
    ∃ ε > 0, ∀ z : ℂ, qv v ^ (-z.re) < ε →
      (∫ g : GLv (Fin n) v, (if IsIntegralMatrix₃ v g.val then 1 else 0) * f g * (‖g.val.det‖ : ℂ) ^ z ∂μ =
        (∏ a, (1 - ((qv v ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ) * (α a * (qv v : ℂ) ^ (-z)))⁻¹) * c) ∧
      ∀ a, qv v ^ (((n : ℝ) - 1) / 2) * ‖α a * (qv v : ℂ) ^ (-z)‖ < 1 := by
  obtain ⟨ε, ε0, H⟩ := coset_sum hf hs
  refine ⟨ε, ε0, fun z hz => ?_⟩
  set X := (qv v : ℂ) ^ (-z) with hX
  obtain ⟨S1, S2, S3⟩ := H X (by rwa [hX, Complex.norm_cpow_eq_rpow_re_of_pos (residueCard_pos₃ v), Complex.neg_re])
  refine ⟨?_, S3⟩
  set Φ : GLv (Fin n) v → ℂ := fun g => (if IsIntegralMatrix₃ v g.val then 1 else 0) * f g * (‖g.val.det‖ : ℂ) ^ z with hΦ
  let C : HermiteFormIndex n v → Set (GLv (Fin n) v) := fun i => ((hr i)⁻¹ * ·) ⁻¹' (IntegralGLSubgroup v (Fin n) : Set (GLv (Fin n) v))
  have hC : ∀ i, MeasurableSet (C i) := fun i => (integralGLSubgroup_open.preimage (continuous_const_mul _)).measurableSet
  have hμ : ∀ i, μ (C i) = 1 := fun i => by rw [← h1]; exact measure_preimage_mul μ _ _
  have hd : Pairwise (Function.onFun Disjoint C) := fun i j hij => Set.disjoint_left.2 fun g a b => hij (hermiteForm_unique (by
    simpa [C, mul_assoc] using mul_mem (show (hr i)⁻¹ * g ∈ IntegralGLSubgroup v (Fin n) from a)
      (inv_mem (show (hr j)⁻¹ * g ∈ IntegralGLSubgroup v (Fin n) from b))))
  have hval : ∀ i, ∀ g ∈ C i, Φ g = f (hr i) * X ^ dgr i := fun i g hg => by
    have hk : (hr i)⁻¹ * g ∈ IntegralGLSubgroup v (Fin n) := hg
    have hi : IsIntegralMatrix₃ v g.val := by
      rw [show g = hr i * ((hr i)⁻¹ * g) by group]
      exact (her_hr i).int.mul (mem_integralGLSubgroup.1 hk).1
    rw [hΦ]
    simp only [if_pos hi, one_mul]
    rw [norm_det_eq_of_mem_coset hk, cpow_deg, show f g = f (hr i) by
      rw [show g = hr i * ((hr i)⁻¹ * g) by group, (hf _ hk _).2]]
  have hint : ∀ i, IntegrableOn Φ (C i) μ := fun i =>
    (integrableOn_const (by rw [hμ]; simp)).congr_fun (fun g hg => (hval i g hg).symm) (hC i)
  have hI : ∀ i, ∫ g in C i, Φ g ∂μ = f (hr i) * X ^ dgr i := fun i => by
    rw [setIntegral_congr_fun (hC i) (hval i), setIntegral_const, measureReal_def, hμ]; simp
  have hN : ∀ i, ∫ g in C i, ‖Φ g‖ ∂μ = ‖f (hr i) * X ^ dgr i‖ := fun i => by
    rw [setIntegral_congr_fun (hC i) (fun g hg => congrArg (‖·‖) (hval i g hg)), setIntegral_const, measureReal_def, hμ]
    simp
  have hU : IntegrableOn Φ (⋃ i, C i) μ :=
    integrableOn_iUnion_of_summable_integral_norm hint (by simpa only [hN] using S1)
  have key := hasSum_integral_iUnion hC hd hU
  simp only [hI] at key
  rw [← key.unique S2]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun g hg => ?_).symm
  have : ¬ IsIntegralMatrix₃ v g.val := fun h => hg (Set.mem_iUnion.2 (exists_hermiteForm h))
  simp [this]

end ArtinGaloisProofs.SphericalGodementJacquet
