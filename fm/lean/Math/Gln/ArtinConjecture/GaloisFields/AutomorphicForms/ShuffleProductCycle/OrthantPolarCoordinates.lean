import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.SimplicialCycles
set_option autoImplicit false
open MeasureTheory Set
noncomputable section
namespace ArtinGaloisProofs.z6cyc2

section cone
variable {n : ℕ}

def cvC (s : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ := fun j => if j = 0 then 1 + s 0 - ∑ k, s k else s j

def orthantPolarMap (s : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ := fun j => s 0 * cvC s j

def cvL : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun j k => if j = 0 then (if k = 0 then (1 : ℝ) else 0) - 1 else (if k = j then 1 else 0)

def cvM (s : Fin (n + 1) → ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun j k => (if k = 0 then cvC s j else 0) + s 0 * cvL j k

def cvD (s : Fin (n + 1) → ℝ) : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' (cvM s))

theorem orthantPolarDeriv_apply (s v : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    cvD s v j = v 0 * cvC s j + s 0 * (if j = 0 then v 0 - ∑ k, v k else v j) := by
  simp only [cvD, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec, dotProduct, cvM, cvL,
    Matrix.of_apply, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    mul_assoc, ← Finset.mul_sum]
  by_cases hj : j = 0
  · simp only [hj, if_true, sub_mul, one_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    ring
  · simp only [hj, if_false, one_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring

theorem sum_barycentricCoord_eq_one (s : Fin (n + 1) → ℝ) : ∑ j, cvC s j = 1 := by
  simp only [cvC, Fin.sum_univ_succ, if_true, Fin.succ_ne_zero, if_false]
  ring

theorem hasFDerivAt_orthantPolarMap (s : Fin (n + 1) → ℝ) : HasFDerivAt orthantPolarMap (cvD s) s := by
  refine hasFDerivAt_pi'' fun j => ?_
  have h0 : HasFDerivAt (fun x : Fin (n + 1) → ℝ => x 0) (ContinuousLinearMap.proj (R := ℝ) 0) s :=
    hasFDerivAt_apply (𝕜 := ℝ) 0 s
  by_cases hj : j = 0
  · subst hj
    have hs : HasFDerivAt (fun x : Fin (n + 1) → ℝ => ∑ k ∈ Finset.univ, x k)
        (∑ k ∈ Finset.univ, ContinuousLinearMap.proj (R := ℝ) k) s :=
      HasFDerivAt.fun_sum (u := Finset.univ) (A := fun k (x : Fin (n + 1) → ℝ) => x k) fun k _ => hasFDerivAt_apply (𝕜 := ℝ) k s
    have h := h0.mul (((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) s).add h0).sub hs)
    have e : (fun x => orthantPolarMap x 0) = fun x : Fin (n + 1) → ℝ => x 0 * (1 + x 0 - ∑ k ∈ Finset.univ, x k) := by
      funext x; simp [orthantPolarMap, cvC]
    rw [e]
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [orthantPolarDeriv_apply, cvC]
    ring
  · have h := h0.mul (hasFDerivAt_apply (𝕜 := ℝ) j s)
    have e : (fun x => orthantPolarMap x j) = fun x : Fin (n + 1) → ℝ => x 0 * x j := by
      funext x; simp [orthantPolarMap, cvC, hj]
    rw [e]
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [orthantPolarDeriv_apply, cvC, hj]
    ring

theorem det_orthantPolarJacobian (s : Fin (n + 1) → ℝ) : (cvM s).det = s 0 ^ n := by
  set P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun j k => if j = 0 then 1 else if k = j then 1 else 0
    with hPdef
  have hP : P.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular]
    · refine Finset.prod_eq_one fun j _ => ?_
      by_cases hj : j = 0 <;> simp [P, hj]
    · intro j k hkj
      simp only [id] at hkj
      have hj : j ≠ 0 := by rintro rfl; exact absurd hkj (Fin.not_lt_zero _)
      simp [P, hj, ne_of_lt hkj]
  have hcol : ∀ k, ∑ i, cvM s i k = if k = 0 then 1 else 0 := by
    intro k
    have hL : ∑ i, cvL (n := n) i k = 0 := by
      cases k using Fin.cases with
      | zero =>
        simp [cvL, Fin.sum_univ_succ, Fin.succ_ne_zero]
        intro x h; exact Fin.succ_ne_zero x h.symm
      | succ k => simp [cvL, Fin.sum_univ_succ, Fin.succ_ne_zero, Fin.succ_inj]
    simp only [cvM, Matrix.of_apply, Finset.sum_add_distrib, ← Finset.mul_sum, hL, mul_zero, add_zero]
    by_cases hk : k = 0
    · simp [hk, sum_barycentricCoord_eq_one]
    · simp [hk]
  have hrow : ∀ j k, (P * cvM s) j k = if j = 0 then (if k = 0 then 1 else 0) else cvM s j k := by
    intro j k
    by_cases hj : j = 0
    · simp [Matrix.mul_apply, P, hj, hcol]
    · simp [Matrix.mul_apply, P, hj]
  have hPM : (P * cvM s).det = s 0 ^ n := by
    rw [Matrix.det_of_isLowerTriangular]
    · rw [Fin.prod_univ_succ]
      simp only [hrow, if_true, Fin.succ_ne_zero, if_false, one_mul]
      simp [cvM, cvL, Fin.succ_ne_zero]
    · intro j k hjk
      simp only [OrderDual.toDual_lt_toDual] at hjk
      have hk : k ≠ 0 := by rintro rfl; exact absurd hjk (Fin.not_lt_zero _)
      rw [hrow]
      by_cases hj : j = 0
      · simp [hj, hk]
      · simp [hj, hk, cvM, cvL, (ne_of_lt hjk).symm]
  rw [Matrix.det_mul, hP, one_mul] at hPM
  exact hPM

end cone

section cone2
variable {n : ℕ}

theorem barycentricCoord_eq_cons (s : Fin (n + 1) → ℝ) :
    cvC s = (Fin.cons (1 - ∑ k : Fin n, s k.succ) (fun k => s k.succ) : Fin (n + 1) → ℝ) := by
  funext j
  cases j using Fin.cases with
  | zero => simp [cvC, Fin.sum_univ_succ]; ring
  | succ k => simp [cvC, Fin.succ_ne_zero]

def cvS : Set (Fin (n + 1) → ℝ) :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0 ⁻¹' (Ioi 0 ×ˢ ArtinGalois.Z.Setup.simp n)

theorem mem_polarDomain_iff (s : Fin (n + 1) → ℝ) :
    s ∈ cvS ↔ 0 < s 0 ∧ (∀ k : Fin n, 0 ≤ s k.succ) ∧ ∑ k : Fin n, s k.succ ≤ 1 := by
  simp [cvS, ArtinGalois.Z.Setup.simp, Fin.tail]

theorem simp_closed : IsClosed (ArtinGalois.Z.Setup.simp n) := by
  have : ArtinGalois.Z.Setup.simp n = (⋂ i, {t : Fin n → ℝ | 0 ≤ t i}) ∩ {t | ∑ i, t i ≤ 1} := by
    ext t; simp [ArtinGalois.Z.Setup.simp]
  rw [this]
  exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)

theorem measurableSet_polarDomain : MeasurableSet (cvS (n := n)) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).measurable
    (measurableSet_Ioi.prod simp_closed.measurableSet)

theorem orthantPolarMap_injOn : InjOn (orthantPolarMap (n := n)) {s | 0 < s 0} := by
  intro s hs s' hs' h
  have hp : (0 : ℝ) < s' 0 := hs'
  have h0 : s 0 = s' 0 := by
    have := congrArg (fun t => ∑ j, t j) h
    simpa [orthantPolarMap, ← Finset.mul_sum, sum_barycentricCoord_eq_one] using this
  funext j
  by_cases hj : j = 0
  · subst hj; exact h0
  · have := congrFun h j
    simp only [orthantPolarMap, cvC, hj, if_false, h0] at this
    exact mul_left_cancel₀ (ne_of_gt hp) this

theorem pos_orthant_subset_image_orthantPolarMap : {t : Fin (n + 1) → ℝ | ∀ j, 0 < t j} ⊆ orthantPolarMap '' cvS := by
  intro t ht
  have ht' : ∀ j, 0 < t j := ht
  have hr0 : 0 < ∑ j, t j := Finset.sum_pos (fun j _ => ht' j) Finset.univ_nonempty
  refine ⟨Fin.cons (∑ j, t j) (fun k => t k.succ / ∑ j, t j), (mem_polarDomain_iff _).2 ⟨?_, ?_, ?_⟩, ?_⟩
  · simpa using hr0
  · intro k; simp only [Fin.cons_succ]; exact div_nonneg (ht' _).le hr0.le
  · simp only [Fin.cons_succ]
    rw [← Finset.sum_div, div_le_one hr0, Fin.sum_univ_succ (f := t)]
    linarith [ht' 0]
  · funext j
    simp only [orthantPolarMap, barycentricCoord_eq_cons, Fin.cons_zero, Fin.cons_succ]
    cases j using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero]
      have hT : t 0 + ∑ i : Fin n, t i.succ ≠ 0 := by
        have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => (ht' (Fin.succ i)).le)
        linarith [ht' 0]
      rw [← Finset.sum_div]
      simp only [Fin.sum_univ_succ (f := t)]
      field_simp
      ring
    | succ k =>
      simp only [Fin.cons_succ]
      field_simp

theorem image_orthantPolarMap_subset_nonneg : orthantPolarMap '' cvS ⊆ {t : Fin (n + 1) → ℝ | ∀ j, 0 ≤ t j} := by
  rintro _ ⟨s, hs, rfl⟩ j
  obtain ⟨h0, h1, h2⟩ := (mem_polarDomain_iff s).1 hs
  cases j using Fin.cases with
  | zero =>
    simp only [orthantPolarMap, cvC, if_true]
    apply mul_nonneg h0.le
    rw [Fin.sum_univ_succ]
    linarith
  | succ k =>
    simp only [orthantPolarMap, cvC, Fin.succ_ne_zero, if_false]
    exact mul_nonneg h0.le (h1 k)

theorem image_orthantPolarMap_ae_eq_pos_orthant : orthantPolarMap '' cvS =ᵐ[volume] {t : Fin (n + 1) → ℝ | ∀ j, 0 < t j} := by
  rw [ae_eq_set]
  constructor
  · refine measure_mono_null (t := ⋃ j, (fun t : Fin (n + 1) → ℝ => t j) ⁻¹' {0}) ?_
      (measure_iUnion_null fun j => ?_)
    · rintro t ⟨ht, hn⟩
      simp only [Set.mem_ofPred_eq, not_forall, not_lt] at hn
      obtain ⟨j, hj⟩ := hn
      exact Set.mem_iUnion.2 ⟨j, le_antisymm hj (image_orthantPolarMap_subset_nonneg ht j)⟩
    · exact Measure.pi_eval_preimage_null (μ := fun _ => volume) Real.volume_singleton
  · rw [Set.sdiff_eq_empty.2 pos_orthant_subset_image_orthantPolarMap]
    exact measure_empty

theorem det_polarDerivative_eq_pow (s : Fin (n + 1) → ℝ) : (cvD s).det = s 0 ^ n := by
  simp [cvD, ContinuousLinearMap.det, LinearMap.det_toLin', det_orthantPolarJacobian]

end cone2

theorem orthant_polar_coordinates (J : Type) [Fintype J] (n : ℕ) (o : J ≃ Fin (n + 1)) (F : (J → ℝ) → ℂ)
    (hI : IntegrableOn (fun p : ℝ × (Fin n → ℝ) =>
      (p.1 : ℂ) ^ n * F (fun i => p.1 * (Fin.cons (1 - ∑ k, p.2 k) p.2 : Fin (n + 1) → ℝ) (o i)))
      (Set.Ioi 0 ×ˢ ArtinGalois.Z.Setup.simp n)) :
    ∫ t in {t : J → ℝ | ∀ i, 0 < t i}, F t =
      ∫ u in ArtinGalois.Z.Setup.simp n, ∫ r in Set.Ioi (0 : ℝ),
        (r : ℂ) ^ n * F (fun i => r * (Fin.cons (1 - ∑ k, u k) u : Fin (n + 1) → ℝ) (o i)) := by
  set k : ℝ × (Fin n → ℝ) → ℂ := fun p =>
    (p.1 : ℂ) ^ n * F (fun i => p.1 * (Fin.cons (1 - ∑ k, p.2 k) p.2 : Fin (n + 1) → ℝ) (o i)) with hk
  have h1 : ∫ t in {t : J → ℝ | ∀ i, 0 < t i}, F t =
      ∫ x in {x : Fin (n + 1) → ℝ | ∀ j, 0 < x j}, F (fun i => x (o i)) := by
    have hmp := volume_measurePreserving_piCongrLeft (fun _ : J => ℝ) o.symm
    have := hmp.setIntegral_preimage_emb (MeasurableEquiv.piCongrLeft (fun _ : J => ℝ) o.symm).measurableEmbedding
      F {t : J → ℝ | ∀ i, 0 < t i}
    rw [← this]
    have he : ∀ x : Fin (n + 1) → ℝ, MeasurableEquiv.piCongrLeft (fun _ : J => ℝ) o.symm x = fun i => x (o i) := by
      intro x; funext i; simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
    have hpre : (MeasurableEquiv.piCongrLeft (fun _ : J => ℝ) o.symm) ⁻¹' {t : J → ℝ | ∀ i, 0 < t i} =
        {x : Fin (n + 1) → ℝ | ∀ j, 0 < x j} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, he]
      exact ⟨fun h j => by simpa using h (o.symm j), fun h i => h _⟩
    rw [hpre]
    simp only [he]
  have h2 : ∫ x in {x : Fin (n + 1) → ℝ | ∀ j, 0 < x j}, F (fun i => x (o i)) =
      ∫ x in orthantPolarMap '' cvS, F (fun i => x (o i)) := setIntegral_congr_set image_orthantPolarMap_ae_eq_pos_orthant.symm
  have h3 := integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_polarDomain
    (fun s _ => (hasFDerivAt_orthantPolarMap s).hasFDerivWithinAt)
    (orthantPolarMap_injOn.mono fun s hs => ((mem_polarDomain_iff s).1 hs).1) (fun x => F (fun i => x (o i)))
  have h4 : ∫ s in cvS, |(cvD s).det| • F (fun i => orthantPolarMap s (o i)) = ∫ p in Ioi 0 ×ˢ ArtinGalois.Z.Setup.simp n, k p := by
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have := hmp.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _) k (Ioi 0 ×ˢ ArtinGalois.Z.Setup.simp n)
    refine (setIntegral_congr_fun measurableSet_polarDomain fun s hs => ?_).trans this
    have h0 : 0 < s 0 := ((mem_polarDomain_iff s).1 hs).1
    simp only [hk, det_polarDerivative_eq_pow, orthantPolarMap, barycentricCoord_eq_cons]
    rw [abs_of_pos (pow_pos h0 n), Complex.real_smul]
    simp [Fin.tail]
    exact Or.inl rfl
  have h5 : ∫ p in Ioi 0 ×ˢ ArtinGalois.Z.Setup.simp n, k p = ∫ u in ArtinGalois.Z.Setup.simp n, ∫ r in Set.Ioi (0 : ℝ),
      (r : ℂ) ^ n * F (fun i => r * (Fin.cons (1 - ∑ k, u k) u : Fin (n + 1) → ℝ) (o i)) := by
    have hI' : IntegrableOn k (Ioi 0 ×ˢ ArtinGalois.Z.Setup.simp n) ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) := hI
    rw [Measure.volume_eq_prod, setIntegral_prod k hI']
    exact integral_integral_swap (by rw [Measure.prod_restrict]; exact hI')
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

end ArtinGaloisProofs.z6cyc2
