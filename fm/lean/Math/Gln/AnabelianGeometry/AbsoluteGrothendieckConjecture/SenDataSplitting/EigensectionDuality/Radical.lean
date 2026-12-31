import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionDuality.DifferentialEquation

namespace AbsoluteGrothendieck.W71.EigensectionDuality₂
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W71.Ch PowerSeries Matrix
noncomputable section

theorem smul_eq_smul_rho_of_mem_radical {S : Type} [CommRing S] [IsDomain S] {g n : ℕ} (hC : ProPSurfaceGroupDuality.CompactSupportCohomologyCone) (ι : S →+* S)
    (u : ProPSurfaceGroupDuality.Gen g n → Sˣ) (hrel : ProPSurfaceGroupDuality.surfaceRelator₄ u = 1) (hι : ∀ t, ι (u t) = ((u t)⁻¹ : Sˣ))
    (hc : ∀ c, ProPSurfaceGroupDuality.bd u (ProPSurfaceGroupDuality.gx c) ≠ 0) (t0 : ProPSurfaceGroupDuality.Gen g n) (h : ProPSurfaceGroupDuality.Gen g n → S)
    (hh : ∀ h', ProPSurfaceGroupDuality.bd u ⬝ᵥ h' = 0 → ProPSurfaceGroupDuality.bf u h (ι ∘ h') = 0) :
    ∃ lam : S, ι (ProPSurfaceGroupDuality.bd u t0) • h = lam • ProPSurfaceGroupDuality.rho u := by
  classical
  have hb : ∀ t, ι (ProPSurfaceGroupDuality.bd u t) = ProPSurfaceGroupDuality.bd u⁻¹ t := fun t => by
    simp only [ProPSurfaceGroupDuality.bd, map_sub, map_one, hι, Pi.inv_apply]
  have h1 : ProPSurfaceGroupDuality.ChainToCochainMatrix u *ᵥ (ι (ProPSurfaceGroupDuality.bd u t0) • h) = (ProPSurfaceGroupDuality.ChainToCochainMatrix u *ᵥ h) t0 • ProPSurfaceGroupDuality.bd u⁻¹ := by
    funext t
    have h2 := hh (ProPSurfaceGroupDuality.bd u t0 • Pi.single t 1 - ProPSurfaceGroupDuality.bd u t • Pi.single t0 1) (by
      rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, dotProduct_single, dotProduct_single]
      simp only [smul_eq_mul]
      ring)
    have h3 : ι ∘ (ProPSurfaceGroupDuality.bd u t0 • (Pi.single t 1 : ProPSurfaceGroupDuality.Gen g n → S) - ProPSurfaceGroupDuality.bd u t • Pi.single t0 1) =
        ι (ProPSurfaceGroupDuality.bd u t0) • (Pi.single t 1 : ProPSurfaceGroupDuality.Gen g n → S) - ι (ProPSurfaceGroupDuality.bd u t) • Pi.single t0 1 := by
      funext i
      simp only [Function.comp_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, map_sub ι,
        map_mul ι, apply_ite ι, map_one ι, map_zero ι]
    rw [h3, ProPSurfaceGroupDuality.bf, sub_dotProduct, smul_dotProduct, smul_dotProduct, single_dotProduct, single_dotProduct] at h2
    rw [mulVec_smul, Pi.smul_apply, Pi.smul_apply, ← hb t]
    simp only [smul_eq_mul] at h2 ⊢
    linear_combination h2
  obtain ⟨e1, e2, e3⟩ := ((hC S g n u hrel).2.2.2.2.2.2 _ _).mp h1
  refine ⟨(ProPSurfaceGroupDuality.ChainToCochainMatrix u *ᵥ h) t0, sub_eq_zero.mp (funext fun t => ?_)⟩
  rcases t with i | i | c
  · exact e1 i
  · exact e2 i
  · exact (mul_eq_zero.mp (e3 c)).resolve_left (hc c)

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h : ℕ}
  {β : (Fin h → ℤ_[p]) → CC}

theorem rescale_neg_one_es (y : CC) : rescale (-1 : CC) (es y) = es (-y) := by
  ext k
  simp only [es, coeff_rescale]
  rw [neg_pow y]
  ring

theorem rescale_neg_one_rescale_neg_one₂ (f : PowerSeries CC) : rescale (-1 : CC) (rescale (-1 : CC) f) = f := by
  ext k
  rw [coeff_rescale, coeff_rescale, ← mul_assoc, ← mul_pow]
  simp

theorem hol_rescale_neg_one (hc : holomorphicClosureProperties β) {f : PowerSeries CC} (hf : Hol β f) : Hol β (rescale (-1 : CC) f) := by
  intro r hr
  obtain ⟨T, g, rfl, hg⟩ := hf r hr
  rw [map_sum]
  refine (holomorphicOnRadiusSubring hc r hr).sum_mem fun a ha => ?_
  rw [map_mul, rescale_neg_one_es, ← hc.neg]
  refine (holomorphicOnRadiusSubring hc r hr).mul_mem (eigensection_holR_es r _) (holR_poly hc.zero r _ ?_)
  have h1 := hg a ha
  simpa [Conv, coeff_rescale] using h1

theorem es_sub_one_ne_zero₂ {y : CC} (hy : y ≠ 0) : es y - 1 ≠ 0 := fun h0 => by
  have h1 := eigensection_derivative_es y
  rw [sub_eq_zero.mp h0] at h1
  exact hy (by simpa using h1.symm)

theorem coeff_one_C_mul_X_mul_es (c y : CC) : coeff 1 (C c * X * es y) = c := by
  rw [mul_comm (C c), mul_assoc, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply, map_mul, eigensection_constantCoeff_es]
  simp

variable {g n R : ℕ}

def sectionInducedForm (u : ProPSurfaceGroupDuality.Gen g n → (PowerSeries CC)ˣ) (G : Fin R → ProPSurfaceGroupDuality.Gen g n → PowerSeries CC)
    (w w' : Fin R → PowerSeries CC) : PowerSeries CC :=
  ProPSurfaceGroupDuality.bf u (seriesSectionLift G w) ((rescale (-1 : CC)) ∘ seriesSectionLift G w')

variable (u : ProPSurfaceGroupDuality.Gen g n → (PowerSeries CC)ˣ) (G : Fin R → ProPSurfaceGroupDuality.Gen g n → PowerSeries CC)

theorem F_smul1 (a : PowerSeries CC) (w w' : Fin R → PowerSeries CC) :
    sectionInducedForm u G (a • w) w' = a * sectionInducedForm u G w w' := by
  rw [sectionInducedForm, seriesSectionLift_smul, chainForm_bf_smul_left, sectionInducedForm]

theorem F_lin2 (a : PowerSeries CC) (w v w' : Fin R → PowerSeries CC) :
    sectionInducedForm u G w (v + a • w') = sectionInducedForm u G w v + rescale (-1 : CC) a * sectionInducedForm u G w w' := by
  rw [sectionInducedForm, seriesSectionLift_add, seriesSectionLift_smul, rescale_neg_one_comp_add_smul, chainForm_bf_add_right, chainForm_bf_smul_right, sectionInducedForm, sectionInducedForm]

theorem F_zero2 (w : Fin R → PowerSeries CC) : sectionInducedForm u G w 0 = 0 := by
  simpa using F_lin2 u G 1 w 0 0

theorem F_smul2 (a : PowerSeries CC) (w w' : Fin R → PowerSeries CC) :
    sectionInducedForm u G w (a • w') = rescale (-1 : CC) a * sectionInducedForm u G w w' := by
  simpa [F_zero2] using F_lin2 u G a w 0 w'

theorem F_sum2 (w : Fin R → PowerSeries CC) (f : Fin R → PowerSeries CC) (v : Fin R → Fin R → PowerSeries CC)
    (s : Finset (Fin R)) : sectionInducedForm u G w (∑ i ∈ s, f i • v i) = ∑ i ∈ s, rescale (-1 : CC) (f i) * sectionInducedForm u G w (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using F_zero2 u G w
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, add_comm, F_lin2, ih, add_comm]

theorem F_hol (hc : holomorphicClosureProperties β) (hG : ∀ i t, Hol β (G i t)) (hB : ∀ a b, Hol β (ProPSurfaceGroupDuality.ChainToCochainMatrix u a b))
    {w w' : Fin R → PowerSeries CC} (hw : ∀ i, Hol β (w i)) (hw' : ∀ i, Hol β (w' i)) : Hol β (sectionInducedForm u G w w') := by
  have hL : ∀ v : Fin R → PowerSeries CC, (∀ i, Hol β (v i)) → ∀ t, seriesSectionLift G v t ∈ holomorphicSubring hc := fun v hv t =>
    (holomorphicSubring hc).sum_mem fun i _ => (holomorphicSubring hc).mul_mem (hv i) (hG i t)
  show ∑ a, rescale (-1 : CC) (seriesSectionLift G w' a) * ∑ b, ProPSurfaceGroupDuality.ChainToCochainMatrix u a b * seriesSectionLift G w b ∈ holomorphicSubring hc
  exact (holomorphicSubring hc).sum_mem fun a _ => (holomorphicSubring hc).mul_mem (hol_rescale_neg_one hc (hL w' hw' a))
    ((holomorphicSubring hc).sum_mem fun b _ => (holomorphicSubring hc).mul_mem (hB a b) (hL w hw b))

theorem eigensectionDuality_F_iso {w w' : Fin R → PowerSeries CC} (hw : ∀ r, constantCoeff (w r) = 0)
    (hw' : ∀ r, constantCoeff (w' r) = 0) : coeff 1 (sectionInducedForm u G w w') = 0 := by
  choose v hv using fun r => X_dvd_iff.mpr (hw r)
  choose v' hv' using fun r => X_dvd_iff.mpr (hw' r)
  rw [show w = (X : PowerSeries CC) • v from funext hv, show w' = (X : PowerSeries CC) • v' from funext hv',
    F_smul1, F_smul2, coeff_succ_X_mul, rescale_X]
  simp

end
end AbsoluteGrothendieck.W71.EigensectionDuality₂
