import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.RankAdditivity

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CuspSections
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W71.Ch PowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h R : ℕ}
  {β : (Fin h → ℤ_[p]) → CC} (T : Matrix (Fin R) (Fin R) (PowerSeries CC))

def eigenDefectOperator (x : CC) (v : Fin R → PowerSeries CC) : Fin R → PowerSeries CC := ThetaConnection T v - (1 + C x * X : PowerSeries CC) • v

def quotientEigenDefect (c : PowerSeries CC) (x : CC) (v : Fin R → PowerSeries CC) : Fin R → PowerSeries CC :=
  c • eigenDefectOperator T x v - (X * derivative (R := CC) c) • v

theorem quotientEigenDefect_smul (c : PowerSeries CC) (x : CC) (v : Fin R → PowerSeries CC) :
    quotientEigenDefect T c x (c • v) = (c * c) • eigenDefectOperator T x v := by
  funext i
  simp only [quotientEigenDefect, eigenDefectOperator, Pi.sub_apply, Pi.smul_apply, thetaOperator_smul₂, smul_eq_mul]
  ring

theorem quotientEigenDefect_sub (c : PowerSeries CC) (x : CC) (v v' : Fin R → PowerSeries CC) :
    quotientEigenDefect T c x (v - v') = quotientEigenDefect T c x v - quotientEigenDefect T c x v' := by
  have h := thetaOperator_add T (v - v') v'
  rw [sub_add_cancel] at h
  funext i
  simp only [quotientEigenDefect, eigenDefectOperator, h, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

variable {T}
theorem quotientEigenDefect_sum {ι : Type} (J : Finset ι) {u : ι → Fin R → PowerSeries CC} {y : ι → CC}
    (hu : ∀ i r, ThetaConnection T (u i) r = (1 + C (y i) * X) * u i r) (c : PowerSeries CC) (x : CC) (g : ι → PowerSeries CC) :
    quotientEigenDefect T c x (∑ i ∈ J, g i • u i) = ∑ i ∈ J,
      (X * (derivative (R := CC) (g i) * c - g i * derivative (R := CC) c - C (x - y i) * (g i * c))) • u i := by
  funext r
  simp only [quotientEigenDefect, eigenDefectOperator, thetaOperator_sum, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, thetaOperator_smul₂, hu, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_sub_distrib, map_sub]
  exact Finset.sum_congr rfl fun i _ => by ring

def powerSeriesSaturation (N : Submodule (PowerSeries CC) (Fin R → PowerSeries CC)) :
    Submodule (PowerSeries CC) (Fin R → PowerSeries CC) where
  carrier := {v | ∃ c : PowerSeries CC, c ≠ 0 ∧ c • v ∈ N}
  zero_mem' := ⟨1, one_ne_zero, by simp⟩
  add_mem' := by
    rintro a b ⟨c, h1, h2⟩ ⟨d, h3, h4⟩
    refine ⟨c * d, mul_ne_zero h1 h3, ?_⟩
    rw [smul_add, mul_smul c d b, mul_comm, mul_smul]
    exact N.add_mem (N.smul_mem _ h2) (N.smul_mem _ h4)
  smul_mem' := by
    rintro a b ⟨c, h1, h2⟩
    exact ⟨c, h1, by rw [smul_comm]; exact N.smul_mem _ h2⟩

theorem sat_div {N : Submodule (PowerSeries CC) (Fin R → PowerSeries CC)} {c : PowerSeries CC} (hc : c ≠ 0)
    {v : Fin R → PowerSeries CC} (hv : c • v ∈ powerSeriesSaturation N) : v ∈ powerSeriesSaturation N := by
  obtain ⟨d, h1, h2⟩ := hv
  exact ⟨d * c, mul_ne_zero h1 hc, by rwa [mul_smul]⟩

theorem sat_E {n : ℕ} {w : Fin n → Fin R → PowerSeries CC} {y : Fin n → CC}
    (hw : ∀ i r, ThetaConnection T (w i) r = (1 + C (y i) * X) * w i r) (c : PowerSeries CC) (x : CC)
    {v : Fin R → PowerSeries CC} (hv : v ∈ powerSeriesSaturation (Submodule.span (PowerSeries CC) (Set.range w))) :
    quotientEigenDefect T c x v ∈ powerSeriesSaturation (Submodule.span (PowerSeries CC) (Set.range w)) := by
  refine Submodule.sub_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ hv)
  obtain ⟨d, h1, h2⟩ := hv
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 h2
  refine ⟨d * d, mul_ne_zero h1 h1, ?_⟩
  rw [← quotientEigenDefect_smul, ← hg, quotientEigenDefect_sum _ hw]
  exact (Submodule.mem_span_range_iff_exists_fun _).2 ⟨_, rfl⟩

structure exponentialProperties (β : (Fin h → ℤ_[p]) → CC) : Prop where
  cl : holomorphicClosureProperties β
  eqv : ∀ (y : CC) (f : PowerSeries CC), f ≠ 0 → Hol β f → Hol β (es y * f) → Eqv β 0 y
  mer : ∀ (y : CC) (f g : PowerSeries CC), g ≠ 0 →
    derivative (R := CC) f * g - f * derivative (R := CC) g = C y * (f * g) → ∃ c : CC, f = C c * es y * g

theorem exponentialProperties.coef (H : exponentialProperties β) {x y k : CC} {c : PowerSeries CC} (hc : c ≠ 0) (h1 : Hol β c)
    (h2 : Hol β (C k * es (x - y) * c)) : k = 0 ∨ Eqv β y x := by
  refine or_iff_not_imp_left.2 fun hk => ?_
  obtain ⟨a, ha⟩ := H.eqv (x - y) (C k * c) (mul_ne_zero (by simpa using hk) hc)
    ((holomorphicSubring H.cl).mul_mem (hol_C₂ H.cl.zero k) h1) (by convert h2 using 1; ring)
  exact ⟨a, by linear_combination ha⟩

theorem eigensection_congr_mod_saturation (H : exponentialProperties β) {n : ℕ} {w : Fin n → Fin R → PowerSeries CC} {y : Fin n → CC}
    (hw : ∀ i r, ThetaConnection T (w i) r = (1 + C (y i) * X) * w i r) {ι : Type} {u : ι → Fin R → PowerSeries CC}
    {xu : ι → CC} (hu : ∀ i r, ThetaConnection T (u i) r = (1 + C (xu i) * X) * u i r) {x : CC} {v : Fin R → PowerSeries CC}
    (hv : eigenDefectOperator T x v ∈ powerSeriesSaturation (Submodule.span (PowerSeries CC) (Set.range w))) (J : Finset ι) :
    ∀ (c : PowerSeries CC) (g : ι → PowerSeries CC), c ≠ 0 → Hol β c → (∀ i, Hol β (g i)) →
      c • v - ∑ i ∈ J, g i • u i ∈ powerSeriesSaturation (Submodule.span (PowerSeries CC) (Set.range w)) →
      ∃ (J' : Finset ι) (k : ι → CC), (∀ i ∈ J', k i = 0 ∨ Eqv β (xu i) x) ∧
        v - ∑ i ∈ J', (C (k i) * es (x - xu i)) • u i ∈ powerSeriesSaturation (Submodule.span (PowerSeries CC) (Set.range w)) := by
  classical
  induction J using Finset.strongInduction with
  | H J ih =>
  intro c g c0 hc hg hm
  let ρ : ι → PowerSeries CC := fun i =>
    X * (derivative (R := CC) (g i) * c - g i * derivative (R := CC) c - C (x - xu i) * (g i * c))
  have hρ : ∀ i, ρ i ∈ holomorphicSubring H.cl := fun i => mul_mem (hol_X H.cl.zero) (sub_mem (sub_mem
    (mul_mem (hol_deriv H.cl (hg i)) hc) (mul_mem (hg i) (hol_deriv H.cl hc)))
    (mul_mem (hol_C₂ H.cl.zero _) ((holomorphicSubring H.cl).mul_mem (hg i) hc)))
  have h1 : ∑ i ∈ J, ρ i • u i ∈ powerSeriesSaturation (Submodule.span (PowerSeries CC) (Set.range w)) := by
    have h2 := sat_E hw c x hm
    rw [quotientEigenDefect_sub, quotientEigenDefect_smul, quotientEigenDefect_sum _ hu] at h2
    have h3 := Submodule.sub_mem _ (Submodule.smul_mem _ (c * c) hv) h2
    rwa [sub_sub_cancel] at h3
  by_cases h0 : ∀ i ∈ J, ρ i = 0
  · have h3 : ∀ i, ∃ k : CC, i ∈ J → g i = C k * es (x - xu i) * c := by
      intro i
      by_cases hi : i ∈ J
      · obtain ⟨k, hk⟩ := H.mer (x - xu i) (g i) c c0
          (sub_eq_zero.1 ((mul_eq_zero.1 (h0 i hi)).resolve_left X_ne_zero))
        exact ⟨k, fun _ => hk⟩
      · exact ⟨0, fun h => absurd h hi⟩
    choose k hk using h3
    refine ⟨J, k, fun i hi => H.coef c0 hc (hk i hi ▸ hg i), sat_div c0 ?_⟩
    rw [smul_sub, Finset.smul_sum]
    convert hm using 2
    exact Finset.sum_congr rfl fun i hi => by rw [smul_smul, hk i hi, mul_comm]
  · push Not at h0
    obtain ⟨j, hj, hj0⟩ := h0
    refine ih (J.erase j) (Finset.erase_ssubset hj) (ρ j * c) (fun i => ρ j * g i - g j * ρ i) (mul_ne_zero hj0 c0)
      ((holomorphicSubring H.cl).mul_mem (hρ j) hc)
      (fun i => (holomorphicSubring H.cl).sub_mem (mul_mem (hρ j) (hg i)) ((holomorphicSubring H.cl).mul_mem (hg j) (hρ i))) ?_
    rw [Finset.sum_erase _ (by simp [mul_comm])]
    convert Submodule.add_mem _ (Submodule.smul_mem _ (ρ j) hm) (Submodule.smul_mem _ (g j) h1) using 1
    simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, smul_sub]
    abel

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CuspSections
