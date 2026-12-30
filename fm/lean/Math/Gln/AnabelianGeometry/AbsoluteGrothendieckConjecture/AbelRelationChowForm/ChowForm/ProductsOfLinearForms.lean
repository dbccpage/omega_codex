import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.ChowForm.LinearForms
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.ChowForm
open MvPolynomial
noncomputable section

theorem lin_prop {Ω : Type} [Field Ω] {n : ℕ} (y y' : Fin n → Ω) (hy : y ≠ 0) (hy' : y' ≠ 0)
    (h : pointLinearForm y ∣ pointLinearForm y') : ∃ la : Ω, y' = la • y := by
  obtain ⟨A, hA⟩ := h
  have h0 : pointLinearForm y' ≠ 0 := (lin_prime y' hy').ne_zero
  have hA0 : A ≠ 0 := by rintro rfl; rw [mul_zero] at hA; exact h0 hA
  have hd := totalDegree_mul_of_isDomain (lin_prime y hy).ne_zero hA0
  rw [← hA, totalDegree_lin y' hy', totalDegree_lin y hy] at hd
  have hA' : A.totalDegree = 0 := by omega
  rw [CompatibilityTheory.MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hA'
  refine ⟨coeff 0 A, funext fun j => ?_⟩
  have := congrArg (coeff (Finsupp.single j 1)) hA
  rw [hA', mul_comm, CompatibilityTheory.MvPolynomial.coeff_C_mul, coeff_pointLinearForm, coeff_pointLinearForm] at this
  rw [this, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem prod_primes_dvd_of_pairwise {R ι : Type} [CommRing R] [IsDomain R] [DecidableEq ι] (s : Finset ι) (f : ι → R)
    (hp : ∀ i ∈ s, Prime (f i)) (hn : ∀ i ∈ s, ∀ j ∈ s, f i ∣ f j → i = j) (F : R)
    (hF : ∀ i ∈ s, f i ∣ F) : ∏ i ∈ s, f i ∣ F := by
  induction s using Finset.induction_on generalizing F with
  | empty => simp
  | insert a s ha ih =>
    have ih' := ih (fun i hi => hp i (Finset.mem_insert_of_mem hi))
      (fun i hi j hj => hn i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)) F
      (fun i hi => hF i (Finset.mem_insert_of_mem hi))
    obtain ⟨Q, hQ⟩ := ih'
    have hpa := hp a (Finset.mem_insert_self a s)
    have hdv : f a ∣ (∏ i ∈ s, f i) * Q := hQ ▸ hF a (Finset.mem_insert_self a s)
    rcases hpa.dvd_or_dvd hdv with h | h
    · exfalso
      obtain ⟨j, hj, hdj⟩ := (hpa.dvd_finsetProd_iff _).mp h
      have := hn a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj) hdj
      exact ha (this ▸ hj)
    · obtain ⟨Q', hQ'⟩ := h
      rw [Finset.prod_insert ha, hQ, hQ']
      exact ⟨Q', by ring⟩

theorem prod_lin_dvd {Ω : Type} [Field Ω] [IsAlgClosed Ω] {n δ : ℕ} (Y : Fin δ → Fin n → Ω)
    (hY : ∀ i, Y i ≠ 0) (hd : ∀ (i i' : Fin δ) (la : Ω), Y i = la • Y i' → i = i')
    (F : MvPolynomial (Fin n) Ω) (hF : ∀ i, ∀ w : Fin n → Ω, ∑ j, w j * Y i j = 0 → eval w F = 0) :
    ∏ i, pointLinearForm (Y i) ∣ F :=
  prod_primes_dvd_of_pairwise _ _ (fun i _ => lin_prime _ (hY i))
    (fun i _ j _ h => by
      obtain ⟨la, hla⟩ := lin_prop _ _ (hY i) (hY j) h
      exact (hd j i la hla).symm)
    F (fun i _ => pointLinearForm_dvd_of_vanishes _ (hY i) F (hF i))

theorem prod_lin_ne_zero {Ω : Type} [Field Ω] {n δ : ℕ} (Y : Fin δ → Fin n → Ω) (hY : ∀ i, Y i ≠ 0) :
    ∏ i, pointLinearForm (Y i) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => (lin_prime _ (hY i)).ne_zero

theorem eval_prod_lin {Ω : Type} [Field Ω] {n δ : ℕ} (c : Ω) (Y : Fin δ → Fin n → Ω) (w : Fin n → Ω) :
    eval w (C c * ∏ i, pointLinearForm (Y i)) = c * ∏ i, ∑ j, w j * Y i j := by
  simp [eval_pointLinearForm]

theorem prod_lin_hyp {Ω : Type} [Field Ω] [IsAlgClosed Ω] {n δ : ℕ} (c : Ω) (hc : c ≠ 0)
    (Y : Fin δ → Fin n → Ω) (hY : ∀ i, Y i ≠ 0) (y : Fin n → Ω) (hy : y ≠ 0)
    (h : ∀ w : Fin n → Ω, ∑ j, w j * y j = 0 → c * ∏ i, ∑ j, w j * Y i j = 0) :
    ∃ i, ∃ la : Ω, y = la • Y i := by
  have hdv := pointLinearForm_dvd_of_vanishes y hy (C c * ∏ i, pointLinearForm (Y i)) (fun w hw => by
    rw [eval_prod_lin]; exact h w hw)
  have hp := lin_prime y hy
  rcases hp.dvd_or_dvd hdv with h1 | h1
  · exfalso; exact hp.not_isUnit (isUnit_of_dvd_unit h1 ((isUnit_iff_ne_zero.mpr hc).map C))
  · obtain ⟨i, -, hi⟩ := (hp.dvd_finsetProd_iff _).mp h1
    obtain ⟨la, hla⟩ := lin_prop _ _ hy (hY i) hi
    have hla0 : la ≠ 0 := by rintro rfl; rw [zero_smul] at hla; exact hY i hla
    exact ⟨i, la⁻¹, by rw [hla, smul_smul, inv_mul_cancel₀ hla0, one_smul]⟩

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.ChowForm
