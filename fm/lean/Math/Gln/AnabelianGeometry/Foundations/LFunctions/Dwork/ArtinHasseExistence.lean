import Gln.AnabelianGeometry.Foundations.Statements.UnramifiedCorrespondence.ArtinHasseSeries
noncomputable section
open Classical PowerSeries
namespace PadicSections.G.FunctionFieldLanglands.DworkTheory.ArtinHasseExponential
variable {R R' : Type} [CommRing R] [CommRing R']
def IsLogDerivativeSeries₂ (F S : R⟦X⟧) : Prop := constantCoeff F = 1 ∧ X * derivative (R := R) F = F * S
theorem cx (F : R⟦X⟧) (n : ℕ) : coeff n (X * derivative (R := R) F) = n * coeff n F := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring
theorem IsLogDerivativeSeries₂.one : IsLogDerivativeSeries₂ (1 : R⟦X⟧) 0 := ⟨by simp, by simp⟩
theorem IsLogDerivativeSeries₂.mul {F S G T : R⟦X⟧} (h : IsLogDerivativeSeries₂ F S) (h' : IsLogDerivativeSeries₂ G T) : IsLogDerivativeSeries₂ (F * G) (S + T) :=
  ⟨by rw [map_mul, h.1, h'.1, one_mul], by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; linear_combination G * h.2 + F * h'.2⟩
theorem IsLogDerivativeSeries₂.prod {ι : Type} (s : Finset ι) {F S : ι → R⟦X⟧} (h : ∀ i, IsLogDerivativeSeries₂ (F i) (S i)) : IsLogDerivativeSeries₂ (∏ i ∈ s, F i) (∑ i ∈ s, S i) := by
  induction s using Finset.induction_on with
  | empty => exact IsLogDerivativeSeries₂.one
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha]; exact (h a).mul ih
theorem IsLogDerivativeSeries₂.pow {F S : R⟦X⟧} (h : IsLogDerivativeSeries₂ F S) (n : ℕ) : IsLogDerivativeSeries₂ (F ^ n) (n * S) := by
  simpa using IsLogDerivativeSeries₂.prod (Finset.range n) fun _ => h
theorem IsLogDerivativeSeries₂.map {F S : R⟦X⟧} (h : IsLogDerivativeSeries₂ F S) (f : R →+* R') : IsLogDerivativeSeries₂ (map f F) (map f S) :=
  ⟨by rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, h.1, map_one], by
    rw [← map_mul, ← h.2]; ext n; rw [cx, coeff_map, coeff_map, cx, map_mul, map_natCast]⟩
theorem IsLogDerivativeSeries₂.logRelation_rescale {F S : R⟦X⟧} (h : IsLogDerivativeSeries₂ F S) (a : R) : IsLogDerivativeSeries₂ (rescale a F) (rescale a S) :=
  ⟨by rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_zero_eq_constantCoeff_apply, h.1]; simp, by
    rw [← map_mul, ← h.2]; ext n; simp only [cx, coeff_rescale]; ring⟩
theorem geo {N : ℕ} (hN : N ≠ 0) : ∃ F : R⟦X⟧, IsLogDerivativeSeries₂ F (N * mk fun m => if N ∣ m ∧ m ≠ 0 then (1 : R) else 0) := by
  let F : R⟦X⟧ := mk fun m => if N ∣ m then 1 else 0
  have h1 : (mk fun m => if N ∣ m ∧ m ≠ 0 then 1 else 0) = F - 1 := by
    ext m; by_cases h : m = 0 <;> simp [F, coeff_one, h]
  have h2 : F - 1 = X ^ N * F := by
    rw [← h1]; ext m
    rw [coeff_X_pow_mul', coeff_mk, coeff_mk]
    by_cases h : N ≤ m
    · rw [if_pos h]; exact if_congr (by rw [Nat.dvd_sub_iff_left h dvd_rfl]; simp; omega) rfl rfl
    · rw [if_neg h, if_neg fun c => h (Nat.le_of_dvd (by omega) c.1)]
  refine ⟨F, by simp [F], ?_⟩
  have h3 := congrArg (derivative (R := R)) h2
  rw [map_sub, derivative_one, Derivation.leibniz, derivative_pow, derivative_X, smul_eq_mul, smul_eq_mul] at h3
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  rw [h1]
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at *
  linear_combination X * F * h3 - (X * derivative (R := R) F + F * ((k + 1 : ℕ) : R⟦X⟧)) * h2
variable (p : ℕ) [hp : Fact p.Prime]
theorem closed : IsClosed {s : ℕ → ℤ_[p] | ∃ F, IsLogDerivativeSeries₂ F (mk s)} := by
  have : IsClosed {x : (ℕ → ℤ_[p]) × (ℕ → ℤ_[p]) | x.1 0 = 1 ∧ ∀ n : ℕ, n * x.1 n = ∑ a ∈ Finset.HasAntidiagonal.antidiagonal n, x.1 a.1 * x.2 a.2} := by
    simp only [Set.setOf_and, Set.setOf_forall]
    exact (isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_iInter fun n => isClosed_eq (by fun_prop) (by fun_prop))
  convert (this.isCompact.image continuous_snd).isClosed
  ext s
  constructor
  · rintro ⟨F, h1, h2⟩
    refine ⟨(fun n => coeff n F, s), ⟨by simpa using h1, fun n => ?_⟩, rfl⟩
    rw [← cx, h2, coeff_mul]; simp
  · rintro ⟨⟨f, s⟩, ⟨h1, h2⟩, rfl⟩
    refine ⟨mk f, by simpa using h1, ?_⟩
    ext1 n
    rw [cx, coeff_mul]; simpa using h2 n
theorem scal (s : ℕ → ℤ_[p]) (h : ∃ F, IsLogDerivativeSeries₂ F (mk s)) (c : ℤ_[p]) : ∃ F, IsLogDerivativeSeries₂ F (mk (c • s)) := by
  refine PadicInt.denseRange_natCast.induction_on (p := fun c => ∃ F, IsLogDerivativeSeries₂ F (mk (c • s))) c ((closed p).preimage (f := fun c : ℤ_[p] => c • s) (by fun_prop)) fun n => ?_
  obtain ⟨F, hF⟩ := h
  refine ⟨_, (hF.pow n).1, ?_⟩
  rw [(hF.pow n).2, ← nsmul_eq_mul]; congr 1
theorem ex (s : ℕ → ℤ_[p]) (h0 : s 0 = 0) (hs : ∀ m, s (p * m) = s m) : ∃ F, IsLogDerivativeSeries₂ F (mk s) := by
  have : ∀ N, ∃ t : ℕ → ℤ_[p], (∃ F, IsLogDerivativeSeries₂ F (mk t)) ∧ (∀ m, t (p * m) = t m) ∧ ∀ m ≤ N, t m = s m := fun N => by
    induction N with
    | zero => exact ⟨0, ⟨1, by convert IsLogDerivativeSeries₂.one; ext; simp⟩, by simp, by simp [h0]⟩
    | succ N ih =>
      obtain ⟨t, ⟨F, h1⟩, h2, h3⟩ := ih
      by_cases hd : p ∣ N + 1
      · refine ⟨t, ⟨F, h1⟩, h2, fun m hm => ?_⟩
        rcases hm.eq_or_lt with rfl | h
        · obtain ⟨k, hk⟩ := hd
          have := hp.out.two_le
          rw [hk, hs, h2, h3 k (by nlinarith)]
        · exact h3 m (by omega)
      have hc := hp.out.coprime_iff_not_dvd.2 hd
      obtain ⟨v, hv⟩ := (PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 hc)).exists_left_inv
      obtain ⟨G, hG⟩ := scal p (fun m => (N + 1 : ℕ) * if (N + 1) ∣ m ∧ m ≠ 0 then 1 else 0) (by
        convert geo (R := ℤ_[p]) N.succ_ne_zero
        ext1 m; rw [← nsmul_eq_mul, map_nsmul]; simp) ((s (N + 1) - t (N + 1)) * v)
      refine ⟨t + _, ⟨_, by convert h1.mul hG; ext1 m; simp only [map_add, coeff_mk]; rfl⟩, fun m => ?_, fun m hm => ?_⟩
      · simp [h2, hc.symm.dvd_mul_left, hp.out.ne_zero]
      · rcases hm.eq_or_lt with rfl | h
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [if_pos ⟨dvd_rfl, by omega⟩]
          linear_combination (s (N + 1) - t (N + 1)) * hv
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [if_neg fun c => by have := Nat.le_of_dvd (by omega) c.1; omega, h3 m (by omega)]; simp
  choose t h1 h2 h3 using this
  change s ∈ {s : ℕ → ℤ_[p] | ∃ F, IsLogDerivativeSeries₂ F (mk s)}
  refine (closed p).mem_of_tendsto (b := Filter.atTop) (f := t) (tendsto_pi_nhds.2 fun m => tendsto_const_nhds.congr' ?_) (Filter.Eventually.of_forall h1)
  exact (Filter.eventually_ge_atTop m).mono fun N h => (h3 N m h).symm
theorem exists_artinHasse : ∃ E : ℤ_[p]⟦X⟧, IsArtinHasseSeries p E := by
  refine ex p _ (if_neg fun ⟨i, h⟩ => pow_ne_zero i hp.out.ne_zero h.symm) fun m => if_congr ⟨fun ⟨i, h⟩ => ?_, fun ⟨i, h⟩ => ⟨i + 1, by rw [h, pow_succ']⟩⟩ rfl rfl
  exact ((Nat.dvd_prime_pow hp.out).1 (Dvd.intro_left _ h)).imp fun _ h => h.2
end PadicSections.G.FunctionFieldLanglands.DworkTheory.ArtinHasseExponential
