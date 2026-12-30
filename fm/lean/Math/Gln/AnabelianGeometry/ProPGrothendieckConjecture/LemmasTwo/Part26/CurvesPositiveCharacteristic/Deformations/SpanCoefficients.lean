import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part06

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open MvPowerSeries Matrix
open scoped Classical

theorem w_span {k σ : Type} [CommRing k] (S : Finset σ) : ∀ f : MvPowerSeries σ k,
    (∀ m : σ →₀ ℕ, (∀ s ∈ S, m s = 0) → coeff m f = 0) → f ∈ Ideal.span (Set.range X) := by
  induction S using Finset.induction_on with
  | empty => intro f h; have : f = 0 := by ext m; simpa using h m (by simp)
             simp [this]
  | insert s S _ ih =>
    intro f h
    let f2 : MvPowerSeries σ k := fun m => if m s = 0 then coeff m f else 0
    have e : ∀ m, coeff m f2 = if m s = 0 then coeff m f else 0 := fun _ => rfl
    have h2 : f2 ∈ Ideal.span (Set.range X) := ih f2 fun m hm => by
      rw [e]; split_ifs with a
      · exact h m (by simpa [a] using hm)
      · rfl
    obtain ⟨c, hc⟩ : (X s : MvPowerSeries σ k) ∣ f - f2 := X_dvd_iff.2 fun m hm => by simp [e, hm]
    have : f = X s * c + f2 := by rw [← hc]; ring
    rw [this]
    exact add_mem (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨s, rfl⟩)) h2

theorem w_van {k σ : Type} [CommRing k] (T : Set σ) (m : σ →₀ ℕ) (hm : ∀ s ∈ T, m s = 0) (f : MvPowerSeries σ k)
    (hf : f ∈ Ideal.span (X '' T)) : ∀ c, coeff m (f * c) = 0 := by
  induction hf using Submodule.span_induction with
  | mem x h => obtain ⟨s, hs, rfl⟩ := h; exact fun c => X_dvd_iff.1 (dvd_mul_right _ _) m (hm s hs)
  | zero => simp
  | add x y _ _ a b => intro c; simp [add_mul, a, b]
  | smul a x _ b => intro c; rw [smul_eq_mul, mul_comm a, mul_assoc]; exact b _

theorem w_coef {k σ : Type} [CommRing k] (N : ℕ) : ∀ (n : ℕ) (ι : Fin n → σ) (M : Matrix (Fin n) (Fin n) (MvPowerSeries σ k)),
    Function.Injective ι → (∀ j, ((fun i => X (ι i)) ᵥ* M) j - X (ι j) ^ (N + 1) ∈ Ideal.span (X '' (Set.range ι)ᶜ)) →
    coeff (∑ i, Finsupp.single (ι i) N) M.det = 1 := by
  intro n
  induction n with
  | zero => intro ι M _ _; simp
  | succ n ih =>
    intro ι M hι h
    have h1 := ih (fun i => ι i.succ) (M.submatrix Fin.succ Fin.succ) (hι.comp (Fin.succ_injective n)) fun j => by
      have a := h j.succ
      have b : Ideal.span (X '' (Set.range ι)ᶜ) ≤ Ideal.span ((X : σ → MvPowerSeries σ k) '' (Set.range fun i : Fin n => ι i.succ)ᶜ) :=
        Ideal.span_mono (Set.image_mono (Set.compl_subset_compl.2 (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩)))
      have c : X (ι 0) * M 0 j.succ ∈ Ideal.span ((X : σ → MvPowerSeries σ k) '' (Set.range fun i : Fin n => ι i.succ)ᶜ) :=
        Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨ι 0, by rintro ⟨i, e⟩; exact Fin.succ_ne_zero i (hι e), rfl⟩)
      convert sub_mem (b a) c using 1
      simp only [vecMul, dotProduct, Fin.sum_univ_succ, submatrix_apply]; ring
    have h2 : X (ι 0) * M.det = ∑ j, ((fun i => X (ι i)) ᵥ* M) j * M.adjugate j 0 := by
      have := congrFun (vecMul_vecMul (fun i => (X (ι i) : MvPowerSeries σ k)) M M.adjugate) 0
      rw [mul_adjugate, vecMul_smul, vecMul_one] at this
      simp only [Pi.smul_apply, smul_eq_mul] at this
      rw [mul_comm, ← this]; rfl
    let m : σ →₀ ℕ := Finsupp.single (ι 0) (N + 1) + ∑ i : Fin n, Finsupp.single (ι i.succ) N
    have hm : m = Finsupp.single (ι 0) 1 + ∑ i, Finsupp.single (ι i) N := by
      simp only [m, Fin.sum_univ_succ, Finsupp.single_add]; abel
    have h3 : ∀ j, coeff m (((fun i => X (ι i)) ᵥ* M) j * M.adjugate j 0) = coeff m (X (ι j) ^ (N + 1) * M.adjugate j 0) := fun j => by
      rw [← sub_eq_zero, ← map_sub, ← sub_mul]
      refine w_van _ m (fun s hs => ?_) _ (h j) _
      have : ∀ i, ι i ≠ s := fun i e => hs ⟨i, e⟩
      simp [m, Finsupp.single_apply, this]
    have h4 := congrArg (coeff m) h2
    rw [map_sum, Finset.sum_congr rfl fun j _ => h3 j, Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero, X_pow_eq, X_def] at h4
    · rw [coeff_add_monomial_mul, adjugate_fin_succ_eq_det_submatrix] at h4
      rw [hm, coeff_add_monomial_mul] at h4
      simpa [h1] using h4
    · intro j _
      refine X_pow_dvd_iff.1 (dvd_mul_right _ _) m ?_
      simp [m, Finsupp.single_apply, hι.eq_iff, (Fin.succ_ne_zero j).symm]

theorem w_holds : W := by
  intro k _ g x A hx hy h0
  have a : ∀ j, ∃ c : Fin g → MvPowerSeries (Fin g) k, ∑ i, c i * X i = x j := fun j => by
    refine Ideal.mem_span_range_iff_exists_fun.1 (w_span Finset.univ _ fun m hm => ?_)
    obtain rfl : m = 0 := by ext s; simpa using hm s (by simp)
    have : x j ∈ IsLocalRing.maximalIdeal _ := hx ▸ Ideal.subset_span ⟨j, rfl⟩
    simpa [isUnit_iff_constantCoeff] using this
  have b : ∀ j, ∃ n, (X j : MvPowerSeries (Fin g) k) ^ n ∈ Ideal.span (Set.range (x ᵥ* A)) := fun j =>
    hy (by simp [isUnit_iff_constantCoeff])
  choose C hC using a
  choose n hn using b
  have c : ∀ j, ∃ c : Fin g → MvPowerSeries (Fin g) k, ∑ i, c i * (x ᵥ* A) i = X j ^ (∑ i, n i + 1) := fun j =>
    Ideal.mem_span_range_iff_exists_fun.1 (Ideal.pow_mem_of_pow_mem _ (hn j)
      ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans (Nat.le_succ _)))
  choose B hB using c
  have e : (fun i => X i) ᵥ* (of C)ᵀ = x := by ext1 j; simp [← hC j, vecMul, dotProduct, mul_comm]
  have := w_coef (∑ i, n i) g id ((of C)ᵀ * A * (of B)ᵀ) Function.injective_id fun j => by
    simp only [id, ← vecMul_vecMul, e, ← hB j]
    simp [vecMul_transpose, mulVec, dotProduct]
  simp [h0] at this

end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
