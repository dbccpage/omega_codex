import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.KummerExtensions.ValueByOrder

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.L0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

open Polynomial

theorem val_sum_eq {M Γ : Type*} [Field M] [LinearOrderedCommGroupWithZero Γ] (v : Valuation M Γ)
    {ι : Type*} [Fintype ι] (T T' : ι → M) (hT : ∀ i, v (T' i) = v (T i))
    (hd : ∀ i j, i ≠ j → T i ≠ 0 → T j ≠ 0 → v (T i) ≠ v (T j)) :
    v (∑ i, T' i) = v (∑ i, T i) := by
  classical
  by_cases h0 : ∀ i, T i = 0
  · have h0' : ∀ i, T' i = 0 := fun i => by
      have := hT i
      rw [h0 i, map_zero, Valuation.zero_iff] at this
      exact this
    simp [h0, h0']
  push_neg at h0
  obtain ⟨j0, hj0⟩ := h0
  obtain ⟨i0, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => v (T i)) ⟨j0, Finset.mem_univ _⟩
  have hpos : v (T i0) ≠ 0 := by
    intro h
    have := hmax j0 (Finset.mem_univ _)
    rw [h] at this
    exact hj0 ((Valuation.zero_iff v).1 (le_antisymm this zero_le))
  have hlt : ∀ i ∈ Finset.univ \ {i0}, v (T i) < v (T i0) := by
    intro i hi
    have hne : i ≠ i0 := by simpa using hi
    refine lt_of_le_of_ne (hmax i (Finset.mem_univ _)) ?_
    by_cases hTi : T i = 0
    · rw [hTi, map_zero]; exact Ne.symm hpos
    · exact hd i i0 hne hTi (fun h => hpos (by rw [h, map_zero]))
  rw [Valuation.map_sum_eq_of_lt v (Finset.mem_univ i0) hlt,
    Valuation.map_sum_eq_of_lt v (Finset.mem_univ i0) (fun i hi => by rw [hT, hT]; exact hlt i hi), hT]

theorem valuation_eq_one_of_pow_eq_one₃ {M Γ : Type*} [Field M] [LinearOrderedCommGroupWithZero Γ] (v : Valuation M Γ)
    {n : ℕ} (hn : n ≠ 0) {ξ : M} (hξ : ξ ^ n = 1) : v ξ = 1 := by
  have h1 : v ξ ^ n = 1 := by rw [← map_pow, hξ, map_one]
  rcases lt_trichotomy (v ξ) 1 with h | h | h
  · exact absurd h1 (ne_of_lt (pow_lt_one₀ zero_le h hn))
  · exact h
  · exact absurd h1 (ne_of_gt (one_lt_pow₀ h hn))

theorem valuation_conj_eq_on_adjoin {O : ValuationSubring (RatFuncAlgClosure p)} {a : Option (Qb p)} (hO : IsPlaceOverPoint₃ p O a) {r : RatFuncAlgClosure p}
    (hr0 : r ≠ 0) {F : RatFunc (Qb p)} (hF : algebraMap (RatFunc (Qb p)) (RatFuncAlgClosure p) F = r ^ p)
    (hm : ¬ (p : ℤ) ∣ lineOrd p a F) (γ : RatFuncAbsGaloisGroup p) {ξ : RatFuncAlgClosure p} (hξ : ξ ^ p = 1) (hγ : γ r = ξ * r)
    {x : RatFuncAlgClosure p} (hx : x ∈ IntermediateField.adjoin (RatFunc (Qb p)) {r}) :
    O.valuation (γ x) = O.valuation x := by
  set v := O.valuation
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have hF0 : F ≠ 0 := by
    rintro rfl
    rw [map_zero] at hF
    exact hr0 (pow_eq_zero_iff hp0 |>.1 hF.symm)
  set m := lineOrd p a F
  set u := v (un p a)
  have hvF := valuation_algebraMap_eq_uniformizer_pow p hO hF0
  have hm0 : m ≠ 0 := fun h => hm (h ▸ dvd_zero _)
  have hu0 : u ≠ 0 := by
    intro h
    have h1 : O.valuation (algebraMap (RatFunc (Qb p)) (RatFuncAlgClosure p) F) ≠ 0 :=
      (_root_.map_ne_zero _).2 (by rw [hF]; exact pow_ne_zero _ hr0)
    rw [hvF] at h1
    exact h1 (by change u ^ m = 0; rw [h, zero_zpow m hm0])
  have hu1 : u < 1 := hO.2
  have hupos : 0 < u := lt_of_le_of_ne zero_le (Ne.symm hu0)
  have hinj := zpow_right_injective₀ hupos (ne_of_lt hu1)
  have hvr : v r ^ p = u ^ m := by
    show O.valuation r ^ p = O.valuation (un p a) ^ lineOrd p a F
    rw [← map_pow, ← hF, hvF]
  have hint : IsIntegral (RatFunc (Qb p)) r :=
    ⟨X ^ p - C F, monic_X_pow_sub_C F hp0, by
      rw [eval₂_sub, eval₂_X_pow, eval₂_C, hF, sub_self]⟩
  set L := IntermediateField.adjoin (RatFunc (Qb p)) {r}
  set pb := IntermediateField.adjoin.powerBasis hint
  have hdim : pb.dim ≤ p := by
    rw [IntermediateField.adjoin.powerBasis_dim]
    have := minpoly.min (RatFunc (Qb p)) r (monic_X_pow_sub_C F hp0) (by
      rw [map_sub, map_pow, aeval_X, aeval_C, hF, sub_self])
    have h2 := natDegree_le_natDegree this
    rwa [natDegree_X_pow_sub_C] at h2
  set y : L := ⟨x, hx⟩
  set c := pb.basis.repr y
  have hgen : (L.val pb.gen) = r := by
    rw [IntermediateField.adjoin.powerBasis_gen]; rfl
  have hxe : x = ∑ i : Fin pb.dim, algebraMap (RatFunc (Qb p)) (RatFuncAlgClosure p) (c i) * r ^ (i : ℕ) := by
    have h : L.val y = L.val (∑ i, c i • pb.basis i) := by rw [pb.basis.sum_repr y]
    rw [map_sum] at h
    refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, pb.basis_eq_pow, map_pow, hgen]
  have hgx : γ x = ∑ i : Fin pb.dim, algebraMap (RatFunc (Qb p)) (RatFuncAlgClosure p) (c i) * (ξ * r) ^ (i : ℕ) := by
    rw [hxe, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, AlgEquiv.commutes, hγ]
  rw [hgx, hxe]
  have hvξ : v ξ = 1 := valuation_eq_one_of_pow_eq_one₃ v hp0 hξ
  refine val_sum_eq v _ _ (fun i => by rw [map_mul, map_mul, map_pow, map_pow, map_mul, hvξ, one_mul]) ?_
  intro i j hij hTi hTj heq
  have hci : c i ≠ 0 := fun h => hTi (by rw [h, map_zero, zero_mul])
  have hcj : c j ≠ 0 := fun h => hTj (by rw [h, map_zero, zero_mul])
  rw [map_mul, map_mul, map_pow, map_pow, valuation_algebraMap_eq_uniformizer_pow p hO hci, valuation_algebraMap_eq_uniformizer_pow p hO hcj] at heq
  have h2 := congrArg (· ^ p) heq
  simp only [mul_pow] at h2
  rw [← pow_mul, ← pow_mul, mul_comm (i : ℕ) p, mul_comm (j : ℕ) p, pow_mul, pow_mul, hvr] at h2
  have key : ∀ (e : ℤ) (n : ℕ), (u ^ e) ^ p * (u ^ m) ^ n = u ^ (e * p + m * n) := by
    intro e n
    rw [zpow_add₀ hu0, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
  change (u ^ _) ^ p * _ = (u ^ _) ^ p * _ at h2
  rw [key, key] at h2
  have h3 := hinj h2
  have h4 : (p : ℤ) ∣ m * ((j : ℕ) - (i : ℕ) : ℤ) := ⟨lineOrd p a (c i) - lineOrd p a (c j), by
    linear_combination -h3⟩
  rcases hpp.dvd_or_dvd h4 with h5 | h5
  · exact hm h5
  · have hlt : |((j : ℕ) - (i : ℕ) : ℤ)| < p := by
      rw [abs_lt]; constructor <;> omega
    have := Int.eq_zero_of_abs_lt_dvd h5 hlt
    exact hij (Fin.ext (by omega))

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
