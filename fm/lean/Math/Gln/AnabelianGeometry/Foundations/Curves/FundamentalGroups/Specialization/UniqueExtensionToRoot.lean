import Mathlib

noncomputable section

open Polynomial

namespace PadicSections
namespace K
namespace RootUniqueValuationExtension

variable {K N : Type} [Field K] [Field N] [Algebra K N]

def incl (V : ValuationSubring K) (V' : ValuationSubring N)
    (hV' : V'.comap (algebraMap K N) = V) : V →+* V' where
  toFun v := ⟨algebraMap K N v, by
    have : (v : K) ∈ V'.comap (algebraMap K N) := by rw [hV']; exact v.2
    exact this⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

theorem incl_local (V : ValuationSubring K) (V' : ValuationSubring N)
    (hV' : V'.comap (algebraMap K N) = V) : IsLocalHom (incl V V' hV') := by
  constructor
  intro a ha
  rw [ValuationSubring.valuation_eq_one_iff] at ha ⊢
  have key : ∀ x : K, V'.valuation (algebraMap K N x) ≤ 1 ↔ V.valuation x ≤ 1 := by
    intro x
    rw [ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff, ← hV']
    rfl
  have ha' : V'.valuation (algebraMap K N (a : K)) = 1 := ha
  by_cases h0 : (a : K) = 0
  · rw [h0] at ha'; simp at ha'
  have hinv : V'.valuation (algebraMap K N ((a : K)⁻¹)) = 1 := by
    rw [map_inv₀, map_inv₀, ha', inv_one]
  have h1 : V.valuation (a : K) ≤ 1 := ValuationSubring.valuation_le_one V a
  have h2 : V.valuation ((a : K)⁻¹) ≤ 1 := (key _).1 (le_of_eq hinv)
  rw [map_inv₀] at h2
  have h3 : 1 ≤ V.valuation (a : K) := by
    by_contra hc
    push Not at hc
    have hpos : V.valuation (a : K) ≠ 0 := by simpa using h0
    have := one_lt_inv_iff₀.mpr ⟨pos_iff_ne_zero.mpr hpos, hc⟩
    exact absurd h2 (not_le.mpr this)
  exact le_antisymm h1 h3

theorem res_rel (p : ℕ) (hp : p.Prime) (V : ValuationSubring K) (h : K)
    (hres : ∀ u ∈ V, V.valuation (h - u ^ p) = 1) (w : N) (hw : w ^ p = algebraMap K N h)
    (V' : ValuationSubring N) (hV' : V'.comap (algebraMap K N) = V)
    (b : Fin p → K) (hb : ∀ i, b i ∈ V) (j : Fin p) (hj : b j = 1)
    (hz : V'.valuation (∑ i, algebraMap K N (b i) * w ^ (i : ℕ)) < 1) : False := by
  have := incl_local V V' hV'
  have hhV : h ∈ V := by
    have := hres 0 V.zero_mem
    rw [zero_pow hp.ne_zero, sub_zero] at this
    exact (ValuationSubring.valuation_le_one_iff V h).1 (le_of_eq this)
  have hwV : w ∈ V' := by
    have hh' : algebraMap K N h ∈ V' := (incl V V' hV' ⟨h, hhV⟩).2
    rw [← hw] at hh'
    rw [← ValuationSubring.valuation_le_one_iff] at hh' ⊢
    rw [map_pow] at hh'
    by_contra hc
    push Not at hc
    exact absurd hh' (not_le.mpr (one_lt_pow₀ hc hp.ne_zero))
  let φ := IsLocalRing.ResidueField.map (incl V V' hV')
  let _ : Algebra (IsLocalRing.ResidueField V) (IsLocalRing.ResidueField V') := φ.toAlgebra
  set wb := IsLocalRing.residue V' ⟨w, hwV⟩ with hwb
  set hb' := IsLocalRing.residue V ⟨h, hhV⟩ with hhb
  have hirr : Irreducible (X ^ p - C hb') := by
    apply X_pow_sub_C_irreducible_of_prime hp
    intro c hc
    obtain ⟨u, rfl⟩ := IsLocalRing.residue_surjective c
    have hm : (⟨h, hhV⟩ - u ^ p : V) ∈ IsLocalRing.maximalIdeal V := by
      rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_pow, hc, sub_self]
    rw [ValuationSubring.valuation_lt_one_iff] at hm
    have := hres u u.2
    have e : ((⟨h, hhV⟩ - u ^ p : V) : K) = h - (u : K) ^ p := by simp
    rw [e, this] at hm
    exact lt_irrefl _ hm
  have hroot : aeval wb (X ^ p - C hb') = 0 := by
    have e1 : (⟨w, hwV⟩ : V') ^ p = incl V V' hV' ⟨h, hhV⟩ := by
      ext; simp [incl, hw]
    simp only [map_sub, map_pow, aeval_X, aeval_C]
    rw [hwb, ← map_pow, e1, hhb]
    change _ - φ _ = 0
    rw [IsLocalRing.ResidueField.map_residue, sub_self]
  have hmin : minpoly (IsLocalRing.ResidueField V) wb = X ^ p - C hb' :=
    (minpoly.eq_of_irreducible_of_monic hirr hroot (monic_X_pow_sub_C _ hp.ne_zero)).symm
  let Q : (IsLocalRing.ResidueField V)[X] :=
    ∑ i : Fin p, C (IsLocalRing.residue V ⟨b i, hb i⟩) * X ^ (i : ℕ)
  have hQc : Q.coeff j = 1 := by
    simp only [Q, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    rw [Finset.sum_eq_single j]
    · simp [hj]
      exact map_one _
    · intro i _ hij
      have : (j : ℕ) ≠ i := fun e => hij (Fin.ext e).symm
      simp [this]
    · simp
  have hQ0 : Q ≠ 0 := by
    intro e
    rw [e, coeff_zero] at hQc
    exact zero_ne_one hQc
  have hQdeg : Q.degree < p := by
    apply lt_of_le_of_lt (degree_sum_le _ _)
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro i _
    apply lt_of_le_of_lt (degree_C_mul_X_pow_le _ _)
    exact_mod_cast i.2
  have hQroot : aeval wb Q = 0 := by
    let z : V' := ∑ i : Fin p, incl V V' hV' ⟨b i, hb i⟩ * ⟨w, hwV⟩ ^ (i : ℕ)
    have hzval : (z : N) = ∑ i, algebraMap K N (b i) * w ^ (i : ℕ) := by
      simp [z, incl]
    have hzm : z ∈ IsLocalRing.maximalIdeal V' := by
      rw [ValuationSubring.valuation_lt_one_iff, hzval]; exact hz
    rw [← IsLocalRing.residue_eq_zero_iff] at hzm
    rw [← hzm]
    simp only [Q, map_sum, map_mul, map_pow, aeval_C, aeval_X, z]
    apply Finset.sum_congr rfl
    intro i _
    change φ _ * wb ^ _ = _
    rw [IsLocalRing.ResidueField.map_residue]
  have := minpoly.degree_le_of_ne_zero (IsLocalRing.ResidueField V) wb hQ0 hQroot
  rw [hmin, degree_X_pow_sub_C hp.pos] at this
  exact absurd (lt_of_le_of_lt this hQdeg) (lt_irrefl _)

theorem mem_iff (p : ℕ) (hp : p.Prime) (V : ValuationSubring K) (h : K)
    (hres : ∀ u ∈ V, V.valuation (h - u ^ p) = 1) (w : N) (hw : w ^ p = algebraMap K N h)
    (V' : ValuationSubring N) (hV' : V'.comap (algebraMap K N) = V) (a : Fin p → K) :
    (∑ i, algebraMap K N (a i) * w ^ (i : ℕ)) ∈ V' ↔ ∀ i, a i ∈ V := by
  have key : ∀ x : K, algebraMap K N x ∈ V' ↔ x ∈ V := fun x => by rw [← hV']; rfl
  have hhV : h ∈ V := by
    have := hres 0 V.zero_mem
    rw [zero_pow hp.ne_zero, sub_zero] at this
    exact (ValuationSubring.valuation_le_one_iff V h).1 (le_of_eq this)
  have hwV : w ∈ V' := by
    have hh' : algebraMap K N h ∈ V' := (key h).2 hhV
    rw [← hw] at hh'
    rw [← ValuationSubring.valuation_le_one_iff] at hh' ⊢
    rw [map_pow] at hh'
    by_contra hc
    push Not at hc
    exact absurd hh' (not_le.mpr (one_lt_pow₀ hc hp.ne_zero))
  constructor
  · intro hz
    by_contra hc
    push Not at hc
    obtain ⟨i₀, hi₀⟩ := hc
    have hne : (Finset.univ : Finset (Fin p)).Nonempty := ⟨i₀, Finset.mem_univ _⟩
    obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => V.valuation (a i)) hne
    have hi₀' : 1 < V.valuation (a i₀) := by
      rw [← ValuationSubring.valuation_le_one_iff] at hi₀
      exact not_le.mp hi₀
    have hj1 : 1 < V.valuation (a j) := lt_of_lt_of_le hi₀' (hj i₀ (Finset.mem_univ _))
    have haj0 : a j ≠ 0 := by
      intro e; rw [e, map_zero] at hj1; exact absurd hj1 (not_lt.mpr zero_le)
    let b : Fin p → K := fun i => a i / a j
    have hb : ∀ i, b i ∈ V := by
      intro i
      rw [← ValuationSubring.valuation_le_one_iff]
      simp only [b, map_div₀]
      rw [div_le_one₀ (lt_trans zero_lt_one hj1)]
      exact hj i (Finset.mem_univ _)
    have hbj : b j = 1 := div_self haj0
    apply res_rel p hp V h hres w hw V' hV' b hb j hbj
    have e : (∑ i, algebraMap K N (b i) * w ^ (i : ℕ)) =
        (∑ i, algebraMap K N (a i) * w ^ (i : ℕ)) * (algebraMap K N (a j))⁻¹ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      simp only [b, map_div₀]
      ring
    rw [e, map_mul, map_inv₀]
    have h1 : V'.valuation (∑ i, algebraMap K N (a i) * w ^ (i : ℕ)) ≤ 1 :=
      (ValuationSubring.valuation_le_one_iff _ _).2 hz
    have h2 : 1 < V'.valuation (algebraMap K N (a j)) := by
      have : algebraMap K N (a j) ∉ V' := by
        rw [key]; intro hm
        rw [← ValuationSubring.valuation_le_one_iff] at hm
        exact absurd hm (not_le.mpr hj1)
      rw [← ValuationSubring.valuation_le_one_iff] at this
      exact not_le.mp this
    calc V'.valuation (∑ i, algebraMap K N (a i) * w ^ (i : ℕ)) *
          (V'.valuation (algebraMap K N (a j)))⁻¹
        ≤ 1 * (V'.valuation (algebraMap K N (a j)))⁻¹ := by gcongr
      _ < 1 := by rw [one_mul]; exact inv_lt_one_of_one_lt₀ h2
  · intro ha
    apply V'.sum_mem
    intro i _
    exact V'.mul_mem _ _ ((key _).2 (ha i)) (V'.pow_mem hwV _)

theorem repr (p : ℕ) (hp : 0 < p) (h : K) (w : N) (hw : w ^ p = algebraMap K N h)
    (z : N) (hz : z ∈ IntermediateField.adjoin K ({w} : Set N)) :
    ∃ a : Fin p → K, z = ∑ i, algebraMap K N (a i) * w ^ (i : ℕ) := by
  have hmon : (X ^ p - C h : K[X]).Monic := monic_X_pow_sub_C h hp.ne'
  have hroot : aeval w (X ^ p - C h : K[X]) = 0 := by simp [hw]
  have hint : IsIntegral K w := ⟨_, hmon, by rw [← aeval_def]; exact hroot⟩
  have hz' : z ∈ Algebra.adjoin K ({w} : Set N) := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic]
    exact hz
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hz'
  obtain ⟨P, rfl⟩ := hz'
  refine ⟨fun i => (P %ₘ (X ^ p - C h)).coeff i, ?_⟩
  change aeval w P = _
  rw [← aeval_modByMonic_eq_self_of_root hroot]
  have hdeg : (P %ₘ (X ^ p - C h)).natDegree < p := by
    have h1 := natDegree_modByMonic_lt P hmon (by
      intro e
      have := congrArg natDegree e
      rw [natDegree_X_pow_sub_C, natDegree_one] at this
      omega)
    rwa [natDegree_X_pow_sub_C] at h1
  rw [aeval_eq_sum_range' hdeg, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [Algebra.smul_def]

theorem uniq (p : ℕ) (hp : p.Prime) (V : ValuationSubring K) (h : K)
    (hres : ∀ u ∈ V, V.valuation (h - u ^ p) = 1) (w : N) (hw : w ^ p = algebraMap K N h)
    (V₁ V₂ : ValuationSubring N) (h₁ : V₁.comap (algebraMap K N) = V)
    (h₂ : V₂.comap (algebraMap K N) = V) (z : N)
    (hz : z ∈ IntermediateField.adjoin K ({w} : Set N)) : z ∈ V₁ ↔ z ∈ V₂ := by
  obtain ⟨a, rfl⟩ := repr p hp.pos h w hw z hz
  rw [mem_iff p hp V h hres w hw V₁ h₁, mem_iff p hp V h hres w hw V₂ h₂]

end RootUniqueValuationExtension
end K
end PadicSections

end
