import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupPTorsion

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section

theorem exists_inv_pow_eq_pow_mul_pow_prime (p : ℕ) [Fact p.Prime] {K : Type} [Field K] (f : K) (hf : f ≠ 0) (e : ℕ) :
    ∃ (ρ : Fin p) (h : K), h ≠ 0 ∧ (f ^ e)⁻¹ = f ^ (ρ : ℕ) * h ^ p := by
  have hp := (Fact.out : p.Prime).pos
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  refine ⟨⟨q * e % (q + 1), Nat.mod_lt _ hp⟩, f ^ (q * e / (q + 1)) / f ^ e,
    div_ne_zero (pow_ne_zero _ hf) (pow_ne_zero _ hf), ?_⟩
  have h1 := Nat.mod_add_div (q * e) (q + 1)
  have hE : e * (q + 1) = (q * e % (q + 1) + q * e / (q + 1) * (q + 1)) + e := by nlinarith [h1]
  simp only
  rw [div_pow, ← pow_mul, ← pow_mul, hE, pow_add, pow_add]
  field_simp

theorem exists_eq_prod_pow_mul_pow_prime (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {r : ℕ} (f : Fin r → K) (hf : AbsoluteGrothendieck.ClassGroupPTorsion.Ind p f)
    (u : K) (hu : u ≠ 0) (hn : ¬ AbsoluteGrothendieck.ClassGroupPTorsion.Ind p (Fin.snoc f u : Fin (r + 1) → K)) :
    ∃ (ρ : Fin r → Fin p) (h : K), h ≠ 0 ∧ u = (∏ i, f i ^ (ρ i : ℕ)) * h ^ p := by
  have hp := (Fact.out : p.Prime)
  have hnz : ∀ i, (Fin.snoc f u : Fin (r + 1) → K) i ≠ 0 := fun i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using hu
    · simpa using hf.1 j
  unfold AbsoluteGrothendieck.ClassGroupPTorsion.Ind at hn
  push Not at hn
  obtain ⟨a, ⟨g, hg⟩, i0, hi0⟩ := hn hnz
  rw [Fin.prod_univ_castSucc] at hg
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at hg
  have hX : ∏ i, f i ^ a (Fin.castSucc i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hf.1 i)
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.ne_zero] at hg
    exact mul_ne_zero hX (pow_ne_zero _ hu) hg
  by_cases hpa : p ∣ a (Fin.last r)
  · exfalso
    obtain ⟨b, hb⟩ := hpa
    have h1 : ∏ i, f i ^ a (Fin.castSucc i) = (g / u ^ b) ^ p := by
      rw [div_pow, ← hg, hb, ← pow_mul, mul_comm p b]
      field_simp
    have h2 := hf.2 _ ⟨_, h1⟩
    revert hi0
    refine Fin.lastCases ?_ (fun j => ?_) i0
    · exact fun h => h ⟨b, hb⟩
    · exact fun h => h (h2 j)
  obtain ⟨c, -, hc⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpa).symm hp.one_lt
  obtain ⟨m, hm⟩ : ∃ m, a (Fin.last r) * c = p * m + 1 :=
    ⟨_, by have := Nat.div_add_mod (a (Fin.last r) * c) p; rw [hc] at this; exact this.symm⟩
  have hg' : (∏ i, f i ^ (a (Fin.castSucc i) * c)) * u * (u ^ m) ^ p = (g ^ c) ^ p := by
    have h3 := congrArg (· ^ c) hg
    simp only [← Finset.prod_pow, mul_pow, ← pow_mul] at h3
    rw [hm] at h3
    rw [← pow_mul, ← pow_mul, mul_comm c p, ← h3, pow_add, pow_one, mul_comm m p]
    ring
  choose ρ hh hh0 hρ using fun i => exists_inv_pow_eq_pow_mul_pow_prime p (f i) (hf.1 i) (a (Fin.castSucc i) * c)
  refine ⟨ρ, g ^ c / u ^ m * ∏ i, hh i, mul_ne_zero (div_ne_zero (pow_ne_zero _ hg0) (pow_ne_zero _ hu))
    (Finset.prod_ne_zero_iff.mpr fun i _ => hh0 i), ?_⟩
  have hP : (∏ i, f i ^ (ρ i : ℕ)) * (∏ i, hh i) ^ p = (∏ i, f i ^ (a (Fin.castSucc i) * c))⁻¹ := by
    rw [← Finset.prod_inv_distrib, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => (hρ i).symm
  have hY : ∏ i, f i ^ (a (Fin.castSucc i) * c) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hf.1 i)
  calc u = (g ^ c / u ^ m) ^ p * (∏ i, f i ^ (a (Fin.castSucc i) * c))⁻¹ := by
        rw [div_pow, ← hg']
        field_simp
    _ = _ := by rw [← hP, mul_pow]; ring

end
end AbsoluteGrothendieck.CurveSurfaceGroup
