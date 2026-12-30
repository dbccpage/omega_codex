import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.GrunwaldWang.PrincipalIdeles
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
namespace ArtinGaloisProofs.GrunwaldWangTheorem
variable {F : Type*} [Field F] [NumberField F]

theorem vc (v : HeightOneSpectrum (𝓞 F)) (x : F) :
    Valued.v (algebraMap F (v.adicCompletion F) x) = v.valuation F x :=
  HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v x

theorem val_le_of_sub {v : HeightOneSpectrum (𝓞 F)} {a b : v.adicCompletion F} (h : Valued.v (a - b) < 1)
    (hb : Valued.v b ≤ 1) : Valued.v a ≤ 1 := by
  have e : a = (a - b) + b := by ring
  rw [e]; exact (Valuation.map_add _ _ _).trans (max_le h.le hb)

theorem resid (p : ℕ) (hp : 0 < p) (v : HeightOneSpectrum (𝓞 F)) (f : 𝓞 F) (hf : f ∉ v.asIdeal)
    (h : IsLocalPowerTimesPrincipalUnit p v (f : F)) : ∃ r : 𝓞 F, r ^ p - f ∈ v.asIdeal := by
  obtain ⟨w, u, hu, e⟩ := h
  have hf1 : Valued.v (algebraMap F (v.adicCompletion F) (f : F)) = 1 := by
    rw [vc]
    exact (v.valuation_eq_one_iff_notMem (K := F)).2 hf
  have hu1 : Valued.v u = 1 := val_eq_one_of_sub hu
  have hw : Valued.v w ≤ 1 := by
    by_contra hc
    push Not at hc
    have := one_lt_pow₀ hc hp.ne'
    rw [e, map_mul, map_pow, hu1, mul_one] at hf1
    exact this.ne' hf1
  obtain ⟨x, hx⟩ : ∃ x : F, algebraMap F (v.adicCompletion F) x ∈ {y | Valued.v (y - w) < 1} :=
    (HeightOneSpectrum.denseRange_algebraMap (R := 𝓞 F) (K := F) v).exists_mem_open
      ((isOpen_ltOne v).preimage (continuous_id.sub continuous_const)) ⟨w, by simp⟩
  have hx1 : v.valuation F x ≤ 1 := by
    rw [← vc]
    exact val_le_of_sub hx hw
  obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hx1 1
  refine ⟨a, ?_⟩
  rw [← v.valuation_lt_one_iff_mem (K := F), ← vc]
  set A : v.adicCompletion F := algebraMap F (v.adicCompletion F) (a : F)
  have hAx : Valued.v (A - algebraMap F (v.adicCompletion F) x) < 1 := by
    rw [← map_sub, vc]; simpa using ha
  have hAw : Valued.v (A - w) < 1 := by
    rw [show A - w = (A - algebraMap F (v.adicCompletion F) x) + (algebraMap F (v.adicCompletion F) x - w) by ring]
    exact Valuation.map_add_lt _ hAx hx
  have hA : Valued.v A ≤ 1 := val_le_of_sub hAw hw
  have cast : algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F (a ^ p - f)) = A ^ p - w ^ p * u := by
    rw [← e, map_sub, map_sub, map_pow, map_pow]
  rw [cast, show A ^ p - w ^ p * u = (∑ i ∈ Finset.range p, A ^ i * w ^ (p - 1 - i)) * (A - w) +
    w ^ p * (1 - u) by rw [geom_sum₂_mul]; ring]
  refine Valuation.map_add_lt _ ?_ ?_
  · rw [map_mul]
    have hs : Valued.v (∑ i ∈ Finset.range p, A ^ i * w ^ (p - 1 - i)) ≤ 1 :=
      Valuation.map_sum_le _ fun i _ => by
        rw [map_mul, map_pow, map_pow]
        exact mul_le_one' (pow_le_one' hA i) (pow_le_one' hw _)
    calc _ ≤ 1 * Valued.v (A - w) := by gcongr
      _ < 1 := by rw [one_mul]; exact hAw
  · rw [map_mul, map_pow, Valuation.map_sub_swap]
    calc _ ≤ 1 * Valued.v (u - 1) := by gcongr; exact pow_le_one' hw p
      _ < 1 := by rw [one_mul]; exact hu

end ArtinGaloisProofs.GrunwaldWangTheorem
