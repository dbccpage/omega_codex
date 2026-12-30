import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.LocalParameters
open CharactersWithLocalConditions NumberField
noncomputable section
namespace LocallySymmetricDeRham.StratumTorsionChase

theorem not_sq_unr {l : ℕ} (hq : l.Prime) {k : Fld} [NumberField k] (h : UnramIn l k)
    (w : IsDedekindDomain.HeightOneSpectrum (𝓞 k)) (hw : (l : 𝓞 k) ∈ w.asIdeal) : (l : 𝓞 k) ∉ w.asIdeal ^ 2 := fun hm => by
  let y := WeilDeligneTheory.ptV k w
  haveI hP : y.P.IsMaximal := y.max
  have ov : y.P.under (𝓞 k) = w.asIdeal := y.ov
  have qP : (l : Zb) ∈ y.P := by
    have : (l : 𝓞 k) ∈ y.P.under (𝓞 k) := by rw [ov]; exact hw
    rwa [Ideal.under_def, Ideal.mem_comap, map_natCast] at this
  have h1 := (unramAt_iff k y.P).1 (h y.P hP qP)
  rw [ov] at h1
  set p₀ := w.asIdeal.under (𝓞 ℚ) with hp₀
  have h0 : p₀ ≠ ⊥ := fun e => by
    have : ((l : 𝓞 ℚ)) ∈ p₀ := by
      show algebraMap (𝓞 ℚ) (𝓞 k) _ ∈ w.asIdeal
      simpa using hw
    rw [e, Ideal.mem_bot] at this
    exact hq.ne_zero (by exact_mod_cast this)
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx p₀ _ h0] at h1
  have le : p₀.map (algebraMap (𝓞 ℚ) (𝓞 k)) ≤ w.asIdeal := Ideal.map_le_iff_le_comap.2 fun a ha => ha
  refine (Ideal.ramificationIdx'_ne_one_iff le).2 ?_ h1
  refine Ideal.map_le_iff_le_comap.2 fun x hx => ?_
  obtain ⟨n, rfl⟩ : ∃ n : ℤ, x = n := ⟨Rat.ringOfIntegersEquiv x, by
    apply Rat.ringOfIntegersEquiv.injective
    simp⟩
  have nP : (n : 𝓞 k) ∈ w.asIdeal := by
    have : algebraMap (𝓞 ℚ) (𝓞 k) (n : 𝓞 ℚ) ∈ w.asIdeal := hx
    simpa using this
  have dv : (l : ℤ) ∣ n := by
    by_contra c
    have cop : IsCoprime (l : ℤ) n := (Nat.prime_iff_prime_int.1 hq).coprime_iff_not_dvd.2 c
    obtain ⟨u, v, e⟩ := cop
    have : (1 : 𝓞 k) ∈ w.asIdeal := by
      have e' := congrArg (Int.cast : ℤ → 𝓞 k) e
      push_cast at e'
      rw [← e']
      exact w.asIdeal.add_mem (w.asIdeal.mul_mem_left _ hw) (w.asIdeal.mul_mem_left _ nP)
    exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 this)
  obtain ⟨c, rfl⟩ := dv
  show algebraMap (𝓞 ℚ) (𝓞 k) ((((l : ℤ) * c : ℤ)) : 𝓞 ℚ) ∈ w.asIdeal ^ 2
  have e : algebraMap (𝓞 ℚ) (𝓞 k) ((((l : ℤ) * c : ℤ)) : 𝓞 ℚ) = (l : 𝓞 k) * (c : 𝓞 k) := by simp
  rw [e]
  exact Ideal.mul_mem_right _ _ hm
end LocallySymmetricDeRham.StratumTorsionChase
