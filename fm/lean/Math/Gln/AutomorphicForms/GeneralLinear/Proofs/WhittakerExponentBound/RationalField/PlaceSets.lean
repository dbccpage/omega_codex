import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.RationalField

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RationalFieldPlaceSets
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ForcedZeros GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.DeepCharacters

theorem mem_compl {F : Type} [Field F] [NumberField F] (p : ℕ) (u : Pl F) (hu : (p : 𝓞 F) ∉ u.asIdeal) : ((ordCompl[p] (Ideal.absNorm u.asIdeal) : ℕ) : 𝓞 F) ∈ u.asIdeal := by
  have h1 : ((Ideal.absNorm u.asIdeal : ℕ) : 𝓞 F) ∈ u.asIdeal := Ideal.absNorm_mem _
  rw [← Nat.ordProj_mul_ordCompl_eq_self (Ideal.absNorm u.asIdeal) p, Nat.cast_mul, Nat.cast_pow] at h1
  rcases u.isPrime.mem_or_mem h1 with h | h
  · exact absurd (u.isPrime.mem_of_pow_mem _ h) hu
  · exact h

theorem not_both {F : Type} [Field F] [NumberField F] (p M : ℕ) (h : p.Coprime M) (u : Pl F) (hp : (p : 𝓞 F) ∈ u.asIdeal) : (M : 𝓞 F) ∉ u.asIdeal := by
  intro hM
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 h
  have h1 : ((a : 𝓞 F) * (p : 𝓞 F) + (b : 𝓞 F) * (M : 𝓞 F)) ∈ u.asIdeal := u.asIdeal.add_mem (u.asIdeal.mul_mem_left _ hp) (u.asIdeal.mul_mem_left _ hM)
  have h2 : ((a : 𝓞 F) * (p : 𝓞 F) + (b : 𝓞 F) * (M : 𝓞 F)) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → 𝓞 F) hab
  rw [h2] at h1
  exact u.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_q3 → NumberFieldPlaces.St_up → WhittakerExponentBound.St_pS := by
  intro _ hq3 _ k K _ _ _ _ _ v w p δ Bk BK hPK
  have hp := hPK.pr
  have hund : ∀ (N : ℕ) (w' : Pl K), (N : 𝓞 K) ∈ w'.asIdeal ↔ (N : 𝓞 k) ∈ (w'.under (𝓞 k)).asIdeal := fun N w' => by
    rw [HeightOneSpectrum.under_asIdeal, Ideal.under_def, Ideal.mem_comap, map_natCast]
  have hpk : ∀ u : Pl k, u ≠ v → (p : 𝓞 k) ∉ u.asIdeal := fun u hu h => hu ((hPK.pv u).1 h)
  have hpK : ∀ w' : Pl K, w' ≠ w → (p : 𝓞 K) ∉ w'.asIdeal := fun w' hw' h => hw' ((hPK.un w').1 ((hPK.pv _).1 ((hund p w').1 h)))
  set m₀ : ℕ := if p = 2 then 3 else 2 with hm₀
  have hm₀c : p.Coprime m₀ := by
    rw [hm₀]; split_ifs with h
    · rw [h]; decide
    · exact (Nat.coprime_primes hp Nat.prime_two).2 h
  have hm₀2 : 2 ≤ m₀ := by rw [hm₀]; split_ifs <;> omega
  set A : ℕ := ∏ u ∈ Bk.erase v, ordCompl[p] (Ideal.absNorm u.asIdeal) with hA
  set A' : ℕ := ∏ w' ∈ BK.erase w, ordCompl[p] (Ideal.absNorm w'.asIdeal) with hA'
  have hne : ∀ {F : Type} [Field F] [NumberField F] (u : Pl F), Ideal.absNorm u.asIdeal ≠ 0 := fun u => by
    have := HeightOneSpectrum.one_lt_absNorm u; omega
  have hAc : p.Coprime A := Nat.Coprime.prod_right fun u _ => Nat.coprime_ordCompl hp (hne u)
  have hA'c : p.Coprime A' := Nat.Coprime.prod_right fun u _ => Nat.coprime_ordCompl hp (hne u)
  have hApos : 0 < A := Finset.prod_pos fun u _ => Nat.ordCompl_pos p (hne u)
  have hA'pos : 0 < A' := Finset.prod_pos fun u _ => Nat.ordCompl_pos p (hne u)
  set M : ℕ := m₀ * A * A' with hM
  have hMc : p.Coprime M := (hm₀c.mul_right hAc).mul_right hA'c
  have hM2 : 2 ≤ M := by
    have : m₀ * 1 * 1 ≤ m₀ * A * A' := Nat.mul_le_mul (Nat.mul_le_mul le_rfl hApos) hA'pos
    omega
  have hM0 : M ≠ 0 := by omega
  obtain ⟨T, hT, _⟩ := hq3 k (M : 𝓞 k) (by exact_mod_cast hM0)
  obtain ⟨T', hT', _⟩ := hq3 K (M : 𝓞 K) (by exact_mod_cast hM0)
  have hpv : (p : 𝓞 k) ∈ v.asIdeal := (hPK.pv v).2 rfl
  have hpw : (p : 𝓞 K) ∈ w.asIdeal := (hund p w).2 (by rw [(hPK.un w).2 rfl]; exact hpv)
  refine ⟨M, T, T', ⟨hM2, hT⟩, ⟨hM2, hT'⟩, hMc, fun h => not_both p M hMc v hpv ((hT v).1 h), fun h => not_both p M hMc w hpw ((hT' w).1 h), fun u hu => ?_, fun w' hw' => ?_, fun w' => ?_, fun u hu => ?_⟩
  · by_cases huv : u = v
    · rw [huv]; exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem ((hT u).2 ?_)
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun u : Pl k => ordCompl[p] (Ideal.absNorm u.asIdeal)) (Finset.mem_erase.2 ⟨huv, hu⟩)
      have : M = ordCompl[p] (Ideal.absNorm u.asIdeal) * (m₀ * c * A') := by rw [hM, hA, hc]; ring
      rw [this, Nat.cast_mul]; exact u.asIdeal.mul_mem_right _ (mem_compl p u (hpk u huv))
  · by_cases hww : w' = w
    · rw [hww]; exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem ((hT' w').2 ?_)
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun u : Pl K => ordCompl[p] (Ideal.absNorm u.asIdeal)) (Finset.mem_erase.2 ⟨hww, hw'⟩)
      have : M = ordCompl[p] (Ideal.absNorm w'.asIdeal) * (m₀ * A * c) := by rw [hM, hA', hc]; ring
      rw [this, Nat.cast_mul]; exact w'.asIdeal.mul_mem_right _ (mem_compl p w' (hpK w' hww))
  · rw [Finset.mem_insert, Finset.mem_insert, hT', hT, hund M w', hPK.un w']
  · rcases u.isPrime.mem_or_mem hu with h | h
    · by_cases hp2 : p = 2
      · have : (p : 𝓞 k) ∈ u.asIdeal := by rw [hp2]; exact_mod_cast h
        rw [(hPK.pv u).1 this]; exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem ((hT u).2 ?_)
        have : M = 2 * (A * A') := by rw [hM, hm₀, if_neg hp2]; ring
        rw [this, Nat.cast_mul]; exact u.asIdeal.mul_mem_right _ (by exact_mod_cast h)
    · rw [(hPK.pv u).1 h]; exact Finset.mem_insert_self _ _

end GeneralLinearForms.Proofs₂.RationalFieldPlaceSets
