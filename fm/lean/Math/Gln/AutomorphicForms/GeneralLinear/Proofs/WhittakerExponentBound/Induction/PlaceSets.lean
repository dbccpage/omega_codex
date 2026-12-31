import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.InducedParameters
import Gln.AutomorphicForms.GeneralLinear.Proofs.WhittakerExponentBound.RationalField.PlaceSets

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.InductionPlaceSets
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ForcedZeros GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.DeepCharacters
open GeneralLinearForms.Proofs₂.RationalFieldPlaceSets

theorem norm_pow {F : Type} [Field F] [NumberField F] (p : ℕ) (hp : p.Prime) (u : Pl F) (hu : (p : 𝓞 F) ∈ u.asIdeal) :
    0 < (Ideal.span {(p : ℤ)}).inertiaDeg' u.asIdeal ∧ Ideal.absNorm u.asIdeal = p ^ (Ideal.span {(p : ℤ)}).inertiaDeg' u.asIdeal := by
  have : Fact p.Prime := ⟨hp⟩
  have hmax : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have : u.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := ⟨by
    refine hmax.eq_of_le (Ideal.IsPrime.under ℤ u.asIdeal).ne_top ?_
    rw [Ideal.span_singleton_le_iff_mem, Ideal.under_def, Ideal.mem_comap]
    simpa using hu⟩
  have h := Ideal.absNorm_eq_pow_inertiaDeg' u.asIdeal hp
  refine ⟨Nat.pos_of_ne_zero fun h0 => ?_, h⟩
  rw [h0, pow_zero] at h
  have := HeightOneSpectrum.one_lt_absNorm u
  omega

theorem sets {F : Type} [Field F] [NumberField F] (hq3 : NumberFieldPlaces.St_q3) (p M e : ℕ) (hp : p.Prime) (hM2 : 2 ≤ M) (B : Finset (Pl F))
    (hB : ∀ u ∈ B, (p : 𝓞 F) ∉ u.asIdeal → (M : 𝓞 F) ∈ u.asIdeal) :
    ∃ (V T : Finset (Pl F)) (fd : Pl F → ℕ), OvP p V fd ∧ DeepCharacters.IsPlacesOverModulus M T ∧ B ⊆ V ∪ T ∧ (∀ v, v ∈ V ∪ T ↔ (p : 𝓞 F) ∈ v.asIdeal ∨ (M : 𝓞 F) ∈ v.asIdeal) ∧
      ∀ v, v ∈ V ∪ T ↔ ((p ^ (e + 1) * M : ℕ) : 𝓞 F) ∈ v.asIdeal := by
  obtain ⟨V, hV, _⟩ := hq3 F (p : 𝓞 F) (by exact_mod_cast hp.ne_zero)
  have hM0 : M ≠ 0 := by omega
  obtain ⟨T, hT, _⟩ := hq3 F (M : 𝓞 F) (by exact_mod_cast hM0)
  have hU : ∀ v, v ∈ V ∪ T ↔ (p : 𝓞 F) ∈ v.asIdeal ∨ (M : 𝓞 F) ∈ v.asIdeal := fun v => by rw [Finset.mem_union, hV, hT]
  refine ⟨V, T, fun u => (Ideal.span {(p : ℤ)}).inertiaDeg' u.asIdeal, ⟨hp, hV, fun u hu => norm_pow p hp u ((hV u).1 hu)⟩, ⟨hM2, hT⟩, fun u hu => ?_, hU, fun v => ?_⟩
  · rw [hU]
    by_cases h : (p : 𝓞 F) ∈ u.asIdeal
    · exact Or.inl h
    · exact Or.inr (hB u hu h)
  · rw [hU, Nat.cast_mul, Nat.cast_pow]
    constructor
    · rintro (h | h)
      · exact v.asIdeal.mul_mem_right _ (Ideal.pow_mem_of_mem _ h _ (Nat.succ_pos e))
      · exact v.asIdeal.mul_mem_left _ h
    · intro h
      rcases v.isPrime.mem_or_mem h with h | h
      · exact Or.inl (v.isPrime.mem_of_pow_mem _ h)
      · exact Or.inr h

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_q3 → NumberFieldPlaces.St_up → WhittakerExponentBound.St_cS := by
  intro _ hq3 _ k K _ _ _ _ _ p Bk BK hp
  have hund : ∀ (N : ℕ) (w' : Pl K), (N : 𝓞 K) ∈ w'.asIdeal ↔ (N : 𝓞 k) ∈ (w'.under (𝓞 k)).asIdeal := fun N w' => by
    rw [HeightOneSpectrum.under_asIdeal, Ideal.under_def, Ideal.mem_comap, map_natCast]
  set m₀ : ℕ := if p = 2 then 3 else 2 with hm₀
  have hm₀c : p.Coprime m₀ := by
    rw [hm₀]; split_ifs with h
    · rw [h]; decide
    · exact (Nat.coprime_primes hp Nat.prime_two).2 h
  have hm₀2 : 2 ≤ m₀ := by rw [hm₀]; split_ifs <;> omega
  set A : ℕ := ∏ u ∈ Bk, ordCompl[p] (Ideal.absNorm u.asIdeal) with hA
  set A' : ℕ := ∏ w' ∈ BK, ordCompl[p] (Ideal.absNorm w'.asIdeal) with hA'
  set D : ℕ := (6 * discr k * discr K).natAbs with hD
  have hD0 : D ≠ 0 := Int.natAbs_ne_zero.2 (mul_ne_zero (mul_ne_zero (by norm_num) (discr_ne_zero k)) (discr_ne_zero K))
  have hne : ∀ {F : Type} [Field F] [NumberField F] (u : Pl F), Ideal.absNorm u.asIdeal ≠ 0 := fun u => by
    have := HeightOneSpectrum.one_lt_absNorm u; omega
  have hAc : p.Coprime A := Nat.Coprime.prod_right fun u _ => Nat.coprime_ordCompl hp (hne u)
  have hA'c : p.Coprime A' := Nat.Coprime.prod_right fun u _ => Nat.coprime_ordCompl hp (hne u)
  have hApos : 0 < A := Finset.prod_pos fun u _ => Nat.ordCompl_pos p (hne u)
  have hA'pos : 0 < A' := Finset.prod_pos fun u _ => Nat.ordCompl_pos p (hne u)
  have hDpos : 0 < ordCompl[p] D := Nat.ordCompl_pos p hD0
  set M : ℕ := m₀ * A * A' * ordCompl[p] D with hM
  have hMc : p.Coprime M := ((hm₀c.mul_right hAc).mul_right hA'c).mul_right (Nat.coprime_ordCompl hp hD0)
  have hM2 : 2 ≤ M := by
    have : m₀ * 1 * 1 * 1 ≤ m₀ * A * A' * ordCompl[p] D := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl hApos) hA'pos) hDpos
    omega
  set e : ℕ := D.factorization p with he
  obtain ⟨V, T, fd, h1, h2, h3, h4, h5⟩ := sets (F := k) hq3 p M e hp hM2 Bk fun u hu hpu => by
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun u : Pl k => ordCompl[p] (Ideal.absNorm u.asIdeal)) hu
    have : M = ordCompl[p] (Ideal.absNorm u.asIdeal) * (m₀ * c * A' * ordCompl[p] D) := by rw [hM, hA, hc]; ring
    rw [this, Nat.cast_mul]; exact u.asIdeal.mul_mem_right _ (mem_compl p u hpu)
  obtain ⟨V', T', fd', h1', h2', h3', h4', h5'⟩ := sets (F := K) hq3 p M e hp hM2 BK fun u hu hpu => by
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun u : Pl K => ordCompl[p] (Ideal.absNorm u.asIdeal)) hu
    have : M = ordCompl[p] (Ideal.absNorm u.asIdeal) * (m₀ * A * c * ordCompl[p] D) := by rw [hM, hA', hc]; ring
    rw [this, Nat.cast_mul]; exact u.asIdeal.mul_mem_right _ (mem_compl p u hpu)
  have hDN : D ∣ p ^ (e + 1) * M := by
    rw [← Nat.ordProj_mul_ordCompl_eq_self D p]
    exact Nat.mul_dvd_mul (pow_dvd_pow p (Nat.le_succ _)) (Dvd.intro_left _ rfl)
  have hDZ : (6 * discr k * discr K : ℤ) ∣ ((p ^ (e + 1) * M : ℕ) : ℤ) := Int.natAbs_dvd.1 (by exact_mod_cast hDN)
  refine ⟨M, p ^ (e + 1) * M, V, T, V', T', fd, fd', h1, h1', h2, h2', hMc, h3, h3', fun w => ?_, ?_, ?_, ?_, h5, h5'⟩
  · rw [h4', h4, hund, hund]
  · exact Nat.mul_ne_zero (pow_ne_zero _ hp.ne_zero) (by omega)
  · exact (Dvd.intro _ rfl).trans hDZ
  · exact (Dvd.intro (discr k) (by ring)).trans hDZ

end GeneralLinearForms.Proofs₂.InductionPlaceSets
