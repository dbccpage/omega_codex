import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.SupercuspidalConverse.Steps

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical ComplexConjugate Pointwise ENNReal NNReal ContDiff

noncomputable section
namespace GeneralLinearForms.Converse
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Steinberg
open GeneralLinearForms.WhittakerRays (act IsUnramifiedCharacterOff)
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n m : ℕ}
open GeneralLinearForms.Main.Top

theorem different_rat_trivial (T : Set (Pl ℚ)) : IsUnramifiedCharacterOff 1 T := by
  have Bs := adelic_analysis_basis_statement ℚ
  have Ps := adelic_analysis_additive_character ℚ
  refine ⟨one_ne_zero, fun D hD v _ => ?_⟩
  have le := Proofs₂.AdelicFourierDifferent.key Bs (adelic_analysis_strong_approximation ℚ).1 ⟨Ps.1, Ps.2.2.2⟩ (a := 1) (fun ξ h => by
      obtain ⟨n, hn⟩ := h 1
      exact ⟨n, by simpa [Algebra.trace_self] using hn.symm⟩) v (pv v D.val)
    fun x hx => Proofs₂.RoundPart2.psi_ev Bs hD v _ (by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hx)
  have e : ‖pv v D.val‖ * ‖pv v (D⁻¹).val‖ = 1 := by rw [← norm_mul, ← map_mul, D.mul_inv, map_one, norm_one]
  have := hD.2.1 v
  simp only [map_one, one_mul, norm_one] at le ⊢
  nlinarith [norm_nonneg (pv v D.val), norm_nonneg (pv v (D⁻¹).val)]

theorem s_places : St_places := ⟨different_rat_trivial, fun u w => by
  have := (numberFieldPlaces_residueCard_holds ℚ).2.1
  obtain ⟨ℓ, big, hℓ⟩ := Nat.exists_infinite_primes (256 + Ideal.absNorm u.asIdeal + Ideal.absNorm w.asIdeal)
  have N : Ideal.absNorm (Ideal.span {(ℓ : 𝓞 ℚ)}) = ℓ := by rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank]; simp
  let l : Pl ℚ := ⟨Ideal.span {(ℓ : 𝓞 ℚ)}, Ideal.isPrime_of_irreducible_absNorm (N.symm ▸ hℓ), by simpa using hℓ.ne_zero⟩
  have N' : Ideal.absNorm l.asIdeal = ℓ := N
  obtain ⟨u', h⟩ := Infinite.exists_notMem_finset {u, w, l}
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
  refine ⟨ℓ, l, u', by omega, fun v => ⟨fun e => e ▸ Ideal.mem_span_singleton_self _, fun e => HeightOneSpectrum.ext
    (l.isMaximal.eq_of_le v.isPrime.ne_top ((Ideal.span_singleton_le_iff_mem _).2 e)).symm⟩, by rw [q, N'], fun e => ?_, fun e => ?_, h⟩ <;>
  rw [e] at N' <;> omega⟩

end GeneralLinearForms.Converse
