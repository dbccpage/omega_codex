import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.ParameterLists
import Gln.AutomorphicForms.GeneralLinear.Proofs.AlgebraicNumberTheory.PlaceNorms.Part01

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RationalPrimeIdealInjectivity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries

variable {k : Type} [Field k] [NumberField k]

theorem gen (v : Pl k) : ∃ p : ℕ, p.Prime ∧ v.asIdeal.under ℤ = Ideal.span {(p : ℤ)} := by
  have hP : (v.asIdeal.under ℤ).IsPrime := Ideal.IsPrime.under ℤ v.asIdeal
  have hne : v.asIdeal.under ℤ ≠ ⊥ := by
    intro h
    have h1 : ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∈ v.asIdeal.under ℤ := by
      rw [Ideal.under_def, Ideal.mem_comap, map_natCast]
      exact Ideal.absNorm_mem _
    rw [h, Ideal.mem_bot] at h1
    have := GeneralLinearForms.Proofs₂.PlaceNormsFirst.one_lt_norm v
    omega
  have hg := Submodule.IsPrincipal.prime_generator_of_isPrime (v.asIdeal.under ℤ) hne
  refine ⟨(Submodule.IsPrincipal.generator (v.asIdeal.under ℤ)).natAbs, Int.prime_iff_natAbs_prime.1 hg, ?_⟩
  rw [Int.span_natAbs, Ideal.span_singleton_generator]

theorem mem_of (v : Pl k) (p : ℕ) (h : v.asIdeal.under ℤ = Ideal.span {(p : ℤ)}) : (p : 𝓞 k) ∈ v.asIdeal := by
  have h1 : (p : ℤ) ∈ v.asIdeal.under ℤ := by rw [h]; exact Ideal.mem_span_singleton_self _
  rw [Ideal.under_def, Ideal.mem_comap, map_natCast] at h1
  exact h1

theorem span_inj {p p' : ℕ} (hp : p.Prime) (hp' : p'.Prime) (h : Ideal.span {(p : ℤ)} = Ideal.span {(p' : ℤ)}) : p = p' := by
  have h1 : (p : ℤ) ∈ Ideal.span {(p' : ℤ)} := by rw [← h]; exact Ideal.mem_span_singleton_self _
  rw [Ideal.mem_span_singleton] at h1
  exact ((Nat.prime_dvd_prime_iff_eq hp' hp).1 (by exact_mod_cast h1)).symm

theorem main : St_sim := by
  intro k _ _
  choose l hl hl' using fun v : Pl k => gen v
  choose f hf hf' using fun v : Pl k => GeneralLinearForms.Proofs₂.PlaceNormsFirst.norm_pow (l v) (hl v) v (mem_of v _ (hl' v))
  have hS : ∀ v w : Pl k, Sim v w ↔ l v = l w := fun v w => by
    unfold Sim
    rw [hl' v, hl' w]
    exact ⟨span_inj (hl v) (hl w), fun h => by rw [h]⟩
  refine ⟨⟨l, f, fun v => ⟨hl v, hf v, ?_, hS v⟩⟩, fun v => ?_, (GeneralLinearForms.Proofs₂.PlaceNormsFirst.main k).2.1⟩
  · unfold q
    rw [hf' v]; push_cast; rfl
  · have hinj : Function.Injective (fun v : Pl k => v.asIdeal) := fun v w h => HeightOneSpectrum.ext h
    have hfin : {w : Pl k | Ideal.absNorm w.asIdeal ≤ l v ^ Module.finrank ℤ (𝓞 k)}.Finite :=
      (Ideal.finite_setOfPred_absNorm_le _).preimage hinj.injOn
    refine hfin.subset fun w hw => ?_
    have hm : (l v : 𝓞 k) ∈ w.asIdeal := by rw [(hS v w).1 hw]; exact mem_of w _ (hl' w)
    have hdvd : Ideal.absNorm w.asIdeal ∣ l v ^ Module.finrank ℤ (𝓞 k) := by
      rw [← Ideal.absNorm_span_natCast]
      exact Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hm)
    exact Nat.le_of_dvd (pow_pos (hl v).pos _) hdvd

end GeneralLinearForms.Proofs₂.RationalPrimeIdealInjectivity
