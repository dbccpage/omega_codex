import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.IdeleClassCharacters

open NumberField IsDedekindDomain Filter RamanujanSelberg
open scoped Classical

noncomputable section

namespace GeneralLinearForms.Proofs₂.ChevalleyUnitCongruence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries

variable {k : Type} [Field k] [NumberField k]

lemma val_eq (v : Pl k) (M : ℕ) (ρ z : k) (hz0 : z ≠ 0) (hz : v.valuation k z = 1) :
    v.valuation k ((z ^ M)⁻¹ - ρ) = v.valuation k (ρ * z ^ M - 1) := by
  have hz' : z ^ M ≠ 0 := pow_ne_zero _ hz0
  have e : (z ^ M)⁻¹ - ρ = -(z ^ M)⁻¹ * (ρ * z ^ M - 1) := by
    field_simp
    ring
  rw [e, map_mul, Valuation.map_neg, map_inv₀, map_pow, hz, one_pow, inv_one, one_mul]

lemma one_rho (hn : PowerInExtensionOfPowerModAlmostAll) (S : Finset (Pl k)) (L : Type) [Field L] [NumberField L] [Algebra k L]
    (M : ℕ) (hM : 0 < M) (ζ : L) (hζ : IsPrimitiveRoot ζ M) (ρ : k) :
    ∃ T : Finset (Pl k), Disjoint T S ∧ ∀ y, SU S y → ∀ e : ℕ,
      (∀ v ∈ T, v.valuation k (ρ * (y ^ e) ^ M - 1) < 1) → ∃ w : L, w ^ M = algebraMap k L ρ := by
  by_cases h : ∃ w : L, w ^ M = algebraMap k L ρ
  · exact ⟨∅, Finset.disjoint_empty_left _, fun _ _ _ _ => h⟩
  · have h2 : ¬ ∀ᶠ v : Pl k in cofinite, ∃ a : k, v.valuation k (a ^ M - ρ) < 1 :=
      fun hc => h (hn k L M ζ ρ hM hζ hc)
    rw [Filter.eventually_cofinite] at h2
    obtain ⟨v, hv, hvS⟩ := Set.Infinite.exists_notMem_finset h2 S
    refine ⟨{v}, Finset.disjoint_singleton_left.2 hvS, fun y hy e hT => ?_⟩
    exfalso
    apply hv
    refine ⟨(y ^ e)⁻¹, ?_⟩
    have hy0 : y ^ e ≠ 0 := pow_ne_zero _ hy.1
    have hy1 : v.valuation k (y ^ e) = 1 := by rw [map_pow, hy.2 v hvS, one_pow]
    rw [inv_pow, val_eq v M ρ (y ^ e) hy0 hy1]
    exact hT v (Finset.mem_singleton_self v)

theorem main : SUnitsModPowersFinite → PowerInExtensionOfPowerModAlmostAll → St_real → ChevalleySUnitCongruence := by
  intro hs hn hr k _ _ _ S N hN
  obtain ⟨R, -, hRx⟩ := hs k S (2 * N) (by omega)
  have : NeZero N := ⟨hN.ne'⟩
  have : NeZero (N : k) := ⟨by exact_mod_cast hN.ne'⟩
  have hζ := IsCyclotomicExtension.zeta_spec N k (CyclotomicField N k)
  have h1 : ∀ ρ : k, ∃ T : Finset (Pl k), Disjoint T S ∧ ∀ y, SU S y →
      (∀ v ∈ T, v.valuation k (ρ * y ^ (2 * N) - 1) < 1) →
      (∃ w : CyclotomicField N k, w ^ N = algebraMap k _ ρ) ∧ (∃ w : k, w ^ 2 = algebraMap k k ρ) := by
    intro ρ
    obtain ⟨T1, d1, h1⟩ := one_rho hn S (CyclotomicField N k) N hN _ hζ ρ
    obtain ⟨T2, d2, h2⟩ := one_rho hn S k 2 two_pos (-1) (IsPrimitiveRoot.neg_one 0 (by norm_num)) ρ
    refine ⟨T1 ∪ T2, Finset.disjoint_union_left.2 ⟨d1, d2⟩, fun y hy hT => ⟨h1 y hy 2 ?_, h2 y hy N ?_⟩⟩
    · intro v hv
      have := hT v (Finset.mem_union_left _ hv)
      rwa [← pow_mul]
    · intro v hv
      have := hT v (Finset.mem_union_right _ hv)
      rwa [← pow_mul, Nat.mul_comm N 2]
  choose Tf hTd hTf using h1
  refine ⟨R.biUnion Tf, (Finset.disjoint_biUnion_left _ _ _).2 (fun ρ _ => hTd ρ), ?_⟩
  intro x hx hT
  obtain ⟨ρ, hρ, y, hy, rfl⟩ := hRx x hx
  obtain ⟨⟨w, hw⟩, ⟨s, hs2⟩⟩ := hTf ρ y hy (fun v hv => hT v (Finset.mem_biUnion.2 ⟨ρ, hρ, hv⟩))
  rw [Algebra.algebraMap_self, RingHom.id_apply] at hs2
  refine ⟨⟨s * y ^ N, ?_⟩, ?_⟩
  · rw [← hs2]; ring
  · obtain ⟨z, hz⟩ := hr k N ρ w hN hw
    exact ⟨z * y ^ 4, by rw [mul_pow, hz]; ring⟩

end GeneralLinearForms.Proofs₂.ChevalleyUnitCongruence
