import Gln.AutomorphicForms.GeneralLinear.KernelsHeckeCharacters.LocalCharacterExtension

open NumberField IsDedekindDomain Complex RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.RootsOfUnitySeparation₂
open GeneralLinearForms.KernelsHeckeCharacters GeneralLinearForms.SatakeSystemBackground

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_q3 → PlacesSeparatingRootsOfUnity := by
  intro hq1 hq3 k _ _ v
  have hint : ∀ ζ : k, (∃ n : ℕ, 0 < n ∧ ζ ^ n = 1) → IsIntegral ℤ ζ := fun ζ ⟨n, hn, h⟩ =>
    IsIntegral.of_pow hn (by rw [h]; exact isIntegral_one)
  have hZ : {ζ : k | ∃ n : ℕ, 0 < n ∧ ζ ^ n = 1}.Finite :=
    (NumberField.Embeddings.finite_of_norm_le k ℂ 1).subset fun ζ hζ => ⟨hint ζ hζ, fun φ => by
      obtain ⟨n, hn, h⟩ := hζ
      exact (norm_eq_one_of_pow_eq_one (by rw [← map_pow, h, map_one]) hn.ne').le⟩
  have hbad : (⋃ ζ ∈ {ζ : k | ∃ n : ℕ, 0 < n ∧ ζ ^ n = 1}, {u : Pl k | ζ ≠ 1 ∧ u.valuation k (ζ - 1) < 1}).Finite := by
    refine hZ.biUnion fun ζ hζ => ?_
    by_cases h1 : ζ = 1
    · simp [h1]
    · obtain ⟨z, hz⟩ : ∃ z : 𝓞 k, algebraMap (𝓞 k) k z = ζ := ⟨⟨ζ, hint ζ hζ⟩, rfl⟩
      have hm : algebraMap (𝓞 k) k (z - 1) = ζ - 1 := by rw [map_sub, map_one, hz]
      have hne : z - 1 ≠ 0 := fun h => h1 (by
        rw [h, map_zero] at hm
        exact (sub_eq_zero.1 hm.symm))
      obtain ⟨T, hT, -⟩ := hq3 k _ hne
      refine T.finite_toSet.subset fun u hu => ?_
      have h2 := hu.2
      rw [← hm] at h2
      exact Finset.mem_coe.2 ((hT u).2 ((u.valuation_lt_one_iff_mem _).1 h2))
  have := (hq1 k).2.1
  obtain ⟨u, hu⟩ := (hbad.union (Set.finite_singleton v)).exists_notMem
  refine ⟨{u}, fun h => hu (Or.inr (by simpa using (Finset.mem_singleton.1 h).symm)), fun ζ hζ h => ?_⟩
  by_contra h1
  exact hu (Or.inl (Set.mem_biUnion hζ ⟨h1, h u (Finset.mem_singleton_self u)⟩))

end GeneralLinearForms.Proofs₂.RootsOfUnitySeparation₂
