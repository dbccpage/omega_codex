import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AuxiliaryPrimes.NormCongruence
set_option autoImplicit false
open DworkFamily.St ArtinGalois.Data
noncomputable section
namespace ArtinGaloisProofs.AuxiliaryPrimesFrobenius

variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7} {d9 : I9 d8} {d10 : AuxiliaryFieldDatum d9}

theorem ground_le {F Ω F' : Fld} (hFΩ : F ≤ Ω) (h : Ground F Ω F') : F' ≤ Ω := by
  obtain ⟨m, t, h0, hm, hstep⟩ := h
  rcases Nat.eq_zero_or_pos m with hm0 | hm0
  · subst hm0; rw [← hm, h0]; exact hFΩ
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [← hm]; exact (hstep k (by omega)).1

theorem cl5 (d11 : ReflectionTowerDatum d10) {g : AbsGaloisRat} (hg : g ∈ d11.gs) :
    ∀ F', Ground d9.F d10.Ω F' → FiniteDimensional ℚ F' → ∃ n0, ∀ n ≥ n0, ∀ h ∈ DecompositionGroupAt (d11.q g n) ⊓ Gal d9.F,
      ∀ σ ∈ Gal d9.F, ∀ x ∈ F', h (σ x) = σ x := by
  intro F' hG hfd
  have hFΩ : d9.F ≤ d10.Ω := d10.hΩ.1
  have hF'Ω : F' ≤ d10.Ω := ground_le hFΩ hG
  let b := Module.finBasis ℚ F'
  let T : Set Qb := ⋃ i, (minpoly ℚ ((b i : F') : Qb)).rootSet Qb
  have hT : T.Finite := Set.finite_iUnion fun i => Polynomial.rootSet_finite _ _
  have ev : ∀ᶠ n in Filter.atTop, ∀ t ∈ T ∩ (d10.Ω : Set Qb), t ∈ d11.Fn n :=
    (Filter.eventually_all_finite (hT.subset Set.inter_subset_left)).2 fun t _ => by
      obtain ⟨m, hm⟩ := d11.exh t
      exact Filter.eventually_atTop.2 ⟨m, fun n hn => d11.mono hn hm⟩
  obtain ⟨n0, hn0⟩ := Filter.eventually_atTop.1 ev
  refine ⟨n0, fun n hn h hh σ hσ x hx => ?_⟩
  have hbi : ∀ i, h (σ ((b i : F') : Qb)) = σ ((b i : F') : Qb) := by
    intro i
    have hΩ : σ ((b i : F') : Qb) ∈ d10.Ω := d10.hΩ.2.1 σ hσ _ (hF'Ω (b i).2)
    have hroot : σ ((b i : F') : Qb) ∈ T := by
      refine Set.mem_iUnion.2 ⟨i, ?_⟩
      rw [Polynomial.mem_rootSet]
      refine ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral _), ?_⟩
      have e := Polynomial.aeval_algHom_apply σ.toAlgHom ((b i : F') : Qb) (minpoly ℚ ((b i : F') : Qb))
      rw [minpoly.aeval, map_zero] at e
      exact e
    exact dec_fix d11 hg n hh (hn0 n hn _ ⟨hroot, hΩ⟩) (g_K d11 hg ((le_sup_right : d10.Ω ≤ d9.K ⊔ d10.Ω) hΩ))
  have hx' : x = ∑ i, (b.repr ⟨x, hx⟩ i) • ((b i : F') : Qb) := by
    have := congrArg F'.val (b.sum_repr ⟨x, hx⟩)
    rw [map_sum] at this
    exact this.symm
  rw [hx']
  simp only [map_sum, Algebra.smul_def, map_mul, AlgEquiv.commutes, hbi]

end ArtinGaloisProofs.AuxiliaryPrimesFrobenius
