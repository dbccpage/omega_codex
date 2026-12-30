import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentations.TateConductor
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain
noncomputable section
namespace ArtinGaloisProofs.ArtinOpenKernel

theorem frob_pow {k κ : Type*} [Field k] [Fintype k] [Field κ] [Algebra k κ] (τ : κ →ₐ[k] κ) {m : ℕ} (hm : 0 < m)
    (z : κ) (hz : z ^ Fintype.card k ^ m = z) : ∃ n : ℕ, τ z = z ^ Fintype.card k ^ n := by
  have hQ : 1 < Fintype.card k ^ m := Nat.one_lt_pow hm.ne' Fintype.one_lt_card
  have hint : IsIntegral k z :=
    ⟨Polynomial.X ^ Fintype.card k ^ m - Polynomial.X,
      Polynomial.monic_X_pow_sub (by rw [Polynomial.degree_X]; exact_mod_cast hQ), by simp [hz]⟩
  have : FiniteDimensional k (IntermediateField.adjoin k {z}) := IntermediateField.adjoin.finiteDimensional hint
  have : Finite (IntermediateField.adjoin k {z}) := Module.finite_of_finite k
  obtain ⟨n, hn⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow k (IntermediateField.adjoin k {z})).2
    (τ.restrictNormal' _)
  refine ⟨n, ?_⟩
  have h := AlgHom.restrictNormal_commutes τ (IntermediateField.adjoin k {z})
    ⟨z, IntermediateField.mem_adjoin_simple_self k z⟩
  refine h.symm.trans ?_
  show (((τ.restrictNormal' (IntermediateField.adjoin k {z})) ⟨z, _⟩ : IntermediateField.adjoin k {z}) : κ) = _
  rw [← hn, AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]
  rfl

theorem root_inj {O : Type*} [CommRing O] [IsLocalRing O] {q m : ℕ} (hm : 0 < m)
    (hq : (q : IsLocalRing.ResidueField O) = 0) {s t : O} (hs : s ^ q ^ m = s) (ht : t ^ q ^ m = t)
    (hst : IsLocalRing.residue O s = IsLocalRing.residue O t) : s = t := by
  set S := ∑ l ∈ Finset.range (q ^ m), s ^ l * t ^ (q ^ m - 1 - l) with hSd
  have hgeo : S * (s - t) = s - t := by rw [hSd, geom_sum₂_mul, hs, ht]
  have hS : IsLocalRing.residue O S = 0 := by
    rw [hSd, map_sum]
    simp only [map_mul, map_pow, hst]
    rw [geom_sum₂_self, Nat.cast_pow, hq, zero_pow hm.ne', zero_mul]
  have hu : IsUnit (S - 1) := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, map_sub, map_one, hS, zero_sub]
    exact neg_ne_zero.2 one_ne_zero
  exact sub_eq_zero.1 (hu.mul_right_eq_zero.1 (by rw [sub_mul, one_mul, hgeo, sub_self]))

theorem root_act {R O : Type*} [CommRing R] [CommRing O] [IsLocalRing O] (I : Ideal R) [I.IsMaximal] [Finite (R ⧸ I)]
    {q : ℕ} (hcard : Nat.card (R ⧸ I) = q) (i : R →+* O) (hi : ∀ a ∈ I, IsLocalRing.residue O (i a) = 0)
    (σ : O →+* O) [IsLocalHom σ] (hσ : ∀ a, σ (i a) = i a) {m : ℕ} (hm : 0 < m) (z : O) (hz : z ^ q ^ m = z) :
    ∃ n : ℕ, σ z = z ^ q ^ n := by
  let _ : Field (R ⧸ I) := Ideal.Quotient.field I
  let _ : Fintype (R ⧸ I) := Fintype.ofFinite _
  let _ : Algebra (R ⧸ I) (IsLocalRing.ResidueField O) :=
    (Ideal.Quotient.lift I ((IsLocalRing.residue O).comp i) hi).toAlgebra
  have hc : Fintype.card (R ⧸ I) = q := by rw [← Nat.card_eq_fintype_card, hcard]
  let τ : IsLocalRing.ResidueField O →ₐ[R ⧸ I] IsLocalRing.ResidueField O :=
    { IsLocalRing.ResidueField.map σ with
      commutes' := fun c => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
        show IsLocalRing.ResidueField.map σ (IsLocalRing.residue O (i a)) = IsLocalRing.residue O (i a)
        rw [IsLocalRing.ResidueField.map_residue, hσ] }
  obtain ⟨n, hn⟩ := frob_pow τ hm (IsLocalRing.residue O z) (by rw [hc, ← map_pow, hz])
  rw [hc, ← map_pow] at hn
  refine ⟨n, root_inj (q := q) hm ?_ ?_ ?_ hn⟩
  · rw [← hc, ← map_natCast (algebraMap (R ⧸ I) (IsLocalRing.ResidueField O)), FiniteField.cast_card_eq_zero,
      map_zero]
  · rw [← map_pow, hz]
  · rw [← pow_mul, mul_comm, pow_mul, hz]

theorem norm_act {R L : Type*} [CommRing R] [NormedField L] [IsUltrametricDist L] (I : Ideal R) [I.IsMaximal]
    [Finite (R ⧸ I)] {q : ℕ} (hcard : Nat.card (R ⧸ I) = q) (hq : 2 ≤ q) (i : R →+* L) (hle : ∀ a, ‖i a‖ ≤ 1)
    (hlt : ∀ a ∈ I, ‖i a‖ < 1) (σ : L →+* L) (hiso : ∀ a, ‖σ a‖ = ‖a‖) (hσ : ∀ a, σ (i a) = i a) {m : ℕ} (hm : 0 < m)
    (ζ : L) (hz : ζ ^ q ^ m = ζ) : ∃ n : ℕ, σ ζ = ζ ^ q ^ n := by
  let V : Valuation L NNReal := NormedField.valuation
  have hO : ∀ a : L, a ∈ V.valuationSubring ↔ ‖a‖ ≤ 1 := fun a => Iff.rfl
  have hU : ∀ a : V.valuationSubring, IsUnit a ↔ ‖(a : L)‖ = 1 := fun a => by
    rw [(Valuation.valuationSubring.integers V).isUnit_iff_valuation_eq_one, ← NNReal.coe_inj]
    rfl
  let σO : V.valuationSubring →+* V.valuationSubring :=
    RingHom.codRestrict (σ.comp V.valuationSubring.subtype) V.valuationSubring
      fun a => (hO _).2 ((hiso _).trans_le ((hO _).1 a.2))
  have : IsLocalHom σO := ⟨fun a ha => (hU a).2 ((hiso (a : L)).symm.trans ((hU _).1 ha))⟩
  let i' : R →+* V.valuationSubring := RingHom.codRestrict i V.valuationSubring fun a => (hO _).2 (hle a)
  have hnz : ‖ζ‖ ≤ 1 := by
    by_contra h
    rw [not_le] at h
    have h1 := congrArg norm hz
    rw [norm_pow] at h1
    exact absurd h1 (lt_self_pow₀ h (Nat.one_lt_pow hm.ne' hq)).ne'
  obtain ⟨n, hn⟩ := root_act I hcard i'
    (fun a ha => by
      rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hU]
      exact (hlt a ha).ne)
    σO (fun a => Subtype.ext (hσ a)) hm ⟨ζ, (hO _).2 hnz⟩ (Subtype.ext hz)
  exact ⟨n, congrArg Subtype.val hn⟩

open LocalCorrespondence LocalCorrespondence.LF
variable {x : LF}

theorem two_le_q (x : LF) : 2 ≤ x.q := by
  have h0 : x.q ≠ 0 := fun e => x.v.ne_bot (Ideal.absNorm_eq_zero_iff.1 e)
  have h1 : x.q ≠ 1 := fun e => x.v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 e)
  omega

theorem q_card (x : LF) : Nat.card (𝓞 x.F ⧸ x.v.asIdeal) = x.q := rfl

theorem cyc (σ : x.Kb ≃ₐ[x.K] x.Kb) (ζ : x.Kb) (m : ℕ) (hm : 0 < m) (hz : ζ ^ x.q ^ m = ζ) :
    ∃ n : ℕ, σ ζ = ζ ^ x.q ^ n := by
  let : NormedField x.Kb := spectralNorm.normedField x.K x.Kb
  have : IsUltrametricDist x.Kb :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm isNonarchimedean_spectralNorm
  have hext : ∀ a : x.K, ‖algebraMap x.K x.Kb a‖ = ‖a‖ := fun a => spectralNorm_extends a
  have hiso : ∀ a : x.Kb, ‖σ a‖ = ‖a‖ := fun a => (spectralNorm_eq_of_equiv σ a).symm
  have := x.v.isMaximal
  have : Finite (𝓞 x.F ⧸ x.v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot x.v.asIdeal x.v.ne_bot
  exact norm_act x.v.asIdeal (q_card x) (two_le_q x)
    (((algebraMap x.K x.Kb).comp (algebraMap x.F x.K)).comp (algebraMap (𝓞 x.F) x.F))
    (fun a => (hext _).trans_le (FinitePlace.norm_le_one x.F x.v a))
    (fun a ha => (hext _).trans_lt ((FinitePlace.norm_lt_one_iff_mem x.F x.v a).2 ha))
    (σ : x.Kb →+* x.Kb) hiso (fun a => σ.commutes _) hm ζ hz

end ArtinGaloisProofs.ArtinOpenKernel
end
