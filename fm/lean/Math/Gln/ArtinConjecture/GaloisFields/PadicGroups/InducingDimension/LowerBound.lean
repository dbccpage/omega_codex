import Gln.ArtinConjecture.GaloisFields.PadicGroups.InducingDimension.LocalRingLowerBound
import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.Intertwining
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Matrix IsDedekindDomain
namespace ArtinGaloisProofs.a5_e1dlo
open ArtinGalois.EllipticWhittakerLocal

theorem map_mem_centreCompact {x : LocalCorrespondence.LF} {n : ℕ} (g : GL (Fin n) (ArtinGaloisProofs.a5_e1a.O x)) :
    Matrix.GeneralLinearGroup.map (ArtinGaloisProofs.a5_e1a.inc x) g ∈ CenterMulIntegralPoints x n := by
  refine ⟨1, _, ArtinGaloisProofs.a5_e1a.map_mem_maximalCompact₂ g, ?_⟩
  have h1 : (RamanujanSelberg.blockScalarDiagonal n (1 : x.Kˣ) : x.G n) = 1 := by
    refine Units.ext (Matrix.ext fun a b => ?_)
    by_cases hab : a = b
    · subst hab; simp [RamanujanSelberg.blockScalarDiagonal]
    · simp [RamanujanSelberg.blockScalarDiagonal, hab]
  rw [h1, one_mul]

theorem lower (x : LocalCorrespondence.LF) (n e : ℕ) (ϖ : x.Kˣ) (ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ)
    (β : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)) (L : Lam x n) (he : 2 ≤ e) (hϖ : RamanujanSelberg.Unif x.v ϖ) (hψ : ψ₀ ≠ 1)
    (hβ : Irreducible β.charpoly) (hL : L.Has e ϖ ψ₀ β) :
    (Nat.card (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)) ^ ((n * n - n) * (e / 2 - 1)) ≤ Module.finrank ℂ L.V := by
  have : Finite (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) := Nat.finite_of_card_ne_zero (by
    rw [AutomorphyLiftingStatement.card_res x.v]; exact fun h0 => x.v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h0))
  have : Fintype (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  have hmem : (ϖ : x.K) ∈ x.v.adicCompletionIntegers x.F := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, hϖ, ← WithZero.exp_zero]
    exact WithZero.exp_le_exp.2 (by norm_num)
  let π : ArtinGaloisProofs.a5_e1a.O x := ⟨ϖ, hmem⟩
  have hr : IsLocalRing.residue (ArtinGaloisProofs.a5_e1a.O x) π = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
    intro h
    have h2 : Valued.v (ϖ : x.K) = 1 := h
    rw [hϖ, ← WithZero.exp_zero] at h2
    exact absurd (WithZero.exp_injective h2) (by norm_num)
  let R : GL (Fin n) (ArtinGaloisProofs.a5_e1a.O x) →* Module.End ℂ L.V :=
    { toFun := fun g => L.ρ (Matrix.GeneralLinearGroup.map (ArtinGaloisProofs.a5_e1a.inc x) g)
      map_one' := by rw [map_one, L.one]; rfl
      map_mul' := fun g h => by rw [map_mul, L.mul _ (map_mem_centreCompact g) _ (map_mem_centreCompact h)]; rfl }
  obtain ⟨a, ha, hA⟩ := hL
  refine core (IsLocalRing.residue _) IsLocalRing.residue_surjective
    (fun b hb => (IsLocalRing.residue_ne_zero_iff_isUnit b).1 hb) hr R ψ₀ hψ β hβ e he a ha ?_
  intro g X hg
  refine hA X _ ?_
  show (ArtinGaloisProofs.a5_e1a.inc x).mapMatrix g.val = 1 + ((ϖ : x.K) ^ (e - 1)) • X.map (fun y => (y : x.K))
  rw [hg]
  ext i j
  by_cases hij : i = j
  · subst hij; simp [π, ArtinGaloisProofs.a5_e1a.inc]
  · simp [π, ArtinGaloisProofs.a5_e1a.inc, hij]

end ArtinGaloisProofs.a5_e1dlo

theorem ArtinGalois.EllipticWhittakerLocal.typeDimensionLowerBoundClaim_holds : ArtinGalois.EllipticWhittakerLocal.TypeDimensionLowerBoundClaim := by
  unfold ArtinGalois.EllipticWhittakerLocal.TypeDimensionLowerBoundClaim ArtinGalois.EllipticWhittakerLocal.TypeDimensionLowerBound
  intro x n hn
  have h0 : x.q ≠ 0 := mt Ideal.absNorm_eq_zero_iff.1 x.v.ne_bot
  have h1 : x.q ≠ 1 := mt Ideal.absNorm_eq_one_iff.1 x.v.isPrime.ne_top
  have hq1 : (1 : ℝ) ≤ (x.q : ℝ) := by exact_mod_cast (show 1 ≤ x.q by omega)
  have hq0 : (0 : ℝ) < (x.q : ℝ) := by linarith
  refine ⟨(x.q : ℝ) ^ (-(3 * ((n : ℝ) * ((n : ℝ) - 1))) / 2), Real.rpow_pos_of_pos hq0 _, ?_⟩
  intro e ϖ ψ₀ β L he hϖ hψ hβ hL
  have h := ArtinGaloisProofs.a5_e1dlo.lower x n e ϖ ψ₀ β L he hϖ hψ hβ hL
  have hc : Nat.card (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) = x.q := AutomorphyLiftingStatement.card_res x.v
  rw [hc] at h
  have ht : 1 ≤ e / 2 := by omega
  have hte : e ≤ 2 * (e / 2) + 1 := by omega
  have hnn : n ≤ n * n := Nat.le_mul_self n
  have hN : (0 : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hte' : (e : ℝ) ≤ 2 * ((e / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hte
  have hexp : (-(3 * ((n : ℝ) * ((n : ℝ) - 1))) / 2) + (e * n * (n - 1) / 2 : ℝ) ≤
      (((n * n - n) * (e / 2 - 1) : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub hnn, Nat.cast_sub ht, Nat.cast_mul, Nat.cast_one]
    nlinarith [mul_nonneg hN (by linarith : (0 : ℝ) ≤ 2 * ((e / 2 : ℕ) : ℝ) + 1 - e)]
  calc (x.q : ℝ) ^ (-(3 * ((n : ℝ) * ((n : ℝ) - 1))) / 2) * (x.q : ℝ) ^ (e * n * (n - 1) / 2 : ℝ)
      = (x.q : ℝ) ^ ((-(3 * ((n : ℝ) * ((n : ℝ) - 1))) / 2) + (e * n * (n - 1) / 2 : ℝ)) :=
        (Real.rpow_add hq0 _ _).symm
    _ ≤ (x.q : ℝ) ^ ((((n * n - n) * (e / 2 - 1) : ℕ) : ℝ)) := Real.rpow_le_rpow_of_exponent_le hq1 hexp
    _ = (((x.q ^ ((n * n - n) * (e / 2 - 1)) : ℕ)) : ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl
    _ ≤ Module.finrank ℂ L.V := by exact_mod_cast h
