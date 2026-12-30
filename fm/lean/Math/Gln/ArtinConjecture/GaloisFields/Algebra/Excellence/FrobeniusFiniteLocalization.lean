import Gln.ArtinConjecture.GaloisFields.Algebra.Excellence.CompletionDefs
import Gln.ArtinConjecture.GaloisFields.Algebra.Excellence.FrobeniusFinite
set_option autoImplicit false
open IsLocalRing
noncomputable section
namespace ArtinGaloisProofs.FrobeniusFiniteRings

theorem isFrobeniusFinite_localization {R : Type} [CommRing R] (p : ℕ) [Fact p.Prime] (hF : IsFrobeniusFinite R p) (𝔭 : Ideal R)
    [𝔭.IsPrime] : IsFrobeniusFinite (Localization.AtPrime 𝔭) p := by
  obtain ⟨ι, _, g, hg⟩ := hF
  refine ⟨ι, inferInstance, fun i => algebraMap R _ (g i), fun a => ?_⟩
  obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔭.primeCompl a
  dsimp only
  obtain ⟨c, hc⟩ := hg (r * (s : R) ^ (p - 1))
  refine ⟨fun i => IsLocalization.mk' _ (c i) s, ?_⟩
  have hs : IsUnit (algebraMap R (Localization.AtPrime 𝔭) (s : R)) := IsLocalization.map_units _ s
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  apply (hs.pow p).mul_left_cancel
  have e1 : (algebraMap R (Localization.AtPrime 𝔭) (s : R)) ^ p *
      IsLocalization.mk' (Localization.AtPrime 𝔭) r s =
      algebraMap R (Localization.AtPrime 𝔭) (r * (s : R) ^ (p - 1)) := by
    conv_lhs => rw [← Nat.sub_add_cancel hp1, pow_succ, mul_assoc, IsLocalization.mk'_spec']
    rw [map_mul, map_pow, mul_comm]
  rw [e1, hc, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, ← mul_pow, IsLocalization.mk'_spec', map_mul, map_pow]

theorem p_mem_max (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [ArtinGalois.ReciprocityTheoremAssembly.IsO p O] :
    (p : O) ∈ maximalIdeal O := by
  obtain ⟨Q, hQ, e⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := O) (maximalIdeal ℤ_[p])
    (IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top _))
  have h : (p : ℤ_[p]) ∈ maximalIdeal ℤ_[p] := by
    rw [PadicInt.maximalIdeal_eq_span_p]; exact Ideal.mem_span_singleton_self _
  rw [← e, Ideal.mem_comap, map_natCast] at h
  rwa [← IsLocalRing.eq_maximalIdeal hQ]

theorem residue_finite (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [ArtinGalois.ReciprocityTheoremAssembly.IsO p O] :
    Finite (ResidueField O) := by
  classical
  obtain ⟨n, F, hF⟩ := Module.Finite.exists_fin' ℤ_[p] O
  let g : Fin n → O := fun i => F (fun j => if i = j then 1 else 0)
  refine Finite.of_surjective
    (fun c : Fin n → Fin p => ∑ i, ((c i : ℕ) : ResidueField O) * residue O (g i)) ?_
  intro y
  obtain ⟨o, rfl⟩ := residue_surjective y
  obtain ⟨c, rfl⟩ := hF o
  refine ⟨fun i => ⟨PadicInt.zmodRepr (c i), PadicInt.zmodRepr_lt_p _⟩, ?_⟩
  have hc : F c = ∑ i, c i • g i := by
    conv_lhs => rw [pi_eq_sum_univ c]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul F _ _
  rw [hc, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, map_mul]
  congr 1
  have hm : algebraMap ℤ_[p] O (c i) - (PadicInt.zmodRepr (c i) : O) ∈ maximalIdeal O := by
    have h1 := PadicInt.sub_zmodRepr_mem (c i)
    rw [PadicInt.maximalIdeal_eq_span_p] at h1
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 h1
    have : algebraMap ℤ_[p] O (c i) - (PadicInt.zmodRepr (c i) : O) =
        algebraMap ℤ_[p] O t * (p : O) := by
      rw [← map_natCast (algebraMap ℤ_[p] O), ← map_sub, ← ht, map_mul, map_natCast]
    rw [this]
    exact Ideal.mul_mem_left _ _ (p_mem_max p O)
  rw [← residue_eq_zero_iff, map_sub, map_natCast, sub_eq_zero] at hm
  exact hm.symm

end ArtinGaloisProofs.FrobeniusFiniteRings
