import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ErasingExistence.DerivationContinuity

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.ErasingExistenceDerivation
open IsLocalRing Filter Topology

variable {T D : Type} [CommRing T] [CommRing D] [IsLocalRing D] [IsNoetherianRing D] {G : Type} [TopologicalSpace G]

theorem isCont_map_hom [IsLocalRing T] (φ : T →+* D) [IsLocalHom φ] {f : G → T} (hf : ArtinSoluble.IsCont T f) :
    ArtinSoluble.IsCont D (φ ∘ f) := by
  obtain ⟨N, -, hm, hc⟩ := hf
  refine ⟨Ideal.map φ N, IsNoetherian.noetherian _, fun t => Ideal.mem_map_of_mem φ (hm t), fun k t => ?_⟩
  filter_upwards [hc k t] with t' ht'
  rw [ringJacobson_eq_maximalIdeal] at ht' ⊢
  rw [Ideal.smul_eq_mul] at ht' ⊢
  have m := Ideal.mem_map_of_mem φ ht'
  rw [Ideal.map_mul, Ideal.map_pow, map_sub] at m
  have le : (maximalIdeal T).map φ ≤ maximalIdeal D := Ideal.map_le_iff_le_comap.2 fun y hy => map_nonunit φ y hy
  exact Ideal.mul_mono_left (Ideal.pow_right_mono le k) m

theorem isCont_mul {h1 h2 : G → D} (c1 : ArtinSoluble.IsCont D h1) (c2 : ArtinSoluble.IsCont D h2) :
    ArtinSoluble.IsCont D fun t => h1 t * h2 t := by
  obtain ⟨N1, -, m1, k1⟩ := c1
  obtain ⟨N2, -, m2, k2⟩ := c2
  refine ⟨(N1 : Ideal D) * N2, IsNoetherian.noetherian _, fun t => Ideal.mul_mem_mul (m1 t) (m2 t), fun k t => ?_⟩
  filter_upwards [k1 k t, k2 k t] with t' a b
  rw [ringJacobson_eq_maximalIdeal] at a b ⊢
  rw [Ideal.smul_eq_mul] at a b ⊢
  have e : h1 t' * h2 t' - h1 t * h2 t = (h1 t' - h1 t) * h2 t' + h1 t * (h2 t' - h2 t) := by ring
  rw [e]
  refine add_mem ?_ ?_
  · have := Ideal.mul_mem_mul a (m2 t')
    rwa [mul_assoc] at this
  · have := Ideal.mul_mem_mul (m1 t) b
    rwa [mul_left_comm] at this

end ArtinAllFieldsProofs.ErasingExistenceDerivation
