import Gln.ArtinConjecture.AllFieldsProofs.Selmer.ContinuousSections.MatrixSection
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SmoothMaps
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LocalSurjectionJacobsonRadical
open IsLocalRing ArtinSoluble ArtinAllFields.Gal ArtinAllFields.EF

theorem isCont_thru {T P V : Type} [TopologicalSpace T] [CommRing P] [CommRing V] [IsNoetherianRing P]
    [IsLocalRing P] (φ : P →+* V) (hφ : ∀ a ∈ maximalIdeal P, φ a ∈ Ring.jacobson V) (K : Ideal P)
    {t : P → V} (ht : Smo.Fn φ K t) {n : ℕ} {y : T → Mat n P} (hy : IsCont P y) (hK : ∀ s i j, y s i j ∈ K) :
    IsCont V fun s => (y s).map t := by
  obtain ⟨c, hc⟩ := Ideal.exists_pow_inf_eq_pow_smul (maximalIdeal P) (M := P) K
  have hmap : ∀ k, ∀ a ∈ maximalIdeal P ^ k, φ a ∈ Ring.jacobson V ^ k := fun k a ha => by
    have : (maximalIdeal P ^ k).map φ ≤ Ring.jacobson V ^ k := by
      rw [Ideal.map_pow]; exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 hφ) k
    exact this (Ideal.mem_map_of_mem φ ha)
  have hind : ∀ k, ∀ z ∈ maximalIdeal P ^ k • (maximalIdeal P ^ c • (⊤ : Submodule P P) ⊓ K),
      z ∈ K ∧ t z ∈ Ring.jacobson V ^ k := by
    intro k z hz
    refine Submodule.smul_induction_on (p := fun z => z ∈ K ∧ t z ∈ Ring.jacobson V ^ k) hz ?_ ?_
    · intro r hr w hw
      have hwK : w ∈ K := (Submodule.mem_inf.1 hw).2
      refine ⟨K.mul_mem_left r hwK, ?_⟩
      show t (r * w) ∈ _
      rw [ht.mul r w hwK]
      exact Ideal.mul_mem_right _ _ (hmap k r hr)
    · intro x y hx hy
      exact ⟨add_mem hx.1 hy.1, by rw [ht.add x hx.1 y hy.1]; exact add_mem hx.2 hy.2⟩
  apply IsCont.pi; intro i
  apply IsCont.pi; intro j
  show IsCont V fun s => t (y s i j)
  refine ⟨⊤, Module.Finite.fg_top, fun _ => Submodule.mem_top, fun k s => ?_⟩
  have hij : IsCont P fun s => y s i j := (hy.apply i).apply j
  filter_upwards [isCont_self_iff.1 hij (k + c) s] with s' hs'
  set d := y s' i j - y s i j with hd
  have hdK : d ∈ K := sub_mem (hK s' i j) (hK s i j)
  have hd1 : d ∈ maximalIdeal P ^ (k + c) • (⊤ : Submodule P P) ⊓ K := by
    refine Submodule.mem_inf.2 ⟨?_, hdK⟩
    rw [smul_eq_mul, Ideal.mul_top]; exact hs'
  rw [hc (k + c) (Nat.le_add_left c k), Nat.add_sub_cancel] at hd1
  obtain ⟨-, htd⟩ := hind k d hd1
  have e : t (y s' i j) = t d + t (y s i j) := by
    rw [← ht.add d hdK _ (hK s i j), hd, sub_add_cancel]
  rw [e, add_sub_cancel_right, smul_eq_mul, Ideal.mul_top]
  exact htd

end ArtinAllFieldsProofs.LocalSurjectionJacobsonRadical
