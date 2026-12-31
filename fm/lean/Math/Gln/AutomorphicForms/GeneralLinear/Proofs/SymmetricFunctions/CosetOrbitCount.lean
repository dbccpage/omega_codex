import Gln.AutomorphicForms.GeneralLinear.Proofs.SymmetricFunctions.CosetCountSymmetry
import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndConjugates.ScalarMatrices

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix Finset
open scoped Classical

namespace GeneralLinearForms.Proofs₂.SymmetricHeckeAdjoint
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.Proofs₂.TwistCentralCharacter

theorem orbit_sum {G : Type} [Group G] (K : Subgroup G) (t : G) (f : G → ℂ) (hf : ∀ k ∈ K, ∀ k' ∈ K, f (k * t * k') = f t)
    (hfin : (MulAction.orbit K (t : G ⧸ K)).Finite) :
    ∑ᶠ y ∈ MulAction.orbit K (t : G ⧸ K), f y.out = (MulAction.orbit K (t : G ⧸ K)).ncard * f t := by
  have h : ∀ y ∈ MulAction.orbit K (t : G ⧸ K), f y.out = f t := by
    rintro _ ⟨k, rfl⟩
    obtain ⟨k', hk'⟩ := QuotientGroup.mk_out_eq_mul K (k * t)
    show f (Quotient.out (((k : G) * t : G) : G ⧸ K)) = _
    rw [hk']; exact hf k k.2 k' k'.2
  rw [finsum_mem_congr rfl h, finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.sum_const, nsmul_eq_mul,
    Set.ncard_eq_toFinset_card _ hfin]

theorem orbit_one {G : Type} [Group G] (K : Subgroup G) (z : G) (f : G → ℂ) (hz : ∀ x, z * x = x * z)
    (hf : ∀ g, ∀ k ∈ K, f (g * k) = f g) : ∑ᶠ y ∈ MulAction.orbit K (z : G ⧸ K), f y.out = f z := by
  have horb : MulAction.orbit K (z : G ⧸ K) = {(z : G ⧸ K)} := by
    ext y; simp only [MulAction.mem_orbit_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, rfl⟩
      show (((x : G) * z : G) : G ⧸ K) = _
      rw [← hz]
      exact QuotientGroup.mk_mul_of_mem z x.2
    · rintro rfl; exact ⟨1, one_smul _ _⟩
  rw [horb, finsum_mem_singleton]
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul K z
  rw [hh, hf _ _ h.2]

theorem count {n : ℕ} {H β : Type} (Q : ℝ) (i : ℕ) (U : Finset (Fin n) → Finset H) (F : Finset (Fin n) × H → β) (O : Set β)
    (hU : ∀ I, ((U I).card : ℝ) = Q ^ inv I) (hb : Set.BijOn F {x | x.1.card = i ∧ x.2 ∈ U x.1} O) :
    O.Finite ∧ (O.ncard : ℝ) = ∑ I ∈ powersetCard i (univ : Finset (Fin n)), Q ^ inv I := by
  let T : Finset (Finset (Fin n) × H) := ((powersetCard i univ).sigma U).map (Equiv.sigmaEquivProd _ _).toEmbedding
  have hT : (T : Set _) = {x : Finset (Fin n) × H | x.1.card = i ∧ x.2 ∈ U x.1} := by
    ext ⟨I, u⟩
    simp only [T, coe_map, Set.mem_image, mem_coe, mem_sigma, mem_powersetCard, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨I', u'⟩, h, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact ⟨h.1.2, h.2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨I, u⟩, ⟨⟨subset_univ _, h1⟩, h2⟩, rfl⟩
  rw [← hT] at hb
  refine ⟨hb.image_eq ▸ T.finite_toSet.image F, ?_⟩
  rw [← hb.ncard_eq, Set.ncard_coe_finset, card_map, card_sigma]
  push_cast
  exact sum_congr rfl fun I _ => hU I

theorem blockScalar_mul_diagonal_compl {R : Type} [CommRing R] {n : ℕ} (i : ℕ) (t : Rˣ) :
    (blockScalarDiagonal i t : GL (Fin n) R) * dg (fun j => if j ∈ (univ.filter fun a : Fin n => a.val < i)ᶜ then t else 1) = blockScalarDiagonal n t := by
  apply Units.ext
  simp only [blockScalarDiagonal, dg, Units.val_mul, diagonal_mul_diagonal]
  congr 1; funext a
  by_cases h : a.val < i
  · simp [h, not_le.2 h]
  · simp [h, not_lt.1 h]

end GeneralLinearForms.Proofs₂.SymmetricHeckeAdjoint
