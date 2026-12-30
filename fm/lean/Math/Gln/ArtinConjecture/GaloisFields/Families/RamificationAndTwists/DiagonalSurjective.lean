import Gln.ArtinConjecture.GaloisFields.Families.CyclicDescent.DescentStatements
import Gln.ArtinConjecture.GaloisFields.Families.CyclicDescent.MinimalPrime
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
namespace ArtinGaloisProofs.DiagonalSurjective

theorem mu_mem {K : Type} [Field K] (O : Subring K) (N : ℕ) (hN : 0 < N)
    (h : Nat.card (Multiplicative (ZMod N) →* Oˣ) = N) (z : K) (hz : z ^ N = 1) : z ∈ O := by
  classical
  haveI : NeZero N := ⟨hN.ne'⟩
  haveI : Finite (Multiplicative (ZMod N) →* Oˣ) := Nat.finite_of_card_ne_zero (by omega)
  haveI : Fintype (Multiplicative (ZMod N) →* Oˣ) := Fintype.ofFinite _
  let F : (Multiplicative (ZMod N) →* Oˣ) → K := fun φ => ((φ (Multiplicative.ofAdd 1) : O) : K)
  have hgen : ∀ x : Multiplicative (ZMod N), x = Multiplicative.ofAdd (1 : ZMod N) ^ (Multiplicative.toAdd x).val := by
    intro x
    rw [← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val]
    rfl
  have hF : Function.Injective F := by
    intro φ ψ hφψ
    have h1 : φ (Multiplicative.ofAdd 1) = ψ (Multiplicative.ofAdd 1) := by
      apply Units.ext; apply Subtype.ext; exact hφψ
    refine MonoidHom.ext fun x => ?_
    rw [hgen x, map_pow, map_pow, h1]
  have hroot : ∀ φ, F φ ^ N = 1 := by
    intro φ
    have : (Multiplicative.ofAdd (1 : ZMod N)) ^ N = 1 := by
      rw [← ofAdd_nsmul, nsmul_one, ZMod.natCast_self]; rfl
    have h2 : φ (Multiplicative.ofAdd 1) ^ N = 1 := by rw [← map_pow, this, map_one]
    simp only [F]
    rw [← Subring.coe_pow, ← Units.val_pow_eq_pow_val, h2]
    simp
  by_contra hzO
  have hsub : insert z (Finset.univ.image F) ⊆ Polynomial.nthRootsFinset N (1 : K) := by
    intro x hx
    rw [Polynomial.mem_nthRootsFinset hN]
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hz
    · obtain ⟨φ, -, rfl⟩ := Finset.mem_image.1 hx
      exact hroot φ
  have hnot : z ∉ Finset.univ.image F := by
    intro hx
    obtain ⟨φ, -, rfl⟩ := Finset.mem_image.1 hx
    exact hzO (φ (Multiplicative.ofAdd 1) : O).2
  have hc1 := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hF, Finset.card_univ,
    ← Nat.card_eq_fintype_card, h] at hc1
  have hc2 : (Polynomial.nthRootsFinset N (1 : K)).card ≤ N :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots N 1)
  omega

theorem diag_surj (O : Type) [CommRing O] (m f : ℕ) [NeZero f] : Function.Surjective (ArtinGalois.FA.diag O m f) := by
  intro x
  refine ⟨MvPowerSeries.rename (fun i : Fin m => (i, (0 : ZMod f))) x, ?_⟩
  simp only [ArtinGalois.FA.diag]
  rw [MvPowerSeries.rename_rename]
  exact MvPowerSeries.rename_id_apply x

end ArtinGaloisProofs.DiagonalSurjective
