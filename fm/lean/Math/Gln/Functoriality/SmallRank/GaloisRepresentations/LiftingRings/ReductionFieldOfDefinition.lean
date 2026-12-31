import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

namespace TameTaylorWilesSystems
namespace UnitaryFormTowers
variable {l n : ℕ} [Fact l.Prime]

theorem exists_over (K : Fld) (hK : FiniteDimensional ℚ K) {R : Rep n (Ol l)} (hR : IsRep (Gal K) R)
    (E₁ : Cf l) (hE₁ : FiniteDimensional ℚ_[l] E₁) :
    ∃ E : Cf l, E₁ ≤ E ∧ FiniteDimensional ℚ_[l] E ∧ Over E (Gal K) (red R) := by
  obtain ⟨N, hN, hker⟩ := AutomorphyLiftingStatement.exists_ker hK hR
  have hNf : FiniteDimensional ℚ N := hN
  let res : G → (N →ₐ[ℚ] Qb) := fun g => (g : Qb →ₐ[ℚ] Qb).comp N.val
  have : Finite (N →ₐ[ℚ] Qb) := inferInstance
  haveI := Fintype.ofFinite (N →ₐ[ℚ] Qb)
  let c : (N →ₐ[ℚ] Qb) → G := fun φ => if h : ∃ g ∈ Gal K, res g = φ then h.choose else 1
  have hc : ∀ g ∈ Gal K, red R g = red R (c (res g)) := by
    intro g hg
    have h : ∃ g' ∈ Gal K, res g' = res g := ⟨g, hg, rfl⟩
    have e : c (res g) = h.choose := dif_pos h
    obtain ⟨hg', he⟩ := h.choose_spec
    rw [e]
    set g' := h.choose
    have hmem : g'⁻¹ * g ∈ Gal N := CharactersWithLocalConditions.mem_Gal.2 fun x hx => by
      have h2 : g' x = g x := congrArg (fun f : N →ₐ[ℚ] Qb => f ⟨x, hx⟩) he
      simp only [AlgEquiv.mul_apply]
      rw [← h2]; exact g'.symm_apply_apply x
    have h1 := (hker _ hmem).2
    have : g = g' * (g'⁻¹ * g) := by group
    rw [this, hR.1.red g' hg' _ (hker _ hmem).1, h1, mul_one]
  let lift : kl l → Ol l := Function.surjInv (residue_surjective (R := Ol l))
  let S : Finset (Ql l) := Finset.univ.image fun t : (N →ₐ[ℚ] Qb) × Fin n × Fin n =>
    ((lift ((red R (c t.1)).val t.2.1 t.2.2) : Ol l) : Ql l)
  let E := E₁ ⊔ IntermediateField.adjoin ℚ_[l] (S : Set (Ql l))
  have hint : ∀ x ∈ (S : Set (Ql l)), IsIntegral ℚ_[l] x := fun x _ => Algebra.IsIntegral.isIntegral x
  haveI : FiniteDimensional ℚ_[l] (IntermediateField.adjoin ℚ_[l] (S : Set (Ql l))) :=
    IntermediateField.finiteDimensional_adjoin hint
  refine ⟨E, le_sup_left, IntermediateField.finiteDimensional_sup _ _, hR.1.red,
    ⟨N, hN, fun g _ hg => (hker g hg).2⟩, fun g hg i j => ?_⟩
  rw [hc g hg]
  set e := (red R (c (res g))).val i j
  have hx : ((lift e : Ol l) : Ql l) ∈ E := SetLike.le_def.1 (le_sup_right (a := E₁)) (IntermediateField.subset_adjoin _ _
    (Finset.mem_coe.2 (Finset.mem_image.2 ⟨(res g, i, j), Finset.mem_univ _, rfl⟩)))
  refine ⟨⟨(lift e : Ql l), LocalLiftingRing.mem_coefficientRing_iff.2 ⟨hx, mem_padicClosureIntegers_iff_norm_le_one₂.1 (lift e).2⟩⟩, ?_⟩
  exact Function.surjInv_eq _ e

end UnitaryFormTowers
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
set_option linter.unusedSectionVars false

namespace TameTaylorWilesSystems
namespace HeckeEigensystems
variable {l n : ℕ} [Fact l.Prime]

theorem residue_mem_range_residueMap {E : Cf l} (t : Ol l) (ht : (t : Ql l) ∈ E) : residue (Ol l) t ∈ (rs E).range :=
  ⟨⟨(t : Ql l), LocalLiftingRing.mem_coefficientRing_iff.2 ⟨ht, mem_padicClosureIntegers_iff_norm_le_one₂.1 t.2⟩⟩, rfl⟩

theorem exists_field (K : Fld) (hK : FiniteDimensional ℚ K) {R : Rep n (Ol l)} (hR : IsRep (Gal K) R)
    (E₁ : Cf l) (hE₁ : FiniteDimensional ℚ_[l] E₁) (S : Finset (Ql l)) (N : ℕ) :
    ∃ E₀ : Cf l, E₁ ≤ E₀ ∧ FiniteDimensional ℚ_[l] E₀ ∧ (∀ x ∈ S, x ∈ E₀) ∧ ∀ E : Cf l, E₀ ≤ E →
      FiniteDimensional ℚ_[l] E → (∀ g ∈ Gal K, ∀ α, (red R g).val.charpoly.IsRoot α → α ∈ (rs E).range) ∧
        N < Nat.card (rs E).range := by
  obtain ⟨N', hN, hker⟩ := AutomorphyLiftingStatement.exists_ker hK hR
  have hNf : FiniteDimensional ℚ N' := hN
  let res : G → (N' →ₐ[ℚ] Qb) := fun g => (g : Qb →ₐ[ℚ] Qb).comp N'.val
  have : Finite (N' →ₐ[ℚ] Qb) := inferInstance
  haveI := Fintype.ofFinite (N' →ₐ[ℚ] Qb)
  let c : (N' →ₐ[ℚ] Qb) → G := fun φ => if h : ∃ g ∈ Gal K, res g = φ then h.choose else 1
  have hc : ∀ g ∈ Gal K, red R g = red R (c (res g)) := by
    intro g hg
    have h : ∃ g' ∈ Gal K, res g' = res g := ⟨g, hg, rfl⟩
    have e : c (res g) = h.choose := dif_pos h
    obtain ⟨hg', he⟩ := h.choose_spec
    rw [e]
    set g' := h.choose
    have hmem : g'⁻¹ * g ∈ Gal N' := CharactersWithLocalConditions.mem_Gal.2 fun x hx => by
      have h2 : g' x = g x := congrArg (fun f : N' →ₐ[ℚ] Qb => f ⟨x, hx⟩) he
      simp only [AlgEquiv.mul_apply]
      rw [← h2]; exact g'.symm_apply_apply x
    have h1 := (hker _ hmem).2
    have : g = g' * (g'⁻¹ * g) := by group
    rw [this, hR.1.red g' hg' _ (hker _ hmem).1, h1, mul_one]
  let lift : kl l → Ol l := Function.surjInv (residue_surjective (R := Ol l))
  obtain ⟨Sx, hSx⟩ := Infinite.exists_subset_card_eq (kl l) (N + 1)
  let Sr : Finset (kl l) := Finset.univ.biUnion fun φ : (N' →ₐ[ℚ] Qb) =>
    (red R (c φ)).val.charpoly.roots.toFinset
  let A : Finset (Ql l) := S ∪ (Sr ∪ Sx).image fun t => ((lift t : Ol l) : Ql l)
  let E₀ := E₁ ⊔ IntermediateField.adjoin ℚ_[l] (A : Set (Ql l))
  have hint : ∀ x ∈ (A : Set (Ql l)), IsIntegral ℚ_[l] x := fun x _ => Algebra.IsIntegral.isIntegral x
  haveI : FiniteDimensional ℚ_[l] (IntermediateField.adjoin ℚ_[l] (A : Set (Ql l))) :=
    IntermediateField.finiteDimensional_adjoin hint
  have hA : ∀ x ∈ A, x ∈ E₀ := fun x hx => SetLike.le_def.1 (le_sup_right (a := E₁))
    (IntermediateField.subset_adjoin _ _ (Finset.mem_coe.2 hx))
  have hrng : ∀ E : Cf l, E₀ ≤ E → ∀ t ∈ Sr ∪ Sx, t ∈ (rs E).range := fun E hE t ht => by
    have h1 : ((lift t : Ol l) : Ql l) ∈ E := hE (hA _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ ht)))
    have := residue_mem_range_residueMap (E := E) (lift t) h1
    rwa [show residue (Ol l) (lift t) = t from Function.surjInv_eq _ t] at this
  refine ⟨E₀, le_sup_left, IntermediateField.finiteDimensional_sup _ _,
    fun x hx => hA x (Finset.mem_union_left _ hx), fun E hE hfd => ⟨fun g hg α hα => ?_, ?_⟩⟩
  · refine hrng E hE α (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨res g, Finset.mem_univ _, ?_⟩))
    rw [← hc g hg, Multiset.mem_toFinset, Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero]
    exact hα
  · have hf : Finite (rs E).range := (oEx l E hfd).1
    have hsub : (Sx : Set (kl l)) ⊆ ((rs E).range : Set (kl l)) := fun t ht =>
      hrng E hE t (Finset.mem_union_right _ ht)
    have h2 := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset, hSx] at h2
    have h3 : Nat.card (rs E).range = ((rs E).range : Set (kl l)).ncard := Nat.card_coe_set_eq _
    omega

end HeckeEigensystems
end TameTaylorWilesSystems
end
