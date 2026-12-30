import Gln.ArtinConjecture.GaloisFields.Statements.Selmer.AdjointSelmerVanishing
import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.PoitouTateTame.Existence
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open scoped Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement ArtinSoluble ArtinSoluble.PoitouTate₃ ArtinGaloisProofs.TamePoitouTateOrthogonality
namespace ArtinGaloisProofs.AuxiliaryPrimeReciprocity

section gen
variable {M : Type} [AddCommGroup M]

theorem cyc_one {ρ : GQ → M →+ M} {H : Subgroup GQ} {h : GQ → M} (c : IsOneCocycleOn ρ H h) (one : ∀ x, ρ 1 x = x) :
    h 1 = 0 := by
  have e := c 1 H.one_mem 1 H.one_mem
  rw [one_mul, one] at e
  simpa using e

theorem smooth_extendByZero_of_cochain {F : Fld} (hF : FiniteDimensional ℚ F) {S : Ideal CharactersWithLocalConditions.Zb → Prop} (z : GQ → M)
    (h : ArtinGalois.Newton.C1S F S z) : ArtinSoluble.PoitouTate₃.IsContinuousCochain1 (ArtinGalois.Sel.cut (Gal F) z) := by
  obtain ⟨N0, hN0, hf⟩ := h
  obtain ⟨N, hN⟩ := exists_on (O := Gal F ⊓ Gal N0)
    (by rw [Subgroup.coe_inf]; exact (isOpen_gal hF).inter (isOpen_gal hN0.1))
  refine ⟨N, fun g j hj => ?_⟩
  have hj' : j ∈ Gal F ⊓ Gal N0 := hN hj
  by_cases hg : g ∈ Gal F
  · have hgj : g * j ∈ Gal F := mul_mem hg hj'.1
    simp only [ArtinGalois.Sel.cut, hg, hgj, if_true]
    exact hf g hg j hj'
  · have hgj : g * j ∉ Gal F := fun h => hg (by simpa using mul_mem h (inv_mem hj'.1))
    simp only [ArtinGalois.Sel.cut, hg, hgj, if_false]

theorem cochain_apply_inertia_eq_apply_one {F : Fld} {S : Ideal CharactersWithLocalConditions.Zb → Prop} {Y : Type} (z : GQ → Y) (h : ArtinGalois.Newton.C1S F S z)
    (P : Ideal CharactersWithLocalConditions.Zb) (hP : P.IsMaximal) (hS : ¬ S P) (j : GQ) (hj : j ∈ Ine P ⊓ Gal F) : z j = z 1 := by
  obtain ⟨N, hN, hf⟩ := h
  have := hf 1 (one_mem _) j ⟨hj.2, hN.2.2 P hP hS hj⟩
  rwa [one_mul] at this

theorem cup_inflated_of_vanishing {M' A : Type} [AddCommGroup M'] [AddCommGroup A] {ρ : GQ → M →+ M} {ρ' : GQ → M' →+ M'}
    {B : M →+ M' →+ A} {H : Subgroup GQ} {J : Set GQ} {h : GQ → M} {h' : GQ → M'}
    (z : IsOneCocycleOn ρ H h) (y : IsOneCocycleOn ρ' H h') (hJ : ∀ j ∈ J, j ∈ H) (t : Triv ρ' J)
    (h0 : ∀ j ∈ J, h j = 0) (h0' : ∀ j ∈ J, h' j = 0) : IsRightInvariantTwoCochainOn H J (cupOneOne B h h') := by
  intro a ha b hb j hj
  have hjH := hJ j hj
  have zaj : h (a * j) = h a := by rw [z a ha j hjH, h0 j hj, map_zero, add_zero]
  have yaj : h' (a * j) = h' a := by rw [y a ha j hjH, h0' j hj, map_zero, add_zero]
  have yjb : h' (j * b) = h' b := by rw [y j hjH b hb, h0' j hj, zero_add, t j hj]
  have yajb : h' (a * j * b) = h' (a * b) := by
    rw [mul_assoc, y a ha _ (mul_mem hjH hb), yjb, y a ha b hb]
  have yabj : h' (a * b * j) = h' (a * b) := by
    rw [y _ (mul_mem ha hb) j hjH, h0' j hj, map_zero, add_zero]
  refine ⟨?_, ?_⟩
  · simp only [cupOneOne, zaj, yajb, yaj]
  · simp only [cupOneOne, ← mul_assoc, yabj]
end gen

end ArtinGaloisProofs.AuxiliaryPrimeReciprocity
