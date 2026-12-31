import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaSectionDimension.LatticePairingSymmetric

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section
variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
  [Algebra K Ω] [IsScalarTower K k Ω] {h : ℕ} (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h)
include hT

theorem bicharacter_mul_eq_weilPairing (m n u : ℕ) (b : T.M) (hb : m • b ∈ T.Λ) (hl : n • (u • b) - b ∈ T.Λ)
    (t : T.M) (ht : m • t ∈ T.Λ) :
    T.χx (-(m • (n • (u • b)))) t * T.χx (m • t) (n • (u • b)) = T.ee m t b := by
  set l := n • (u • b) - b with hl'
  have e1 : n • (u • b) = b + l := by rw [hl']; abel
  have hml : m • l ∈ T.Λ := AddSubgroup.nsmul_mem _ hl m
  rw [e1, smul_add, latticePairing_neg_left T (T.Λ.add_mem hb hml), latticePairing_add_left T hb hml,
    latticePairing_add_right T ht, latticePairing_symm T hT ht hl, latticePairing_nsmul_right T hl, latticePairing_nsmul_left T hl]
  unfold PadicSections.G.ThetaVarieties.ThetaVarietyData.ee
  have h1 := latticePairing_ne_zero T (m • b) t
  have h2 := latticePairing_ne_zero T l t
  field_simp

theorem weilPairing_ne_zero (m : ℕ) (A B : T.M) : T.ee m A B ≠ 0 := by
  unfold PadicSections.G.ThetaVarieties.ThetaVarietyData.ee
  exact div_ne_zero (latticePairing_ne_zero T _ _) (latticePairing_ne_zero T _ _)

theorem exists_torsion_weilPairing_ne_of_sub_not_mem_lattice (hS2 : S2) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (m : ℕ) (hpm : ¬ p ∣ m)
    (b b' : T.M) (hb : b ∈ T.TorsionPreimageSubgroup m) (hb' : b' ∈ T.TorsionPreimageSubgroup m) (hne : b - b' ∉ T.Λ) :
    ∃ t ∈ T.TorsionPreimageSubgroup m, T.ee m t b ≠ T.ee m t b' := by
  obtain ⟨hbil, -, -, hdiag, -, -, hnd, -⟩ := hS2 p K k Ω hp hU h T hT m hpm
  by_contra hall
  push Not at hall
  have hd : b - b' ∈ T.TorsionPreimageSubgroup m := (T.TorsionPreimageSubgroup m).sub_mem hb hb'
  have h1 : ∀ t ∈ T.TorsionPreimageSubgroup m, T.ee m t (b - b') = 1 := by
    intro t ht
    have := (hbil (b - b') b' t hd hb' ht).2
    rw [sub_add_cancel, hall t ht] at this
    have hne0 := weilPairing_ne_zero T hT m t b'
    exact (mul_eq_right₀ hne0).1 this.symm
  have h2 : ∀ t ∈ T.TorsionPreimageSubgroup m, T.ee m (b - b') t = 1 := by
    intro t ht
    have hs := (T.TorsionPreimageSubgroup m).add_mem hd ht
    have e := hdiag _ hs
    rw [(hbil (b - b') t (b - b' + t) hd ht hs).1, (hbil (b - b') t (b - b') hd ht hd).2,
      (hbil (b - b') t t hd ht ht).2] at e
    rw [hdiag _ hd, hdiag _ ht, h1 t ht] at e
    simpa using e
  exact hne (hnd (b - b') hd h2)

end

end PadicSections.G.Mv
