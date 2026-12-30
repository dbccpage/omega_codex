import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.CurveQuotient.QuotientGenusZero

namespace AbsoluteGrothendieck.LocalLinesDensityOne.CurveQuotient
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M0 Mf : Type} [Field M0] [Algebra (RatFunc k) M0]
  [FiniteDimensional (RatFunc k) M0] [Algebra k M0] [IsScalarTower k (RatFunc k) M0] [Field Mf]
  [Algebra (RatFunc k) Mf] [FiniteDimensional (RatFunc k) Mf] [Algebra k Mf] [IsScalarTower k (RatFunc k) Mf]
  [Algebra M0 Mf] [FiniteDimensional M0 Mf] [IsScalarTower k M0 Mf]
  {n' m : ℕ} {b : Fin n' → Place k Mf} {cb : Fin n' → Fin (m + 3)}
  {H : Subgroup (RingAut Mf)} (hM : ∀ h ∈ H, ∀ z : M0, h (algebraMap M0 Mf z) = algebraMap M0 Mf z)
  (htr : ∀ V W : Place k Mf, placeUnder₂ M0 V = placeUnder₂ M0 W → ∃ h ∈ H, ∀ z, z ∈ V.1 ↔ h z ∈ W.1)
  (hb : Function.Injective b) (hc : Function.Surjective cb)
  (hcl : ∀ h ∈ H, ∀ i, ∃ j, cb j = cb i ∧ ∀ z, z ∈ (b i).1 ↔ h z ∈ (b j).1)
  (hcl2 : ∀ i j, cb i = cb j → ∃ h ∈ H, ∀ z, z ∈ (b i).1 ↔ h z ∈ (b j).1)
  [Finite H] (hN : Module.finrank M0 Mf = Nat.card H)
  (hg : 2 * FunctionFieldAdelesRiemannRoch.gen k Mf + n' ≤ Nat.card H * (m + 1) + 2)
  (hk : ∀ h ∈ H, ∀ s : k, h (algebraMap k Mf s) = algebraMap k Mf s)
include hM htr hb hc hcl hcl2 hN hg hk

theorem qc_stab (V : Place k Mf) (hV : ∀ i, V ≠ b i) (h : RingAut Mf) (hh : h ∈ H)
    (hVh : ∀ z, z ∈ V.1 ↔ h z ∈ V.1) : h = 1 := by
  classical
  have : Fintype H := Fintype.ofFinite H
  let O : H → Place k Mf := fun g => placeComapRingEquiv₂ g.1 (fun s => ⟨s, (hk g.1 g.2 s).symm⟩) V
  have hVS : placeUnder₂ M0 V ∉ Finset.univ.image (placeUnderClass M0 b hc) := fun q => by
    obtain ⟨c, -, hc'⟩ := Finset.mem_image.1 q
    obtain ⟨j, -, hj⟩ := (place_restriction_eq_qP_iff hM htr hc hcl hcl2 V c).1 hc'.symm
    exact hV j hj
  have h1 := AbsoluteGrothendieck.ProPCurveIsomorphisms.RiemannHurwitzWithPoints₂.riemannHurwitz_with_points k M0 Mf (insert (placeUnder₂ M0 V) (Finset.univ.image (placeUnderClass M0 b hc)))
    (Finset.univ.image b ∪ Finset.univ.image O) (fun W V0 hV0 hW => by
      rcases Finset.mem_insert.1 hV0 with rfl | hV0
      · obtain ⟨g, hg, hz⟩ := htr W V (Subtype.ext hW)
        exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨⟨g, hg⟩, Finset.mem_univ _, place_ext_mem₂ fun z => (hz z).symm⟩)
      · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hV0
        obtain ⟨j, -, rfl⟩ := (place_restriction_eq_qP_iff hM htr hc hcl hcl2 W c).1 (Subtype.ext hW)
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  rw [Finset.card_insert_of_notMem hVS, Finset.card_image_of_injective _ (quotient_cusp_place_injective hM htr hb hc hcl hcl2),
    Finset.card_univ, Fintype.card_fin, hN, qc_g0 hM htr hb hc hcl hcl2 hN hg] at h1
  have h2 := Finset.card_union_le (Finset.univ.image b) (Finset.univ.image O)
  rw [Finset.card_image_of_injective _ hb, Finset.card_univ, Fintype.card_fin] at h2
  have h3 := Finset.card_image_le (s := (Finset.univ : Finset H)) (f := O)
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at h3
  have h4 : (2 * FunctionFieldAdelesRiemannRoch.gen k Mf + n' : ℤ) ≤ Nat.card H * (m + 1) + 2 := by exact_mod_cast hg
  have h5 : (Finset.univ.image O).card = (Finset.univ : Finset H).card := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    have : ((Finset.univ.image b ∪ Finset.univ.image O).card : ℤ) ≤ n' + (Finset.univ.image O).card := by
      exact_mod_cast h2
    have : ((Finset.univ.image O).card : ℤ) ≤ Nat.card H := by exact_mod_cast h3
    push_cast at h1
    have : (Nat.card H : ℤ) ≤ (Finset.univ.image O).card := by nlinarith
    omega
  have h6 := Finset.card_image_iff.1 h5
  have h7 : O ⟨h, hh⟩ = O 1 := place_ext_mem₂ fun z => (hVh z).symm.trans (Iff.rfl)
  have h8 := h6 (Finset.mem_coe.2 (Finset.mem_univ _)) (Finset.mem_coe.2 (Finset.mem_univ _)) h7
  exact congrArg Subtype.val h8

end
end AbsoluteGrothendieck.LocalLinesDensityOne.CurveQuotient
