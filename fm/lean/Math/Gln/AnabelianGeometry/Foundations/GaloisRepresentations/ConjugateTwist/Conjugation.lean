import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.ConjugateTwist.Part02
import Gln.AnabelianGeometry.Foundations.Families.MarkedCurves.GaloisActionOnPlaces

noncomputable section

namespace PadicSections
namespace G
namespace ModTwoSections

open UnramifiedTowerFamily TwoAdicTowerPoints B HR GenusZeroSpecialisation Fin0

section
variable {K : Type} [Field K]

theorem valuation_two_eq_one_of_residue_two_ne_zero (u : ValuationSubring (HE.Cl K)) (h0 : ((2 : ℕ) : ClosureResidueField u) ≠ 0) :
    u.valuation (2 : HE.Cl K) = 1 := by
  have h : (2 : ClosureResidueField u) ≠ 0 := by simpa using h0
  have h2m : (2 : HE.Cl K) ∈ u := by
    have : ((2 : ℕ) : HE.Cl K) ∈ u := natCast_mem u 2
    simpa using this
  have hle : u.valuation (2 : HE.Cl K) ≤ 1 := (u.valuation_le_one_iff _).2 h2m
  refine le_antisymm hle (not_lt.1 fun hlt => h ?_)
  have hm : (⟨2, h2m⟩ : u) ∈ IsLocalRing.maximalIdeal u := (u.valuation_lt_one_iff _).2 hlt
  have := (IsLocalRing.residue_eq_zero_iff _).2 hm
  have e : (⟨2, h2m⟩ : u) = 2 := rfl
  rw [e, map_ofNat] at this
  exact this

theorem mul_mem_iff_of_relIndex_two {W W₀ : Subgroup (HE.GK K)} (hle : W ≤ W₀) (hi : W.relIndex W₀ = 2)
    {a b : HE.GK K} (ha : a ∈ W₀) (hb : b ∈ W₀) : a * b ∈ W ↔ (a ∈ W ↔ b ∈ W) := by
  have h2 : (W.subgroupOf W₀).index = 2 := hi
  have := Subgroup.mul_mem_iff_of_index_two h2 (a := ⟨a, ha⟩) (b := ⟨b, hb⟩)
  simpa [Subgroup.mem_subgroupOf] using this

theorem conj_mem_of_relIndex_two {W W₀ : Subgroup (HE.GK K)} (hle : W ≤ W₀) (hi : W.relIndex W₀ = 2)
    {ι g : HE.GK K} (hι : ι ∈ W₀) (hg : g ∈ W) : ι * g * ι⁻¹ ∈ W := by
  rw [mul_mem_iff_of_relIndex_two hle hi (W₀.mul_mem hι (hle hg)) (W₀.inv_mem hι), mul_mem_iff_of_relIndex_two hle hi hι (hle hg)]
  simp [hg, Subgroup.inv_mem_iff]

theorem mul_self_mem_of_relIndex_two {W W₀ : Subgroup (HE.GK K)} (hle : W ≤ W₀) (hi : W.relIndex W₀ = 2)
    {ι : HE.GK K} (hι : ι ∈ W₀) : ι * ι ∈ W :=
  (mul_mem_iff_of_relIndex_two hle hi hι hι).2 Iff.rfl

theorem inv_mul_mem_of_relIndex_two {W W₀ : Subgroup (HE.GK K)} (hle : W ≤ W₀) (hi : W.relIndex W₀ = 2)
    {ι x : HE.GK K} (hι : ι ∈ W₀) (hιW : ι ∉ W) (hx : x ∈ W₀) (hxW : x ∉ W) : ι⁻¹ * x ∈ W := by
  rw [mul_mem_iff_of_relIndex_two hle hi (W₀.inv_mem hι) hx, Subgroup.inv_mem_iff]
  exact iff_of_false hιW hxW

theorem inertAt_conj_act {ι i : HE.GK K} {u : ValuationSubring (HE.Cl K)} (h : HE.InertAt i u) :
    HE.InertAt (ι * i * ι⁻¹) (HE.act ι u) := by
  have := GaloisActionValuationRings.inert_conj ι⁻¹ i (HE.act ι u) (by rw [GaloisActionValuationRings.act_inv]; exact h)
  rwa [inv_inv] at this

theorem inertAt_mul_self {i : HE.GK K} {u : ValuationSubring (HE.Cl K)} (h : HE.InertAt i u) :
    HE.InertAt (i * i) u := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun a => ?_, fun a ha => ?_⟩
  · rw [AlgEquiv.mul_apply, h1, h1]
  · rw [AlgEquiv.mul_apply]
    have hia : i a ∈ u := (h1 a).2 ha
    have e : i (i a) - a = (i (i a) - i a) + (i a - a) := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (h2 _ hia) (h2 _ ha))

theorem frobenius_conj_act {p n : ℕ} {ι g : HE.GK K} {u : ValuationSubring (HE.Cl K)} (h : HE.Fr p g u n) :
    HE.Fr p (ι * g * ι⁻¹) (HE.act ι u) n := by
  obtain ⟨hn, h1, h2⟩ := h
  refine ⟨hn, fun a => ?_, fun a ha => ?_⟩
  · rw [GaloisActionValuationRings.mem_act, GaloisActionValuationRings.mem_act]
    have e : ι.symm ((ι * g * ι⁻¹) a) = g (ι.symm a) := by simp [AlgEquiv.mul_apply]
    rw [e, h1]
  · rw [GaloisActionValuationRings.mem_act] at ha
    have e0 : HE.act ι u = u.comap (ι.symm : HE.Cl K ≃+* HE.Cl K).toRingHom := rfl
    rw [e0, GaloisActionValuationRings.vlt_comap]
    have e2 : (ι.symm : HE.Cl K ≃+* HE.Cl K) ((ι * g * ι⁻¹) a - a ^ (p ^ n)) =
        g (ι.symm a) - (ι.symm a) ^ (p ^ n) := by
      simp [AlgEquiv.mul_apply]
    rw [e2]; exact h2 _ ha

theorem act_ne_top₂ {ι : HE.GK K} {u : ValuationSubring (HE.Cl K)} (hu : u ≠ ⊤) : HE.act ι u ≠ ⊤ := by
  intro h
  apply hu
  rw [← GaloisActionValuationRings.act_inv ι u, h]
  ext a
  simp only [GaloisActionValuationRings.mem_act, ValuationSubring.mem_top]

theorem below_act₃ (ι : HE.GK K) (u : ValuationSubring (HE.Cl K)) : HE.below (HE.act ι u) = HE.below u := by
  ext a
  show ι.symm (algebraMap K (HE.Cl K) a) ∈ u ↔ algebraMap K (HE.Cl K) a ∈ u
  rw [AlgEquiv.commutes]

def conjOnSubgroup (W : Subgroup (HE.GK K)) (ι : HE.GK K) (hN : ∀ g : W, ι * g.1 * ι⁻¹ ∈ W) : W →* W where
  toFun g := ⟨ι * g.1 * ι⁻¹, hN g⟩
  map_one' := Subtype.ext (by show ι * 1 * ι⁻¹ = 1; group)
  map_mul' a b := Subtype.ext (by show ι * (a.1 * b.1) * ι⁻¹ = (ι * a.1 * ι⁻¹) * (ι * b.1 * ι⁻¹); group)

def conjTwistedHom (W : Subgroup (HE.GK K)) (ι : HE.GK K) (hN : ∀ g : W, ι * g.1 * ι⁻¹ ∈ W)
    (s : W →* TripodPairGroup K 2) (c : TripodPairGroup K 2) : W →* TripodPairGroup K 2 :=
  (MulAut.conj c⁻¹).toMonoidHom.comp (s.comp (conjOnSubgroup W ι hN))

theorem conjTwistedHom_apply (W : Subgroup (HE.GK K)) (ι : HE.GK K) (hN : ∀ g : W, ι * g.1 * ι⁻¹ ∈ W)
    (s : W →* TripodPairGroup K 2) (c : TripodPairGroup K 2) (g : W) :
    conjTwistedHom W ι hN s c g = c⁻¹ * s ⟨ι * g.1 * ι⁻¹, hN g⟩ * c := by
  show c⁻¹ * s ⟨ι * g.1 * ι⁻¹, hN g⟩ * c⁻¹⁻¹ = _
  rw [inv_inv]

end

end ModTwoSections
end G
end PadicSections
