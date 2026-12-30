import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FiniteExtension.ResiduePowerMap
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.AlgebraicClosure

noncomputable section

namespace PadicSections
namespace G
namespace InertiaFrobeniusResidue

open Polynomial ResiduePowerAction

variable {C : Type} [Field C]

theorem inert_iff (g : HE.GK C) (w : ValuationSubring (HE.Cl C)) :
    HE.InertAt g w ↔ Acts g w 1 := by
  simp only [HE.InertAt, Acts, pow_one]

theorem fr_iff (p : ℕ) (g : HE.GK C) (w : ValuationSubring (HE.Cl C)) (d : ℕ) :
    HE.Fr p g w d ↔ 1 ≤ d ∧ Acts g w (p ^ d) := by
  simp only [HE.Fr, Acts]

theorem frob_iff (g : HE.GK C) (w : ValuationSubring (HE.Cl C)) :
    HE.FrobAt g w ↔ Acts g w (Nat.card (IsLocalRing.ResidueField (HE.below w))) := by
  simp only [HE.FrobAt, Acts]

theorem acts_mul {g h : HE.GK C} {w : ValuationSubring (HE.Cl C)} {e e' : ℕ} (hg : Acts g w e)
    (hh : Acts h w e') : Acts (g * h : HE.GK C) w (e' * e) := by
  change Acts (⇑g ∘ ⇑h) w (e' * e)
  exact ResiduePowerAction.comp hg hh

theorem acts_pow {g : HE.GK C} {w : ValuationSubring (HE.Cl C)} {e : ℕ} (hg : Acts g w e) (k : ℕ) :
    Acts (g ^ k : HE.GK C) w (e ^ k) := by
  rw [AlgEquiv.coe_pow]; exact iter hg k

theorem inert_of {F g : HE.GK C} {w : ValuationSubring (HE.Cl C)} {e : ℕ} (hF : Acts F w e)
    (hg : Acts g w e) : Acts (F * g⁻¹ : HE.GK C) w 1 := by
  have hgi : ∀ a, g (g⁻¹ a) = a := fun a => by
    rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  have hmem : ∀ a, g⁻¹ a ∈ w ↔ a ∈ w := fun a => by
    have := hg.1 (g⁻¹ a); rw [hgi] at this; exact this.symm
  refine ⟨fun a => ?_, fun a ha => ?_⟩
  · rw [AlgEquiv.mul_apply, hF.1, hmem]
  · have hb : g⁻¹ a ∈ w := (hmem a).2 ha
    have h1 := (lt_iff w ((hF.1 _).2 hb) (pow_mem hb e)).1 (hF.2 _ hb)
    have h2 := hg.2 _ hb
    rw [hgi] at h2
    have h3 := (lt_iff w ha (pow_mem hb e)).1 h2
    rw [pow_one, AlgEquiv.mul_apply, lt_iff w ((hF.1 _).2 hb) ha, h1, h3]

theorem res_pow_id (g : HE.GK C) (w : ValuationSubring (HE.Cl C)) (e : ℕ) (hg : Acts g w e) :
    ∀ y : IsLocalRing.ResidueField (HE.below w), y ^ e = y := by
  intro y
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
  have h1 := hg.2 (algebraMap C (HE.Cl C) x) x.2
  rw [AlgEquiv.commutes] at h1
  have h2 : (HE.below w).valuation ((x : C) - (x : C) ^ e) < 1 := by
    change (w.comap (algebraMap C (HE.Cl C))).valuation _ < 1
    rw [comap_valuation_lt_one_iff_map]; simpa using h1
  rw [lt_iff (HE.below w) x.2 (pow_mem x.2 e), res_pow] at h2
  exact h2.symm

theorem res_finite (p d : ℕ) (hp : p.Prime) (hd : 1 ≤ d) {κ : Type} [Field κ]
    (h : ∀ y : κ, y ^ (p ^ d) = y) : Finite κ := by
  classical
  have hP : (X ^ p ^ d - X : κ[X]) ≠ 0 :=
    FiniteField.X_pow_card_pow_sub_X_ne_zero κ (by omega) hp.one_lt
  refine Set.finite_univ_iff.1 ((X ^ p ^ d - X : κ[X]).roots.toFinset.finite_toSet.subset
    fun y _ => ?_)
  simp [Polynomial.mem_roots hP, h y]

theorem res_dvd (p n d : ℕ) (hp : p.Prime) {κ : Type} [Field κ] [Fintype κ]
    (hc : Fintype.card κ = p ^ n) (h : ∀ y : κ, y ^ (p ^ d) = y) : n ∣ d := by
  have h1 : ∀ x : κˣ, x ^ (p ^ d - 1) = 1 := by
    intro x
    apply Units.ext
    have hx := h x
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    have hpd : p ^ d = (p ^ d - 1) + 1 := (Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos)).symm
    rw [hpd, pow_succ] at hx
    exact mul_right_cancel₀ x.ne_zero (hx.trans (one_mul _).symm)
  rw [FiniteField.forall_pow_eq_one_iff, hc] at h1
  have h2 := Nat.pow_sub_one_gcd_pow_sub_one p n d
  rw [Nat.gcd_eq_left h1] at h2
  have h3 : p ^ n = p ^ Nat.gcd n d := by
    have a1 := Nat.one_le_pow n p hp.pos
    have a2 := Nat.one_le_pow (Nat.gcd n d) p hp.pos
    omega
  have h4 := Nat.pow_right_injective hp.two_le h3
  exact h4 ▸ Nat.gcd_dvd_right n d

end InertiaFrobeniusResidue
end G
end PadicSections
