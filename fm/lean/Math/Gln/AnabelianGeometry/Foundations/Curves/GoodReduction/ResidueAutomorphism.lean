import Mathlib

noncomputable section

namespace PadicSections
namespace G

def ValuationSubringRestrictAut {M : Type} [Field M] (B : ValuationSubring M) (a : M ≃+* M)
    (ha : ∀ m, a m ∈ B ↔ m ∈ B) : B ≃+* B where
  toFun b := ⟨a b, (ha b).2 b.2⟩
  invFun b := ⟨a.symm b, (ha _).1 (by simp)⟩
  left_inv b := Subtype.ext (by simp)
  right_inv b := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)

theorem valuationSubringRestrictAut_apply {M : Type} [Field M] (B : ValuationSubring M) (a : M ≃+* M)
    (ha : ∀ m, a m ∈ B ↔ m ∈ B) (b : B) : ((ValuationSubringRestrictAut B a ha b : B) : M) = a b := rfl

theorem map_ringEquiv_eq_zero_iff_of_ker_nonunits {M T : Type} [Field M] [CommRing T] (B : ValuationSubring M)
    (r : B →+* T) (hk : ∀ b : B, r b = 0 ↔ B.valuation (b : M) < 1) (e : B ≃+* B) (b : B) :
    r (e b) = 0 ↔ r b = 0 := by
  rw [hk, hk, ← ValuationSubring.valuation_lt_one_iff, ← ValuationSubring.valuation_lt_one_iff,
    IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    mem_nonunits_iff, MulEquiv.isUnit_map]

theorem ker_eq_map_ringEquiv_of_ker_nonunits {M T : Type} [Field M] [CommRing T] (B : ValuationSubring M)
    (r : B →+* T) (hk : ∀ b : B, r b = 0 ↔ B.valuation (b : M) < 1) (e : B ≃+* B) :
    RingHom.ker r = (RingHom.ker r).map (e : B →+* B) := by
  rw [Ideal.map_comap_of_equiv]
  ext b
  rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.mem_ker]
  exact (map_ringEquiv_eq_zero_iff_of_ker_nonunits B r hk e.symm b).symm

def InducedResidueAut {M T : Type} [Field M] [CommRing T] (B : ValuationSubring M)
    (r : B →+* T) (hs : Function.Surjective r) (hk : ∀ b : B, r b = 0 ↔ B.valuation (b : M) < 1)
    (e : B ≃+* B) : T ≃+* T :=
  ((RingHom.quotientKerEquivOfSurjective hs).symm.trans
    (Ideal.quotientEquiv _ _ e (ker_eq_map_ringEquiv_of_ker_nonunits B r hk e))).trans
    (RingHom.quotientKerEquivOfSurjective hs)

theorem inducedResidueAut_r {M T : Type} [Field M] [CommRing T] (B : ValuationSubring M)
    (r : B →+* T) (hs : Function.Surjective r) (hk : ∀ b : B, r b = 0 ↔ B.valuation (b : M) < 1)
    (e : B ≃+* B) (b : B) : InducedResidueAut B r hs hk e (r b) = r (e b) := by
  have h1 : (RingHom.quotientKerEquivOfSurjective hs).symm (r b) = Ideal.Quotient.mk _ b := by
    rw [RingEquiv.symm_apply_eq]; rfl
  simp only [InducedResidueAut, RingEquiv.trans_apply, h1, Ideal.quotientEquiv_mk]
  rfl

end G
end PadicSections
