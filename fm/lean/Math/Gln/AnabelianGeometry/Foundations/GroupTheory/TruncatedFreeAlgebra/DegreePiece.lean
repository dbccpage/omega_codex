import Mathlib
import Gln.AnabelianGeometry.Foundations.GroupTheory.TruncatedFreeAlgebra.Commutators

noncomputable section

open Classical
open scoped commutatorElement

namespace PadicSections
namespace G

variable {R : Type} [CommRing R] {X : Type}

local notation "TT" => MonoidAlgebra R (FreeMonoid X)

def wordDegreePiece (p : ℕ) : TT →+ TT where
  toFun x := MonoidAlgebra.ofCoeff (x.coeff.filter (fun w => freeMonoidWordLength w = p))
  map_zero' := by
    apply MonoidAlgebra.coeff_injective
    simp [Finsupp.filter_zero]
  map_add' x y := by
    apply MonoidAlgebra.coeff_injective
    simp [MonoidAlgebra.coeff_add, Finsupp.filter_add]

theorem wordDegreePiece_coeff (p : ℕ) (x : TT) (w : FreeMonoid X) :
    (wordDegreePiece p x).coeff w = if freeMonoidWordLength w = p then x.coeff w else 0 := by
  show (x.coeff.filter _) w = _
  rw [Finsupp.filter_apply]

theorem wordDegreePiece_F {p : ℕ} {x : TT} (h : coeffsVanishBelowLength (p + 1) x) :
    wordDegreePiece p x = 0 := by
  apply MonoidAlgebra.coeff_injective
  ext w
  rw [wordDegreePiece_coeff]
  split_ifs with hw
  · rw [h w (by omega)]; rfl
  · rfl

def isHomogeneousOfWordDegree (p : ℕ) (x : TT) : Prop :=
  ∀ w, freeMonoidWordLength w ≠ p → x.coeff w = 0

theorem wordDegreePiece_eq_self_of_isHomogeneous {p : ℕ} {x : TT} (h : isHomogeneousOfWordDegree p x) :
    wordDegreePiece p x = x := by
  apply MonoidAlgebra.coeff_injective
  ext w
  rw [wordDegreePiece_coeff]
  split_ifs with hw
  · rfl
  · rw [h w hw]

theorem isHomogeneousOfWordDegree_F {p : ℕ} {x : TT} (h : isHomogeneousOfWordDegree p x) :
    coeffsVanishBelowLength p x := fun w hw => h w (by omega)

theorem isHomogeneousOfWordDegree_mul {p q : ℕ} {x y : TT} (hx : isHomogeneousOfWordDegree p x)
    (hy : isHomogeneousOfWordDegree q y) : isHomogeneousOfWordDegree (p + q) (x * y) :=
  coeff_mul_eq_zero_off_lengths (fun n => n = p) (fun n => n = q) (fun n => n = p + q)
    (fun a b ha hb => by omega) x y hx hy

theorem isHomogeneousOfWordDegree_sub {p : ℕ} {x y : TT} (hx : isHomogeneousOfWordDegree p x)
    (hy : isHomogeneousOfWordDegree p y) : isHomogeneousOfWordDegree p (x - y) := by
  intro w hw
  rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply, hx w hw, hy w hw, sub_zero]

theorem isHomogeneousOfWordDegree_of (g : X) :
    isHomogeneousOfWordDegree 1 (MonoidAlgebra.single (FreeMonoid.of g) (1 : R)) := by
  intro w hw
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
  rintro rfl
  exact hw (by simp [freeMonoidWordLength])

theorem LT_U {m p : ℕ} {u : (truncatedFreeAlgebra R X m)ˣ} {z : TT}
    (h : hasLeadingTermInDegree m p u z) : u ∈ truncatedUnitFiltration m p := by
  obtain ⟨hz, a, ha, ha1⟩ := h
  refine ⟨a, ha, ?_⟩
  have : a - 1 = (a - 1 - z) + z := by abel
  rw [this]
  exact coeffsVanishBelowLength_add (coeffsVanishBelowLength_mono (by omega) ha1) hz

def unitLeadingDegreePiece (p : ℕ) (hp : 1 ≤ p) :
    (truncatedUnitFiltration (R := R) (X := X) (p + 1) p) →* Multiplicative TT where
  toFun u := Multiplicative.ofAdd (wordDegreePiece p (Classical.choose u.2 - 1))
  map_one' := by
    have h := Classical.choose_spec (1 : truncatedUnitFiltration (R := R) (X := X) (p + 1) p).2
    have e : ((Classical.choose (1 : truncatedUnitFiltration (R := R) (X := X) (p + 1) p).2 : TT) :
        truncatedFreeAlgebra R X (p + 1)) = ((1 : TT) : truncatedFreeAlgebra R X (p + 1)) := by
      rw [h.1]; rfl
    rw [truncatedFreeAlgebra_coe_eq_iff] at e
    rw [wordDegreePiece_F e]; rfl
  map_mul' u v := by
    have hu := Classical.choose_spec u.2
    have hv := Classical.choose_spec v.2
    have huv := Classical.choose_spec (u * v).2
    have e : ((Classical.choose (u * v).2 : TT) : truncatedFreeAlgebra R X (p + 1)) =
        ((Classical.choose u.2 * Classical.choose v.2 : TT) : truncatedFreeAlgebra R X (p + 1)) := by
      rw [huv.1, RingCon.coe_mul, hu.1, hv.1]; rfl
    rw [truncatedFreeAlgebra_coe_eq_iff] at e
    have e2 : Classical.choose (u * v).2 - 1 =
        (Classical.choose (u * v).2 - Classical.choose u.2 * Classical.choose v.2) +
        ((Classical.choose u.2 - 1) * (Classical.choose v.2 - 1)) +
        (Classical.choose u.2 - 1) + (Classical.choose v.2 - 1) := by noncomm_ring
    have h3 := coeffsVanishBelowLength_mono (show p + 1 ≤ p + p by omega) (coeffsVanishBelowLength_mul hu.2 hv.2)
    apply Multiplicative.toAdd.injective
    show wordDegreePiece p (Classical.choose (u * v).2 - 1) =
      wordDegreePiece p (Classical.choose u.2 - 1) + wordDegreePiece p (Classical.choose v.2 - 1)
    rw [e2, map_add, map_add, map_add, wordDegreePiece_F e, wordDegreePiece_F h3, zero_add,
      zero_add]

theorem unitLeadingDegreePiece_eq (p : ℕ) (hp : 1 ≤ p)
    (u : truncatedUnitFiltration (R := R) (X := X) (p + 1) p) (a : TT)
    (ha : (a : truncatedFreeAlgebra R X (p + 1)) = u.1) :
    Multiplicative.toAdd (unitLeadingDegreePiece p hp u) = wordDegreePiece p (a - 1) := by
  have hu := Classical.choose_spec u.2
  have e : ((Classical.choose u.2 : TT) : truncatedFreeAlgebra R X (p + 1)) =
      (a : truncatedFreeAlgebra R X (p + 1)) := by rw [hu.1, ha]
  rw [truncatedFreeAlgebra_coe_eq_iff] at e
  have e2 : Classical.choose u.2 - 1 = (Classical.choose u.2 - a) + (a - 1) := by abel
  show wordDegreePiece p (Classical.choose u.2 - 1) = _
  rw [e2, map_add, wordDegreePiece_F e, zero_add]

theorem truncatedUnitFiltration_le_of_le {m p q : ℕ} (h : p ≤ q) :
    truncatedUnitFiltration (R := R) (X := X) m q ≤ truncatedUnitFiltration m p := by
  rintro u ⟨a, ha, ha1⟩
  exact ⟨a, ha, coeffsVanishBelowLength_mono h ha1⟩

theorem commutator_mem_unitFiltration_add {m p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {u v : (truncatedFreeAlgebra R X m)ˣ} (hu : u ∈ truncatedUnitFiltration m p)
    (hv : v ∈ truncatedUnitFiltration m q) : ⁅u, v⁆ ∈ truncatedUnitFiltration m (p + q) := by
  obtain ⟨c, hc, -⟩ := (truncatedUnitFiltration m 1).inv_mem (truncatedUnitFiltration_le_of_le hp hu)
  obtain ⟨d, hd, -⟩ := (truncatedUnitFiltration m 1).inv_mem (truncatedUnitFiltration_le_of_le hq hv)
  obtain ⟨a, ha, ha1⟩ := hu
  obtain ⟨b, hb, hb1⟩ := hv
  refine ⟨(a * b - b * a) * (c * d) + 1, ?_, ?_⟩
  · rw [val_commutator_units_eq, RingCon.coe_add, RingCon.coe_mul, RingCon.coe_sub, RingCon.coe_mul,
      RingCon.coe_mul, RingCon.coe_mul, RingCon.coe_one, ha, hb, hc, hd]
  · have e : (a * b - b * a) * (c * d) + 1 - 1 =
        ((a - 1) * (b - 1) - (b - 1) * (a - 1)) * (c * d) := by noncomm_ring
    rw [e]
    have h1 : coeffsVanishBelowLength (p + q) ((a - 1) * (b - 1) - (b - 1) * (a - 1)) :=
      coeffsVanishBelowLength_sub (coeffsVanishBelowLength_mul ha1 hb1)
        (by rw [Nat.add_comm]; exact coeffsVanishBelowLength_mul hb1 ha1)
    simpa using coeffsVanishBelowLength_mul h1 (coeffsVanishBelowLength_zero (c * d))

end G
end PadicSections
