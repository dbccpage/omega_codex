import Mathlib
import Gln.AnabelianGeometry.Foundations.GroupTheory.TruncatedFreeAlgebra.UnitSubgroups

noncomputable section

open Classical
open scoped commutatorElement

namespace PadicSections
namespace G

variable {R : Type} [CommRing R] {X : Type}

local notation "TT" => MonoidAlgebra R (FreeMonoid X)

theorem val_commutator_units_eq {Q : Type} [Ring Q] (u v : Qˣ) :
    ((⁅u, v⁆ : Qˣ) : Q) = ((u : Q) * v - v * u) * ((u⁻¹ : Qˣ) * (v⁻¹ : Qˣ)) + 1 := by
  have h1 : (v : Q) * u * ((u⁻¹ : Qˣ) * (v⁻¹ : Qˣ)) = 1 := by
    rw [mul_assoc, ← mul_assoc (u : Q), Units.mul_inv, one_mul, Units.mul_inv]
  rw [sub_mul, h1, sub_add_cancel, commutatorElement_def]
  push_cast; simp only [mul_assoc]

def hasLeadingTermInDegree (m p : ℕ) (u : (truncatedFreeAlgebra R X m)ˣ) (z : TT) : Prop :=
  coeffsVanishBelowLength p z ∧ ∃ a : TT, (a : truncatedFreeAlgebra R X m) = u ∧
    coeffsVanishBelowLength (p + 1) (a - 1 - z)

theorem mem_truncatedUnitFiltration_one_of_leadingTerm {m p : ℕ} (hp : 1 ≤ p) {u : (truncatedFreeAlgebra R X m)ˣ} {z : TT}
    (h : hasLeadingTermInDegree m p u z) : u ∈ truncatedUnitFiltration m 1 := by
  obtain ⟨hz, a, ha, ha1⟩ := h
  refine ⟨a, ha, ?_⟩
  have : a - 1 = (a - 1 - z) + z := by abel
  rw [this]
  exact coeffsVanishBelowLength_add (coeffsVanishBelowLength_mono (by omega) ha1) (coeffsVanishBelowLength_mono hp hz)

theorem coeffsVanishBelowLength_commutator_sub {p q : ℕ} (a b c d z z' : TT) (hz : coeffsVanishBelowLength p z)
    (hz' : coeffsVanishBelowLength q z') (ha : coeffsVanishBelowLength (p + 1) (a - 1 - z))
    (hb : coeffsVanishBelowLength (q + 1) (b - 1 - z')) (hc : coeffsVanishBelowLength 1 (c - 1))
    (hd : coeffsVanishBelowLength 1 (d - 1)) :
    coeffsVanishBelowLength (p + q + 1) ((a * b - b * a) * (c * d) + 1 - 1 - (z * z' - z' * z)) := by
  set α := a - 1 - z with hα
  set β := b - 1 - z' with hβ
  set γ := c - 1 with hγ
  set δ := d - 1 with hδ
  have e : (a * b - b * a) * (c * d) + 1 - 1 - (z * z' - z' * z) =
      (z * z' - z' * z) * (γ + δ + γ * δ) +
        (z * β + α * z' + α * β - z' * α - β * z - β * α) * (1 + γ + δ + γ * δ) := by
    rw [hα, hβ, hγ, hδ]; noncomm_ring
  rw [e]
  have hzz : coeffsVanishBelowLength (p + q) (z * z' - z' * z) :=
    coeffsVanishBelowLength_sub (coeffsVanishBelowLength_mul hz hz') (by rw [Nat.add_comm]; exact coeffsVanishBelowLength_mul hz' hz)
  have hg : coeffsVanishBelowLength 1 (γ + δ + γ * δ) :=
    coeffsVanishBelowLength_add (coeffsVanishBelowLength_add hc hd) (coeffsVanishBelowLength_mono (by omega) (coeffsVanishBelowLength_mul hc hd))
  have hE : coeffsVanishBelowLength (p + q + 1) (z * β + α * z' + α * β - z' * α - β * z - β * α) := by
    have t1 : coeffsVanishBelowLength (p + q + 1) (z * β) := by
      have := coeffsVanishBelowLength_mul hz hb; rwa [← Nat.add_assoc] at this
    have t2 : coeffsVanishBelowLength (p + q + 1) (α * z') := by
      have := coeffsVanishBelowLength_mul ha hz'; exact coeffsVanishBelowLength_mono (by omega) this
    have t3 : coeffsVanishBelowLength (p + q + 1) (α * β) :=
      coeffsVanishBelowLength_mono (by omega) (coeffsVanishBelowLength_mul ha hb)
    have t4 : coeffsVanishBelowLength (p + q + 1) (z' * α) := by
      have := coeffsVanishBelowLength_mul hz' ha; exact coeffsVanishBelowLength_mono (by omega) this
    have t5 : coeffsVanishBelowLength (p + q + 1) (β * z) := by
      have := coeffsVanishBelowLength_mul hb hz; exact coeffsVanishBelowLength_mono (by omega) this
    have t6 : coeffsVanishBelowLength (p + q + 1) (β * α) :=
      coeffsVanishBelowLength_mono (by omega) (coeffsVanishBelowLength_mul hb ha)
    exact coeffsVanishBelowLength_sub (coeffsVanishBelowLength_sub (coeffsVanishBelowLength_sub
      (coeffsVanishBelowLength_add (coeffsVanishBelowLength_add t1 t2) t3) t4) t5) t6
  exact coeffsVanishBelowLength_add (coeffsVanishBelowLength_mul hzz hg)
    (by simpa using coeffsVanishBelowLength_mul hE (coeffsVanishBelowLength_zero (1 + γ + δ + γ * δ)))

theorem hasLeadingTermInDegree_commutator {m p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {u v : (truncatedFreeAlgebra R X m)ˣ} {z z' : TT} (hu : hasLeadingTermInDegree m p u z)
    (hv : hasLeadingTermInDegree m q v z') :
    hasLeadingTermInDegree m (p + q) ⁅u, v⁆ (z * z' - z' * z) := by
  obtain ⟨c, hc, hc1⟩ := (truncatedUnitFiltration m 1).inv_mem (mem_truncatedUnitFiltration_one_of_leadingTerm hp hu)
  obtain ⟨d, hd, hd1⟩ := (truncatedUnitFiltration m 1).inv_mem (mem_truncatedUnitFiltration_one_of_leadingTerm hq hv)
  obtain ⟨hz, a, ha, ha1⟩ := hu
  obtain ⟨hz', b, hb, hb1⟩ := hv
  refine ⟨coeffsVanishBelowLength_sub (coeffsVanishBelowLength_mul hz hz')
    (by rw [Nat.add_comm]; exact coeffsVanishBelowLength_mul hz' hz), (a * b - b * a) * (c * d) + 1, ?_,
    coeffsVanishBelowLength_commutator_sub a b c d z z' hz hz' ha1 hb1 hc1 hd1⟩
  rw [val_commutator_units_eq, RingCon.coe_add, RingCon.coe_mul, RingCon.coe_sub, RingCon.coe_mul,
    RingCon.coe_mul, RingCon.coe_mul, RingCon.coe_one, ha, hb, hc, hd]

theorem exists_eq_of_of_wordLength_eq_one {w : FreeMonoid X} (h : freeMonoidWordLength w = 1) :
    ∃ g, w = FreeMonoid.of g := by
  unfold freeMonoidWordLength at h
  obtain ⟨g, hg⟩ := List.length_eq_one_iff.1 h
  exact ⟨g, FreeMonoid.toList.injective (by rw [hg]; rfl)⟩

theorem coeff_one_of (g : X) : (1 : TT).coeff (FreeMonoid.of g) = 0 := by
  rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
  intro h
  have := congrArg freeMonoidWordLength h
  simp [freeMonoidWordLength] at this

theorem coeffsVanishBelowLength_two (a : TT) (h0 : a.coeff 1 = 0)
    (h1 : ∀ g, a.coeff (FreeMonoid.of g) = 0) : coeffsVanishBelowLength 2 a := by
  intro w hw
  rcases Nat.lt_succ_iff_lt_or_eq.1 hw with h | h
  · rw [freeMonoidWordLength_eq_zero (w := w) (by omega)]; exact h0
  · obtain ⟨g, rfl⟩ := exists_eq_of_of_wordLength_eq_one h; exact h1 g

theorem coeff_of_mul_eq_add (a b : TT) (ha : coeffsVanishBelowLength 1 (a - 1))
    (hb : coeffsVanishBelowLength 1 (b - 1)) (g : X) :
    (a * b).coeff (FreeMonoid.of g) = a.coeff (FreeMonoid.of g) + b.coeff (FreeMonoid.of g) := by
  have e : a * b = (a - 1) * (b - 1) + (a - 1) + (b - 1) + 1 := by noncomm_ring
  have h2 := coeffsVanishBelowLength_mul ha hb
  have hl : freeMonoidWordLength (FreeMonoid.of g) < 1 + 1 := by simp [freeMonoidWordLength]
  rw [e]
  simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_sub, Finsupp.sub_apply,
    h2 _ hl, coeff_one_of]
  ring

def linearCoeffMonoidHom (m : ℕ) (hm : 2 ≤ m) (g : X) :
    (truncatedUnitFiltration (R := R) (X := X) m 1) →* Multiplicative R where
  toFun u := Multiplicative.ofAdd ((Classical.choose u.2).coeff (FreeMonoid.of g))
  map_one' := by
    have h := Classical.choose_spec (1 : truncatedUnitFiltration (R := R) (X := X) m 1).2
    have e : (Classical.choose (1 : truncatedUnitFiltration (R := R) (X := X) m 1).2 : TT) =
        ((1 : TT) : truncatedFreeAlgebra R X m) := by rw [h.1]; rfl
    rw [truncatedFreeAlgebra_coe_eq_iff] at e
    have := e (FreeMonoid.of g) (by simp [freeMonoidWordLength]; omega)
    rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply, sub_eq_zero, coeff_one_of] at this
    rw [this]; rfl
  map_mul' u v := by
    have hu := Classical.choose_spec u.2
    have hv := Classical.choose_spec v.2
    have huv := Classical.choose_spec (u * v).2
    have e : ((Classical.choose (u * v).2 : TT) : truncatedFreeAlgebra R X m) =
        ((Classical.choose u.2 * Classical.choose v.2 : TT) : truncatedFreeAlgebra R X m) := by
      rw [huv.1, RingCon.coe_mul, hu.1, hv.1]; rfl
    rw [truncatedFreeAlgebra_coe_eq_iff] at e
    have := e (FreeMonoid.of g) (by simp [freeMonoidWordLength]; omega)
    rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply, sub_eq_zero,
      coeff_of_mul_eq_add _ _ hu.2 hv.2] at this
    rw [this]; rfl

theorem linearCoeffMonoidHom_eq (m : ℕ) (hm : 2 ≤ m) (g : X)
    (u : truncatedUnitFiltration (R := R) (X := X) m 1) (a : TT)
    (ha : (a : truncatedFreeAlgebra R X m) = u.1) :
    Multiplicative.toAdd (linearCoeffMonoidHom m hm g u) = a.coeff (FreeMonoid.of g) := by
  have hu := Classical.choose_spec u.2
  have e : ((Classical.choose u.2 : TT) : truncatedFreeAlgebra R X m) = (a : truncatedFreeAlgebra R X m) := by
    rw [hu.1, ha]
  rw [truncatedFreeAlgebra_coe_eq_iff] at e
  have := e (FreeMonoid.of g) (by simp [freeMonoidWordLength]; omega)
  rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply, sub_eq_zero] at this
  exact this

end G
end PadicSections
