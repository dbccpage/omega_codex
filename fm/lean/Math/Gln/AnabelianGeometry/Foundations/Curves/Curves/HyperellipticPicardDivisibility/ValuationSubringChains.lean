import Mathlib

namespace PadicSections
namespace K
namespace ValuationSubringChainComposite

open Set

variable {L : Type*} [Field L]

def chainInfValuationSubring (c : Set (Set L)) (hS : ∀ s ∈ c, ∃ O : ValuationSubring L, (O : Set L) = s)
    (hc : IsChain (· ⊆ ·) c) : ValuationSubring L where
  carrier := ⋂₀ c
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_sInter] at *
    intro s hs
    obtain ⟨O, rfl⟩ := hS s hs
    exact O.mul_mem _ _ (ha _ hs) (hb _ hs)
  one_mem' := by
    simp only [Set.mem_sInter]
    intro s hs
    obtain ⟨O, rfl⟩ := hS s hs
    exact O.one_mem
  add_mem' {a b} ha hb := by
    simp only [Set.mem_sInter] at *
    intro s hs
    obtain ⟨O, rfl⟩ := hS s hs
    exact O.add_mem _ _ (ha _ hs) (hb _ hs)
  zero_mem' := by
    simp only [Set.mem_sInter]
    intro s hs
    obtain ⟨O, rfl⟩ := hS s hs
    exact O.zero_mem
  neg_mem' {a} ha := by
    simp only [Set.mem_sInter] at *
    intro s hs
    obtain ⟨O, rfl⟩ := hS s hs
    exact O.neg_mem _ (ha _ hs)
  mem_or_inv_mem' x := by
    by_cases h : ∀ s ∈ c, x ∈ s
    · exact Or.inl (Set.mem_sInter.2 h)
    · right
      push Not at h
      obtain ⟨s0, hs0, hx⟩ := h
      obtain ⟨O0, rfl⟩ := hS s0 hs0
      have hx0 : x⁻¹ ∈ O0 := (O0.mem_or_inv_mem x).resolve_left hx
      refine Set.mem_sInter.2 fun s hs => ?_
      obtain ⟨O, rfl⟩ := hS s hs
      rcases hc.total hs hs0 with h1 | h1
      · exact (O.mem_or_inv_mem x).resolve_left (fun h => hx (h1 h))
      · exact h1 hx0

theorem mem_chainInfValuationSubring (c : Set (Set L)) (hS : ∀ s ∈ c, ∃ O : ValuationSubring L, (O : Set L) = s)
    (hc : IsChain (· ⊆ ·) c) (x : L) : x ∈ chainInfValuationSubring c hS hc ↔ ∀ s ∈ c, x ∈ s := Set.mem_sInter

theorem coe_chainInfValuationSubring (c : Set (Set L)) (hS : ∀ s ∈ c, ∃ O : ValuationSubring L, (O : Set L) = s)
    (hc : IsChain (· ⊆ ·) c) : ((chainInfValuationSubring c hS hc : ValuationSubring L) : Set L) = ⋂₀ c := rfl

theorem res_inv (O : ValuationSubring L) {x : L} (hx : x ∈ O)
    (h0 : IsLocalRing.residue O ⟨x, hx⟩ ≠ 0) :
    ∃ h : x⁻¹ ∈ O, IsLocalRing.residue O ⟨x⁻¹, h⟩ = (IsLocalRing.residue O ⟨x, hx⟩)⁻¹ := by
  have hu : IsUnit (⟨x, hx⟩ : O) := by
    by_contra hn
    exact h0 ((IsLocalRing.residue_eq_zero_iff _).2 hn)
  have hx0 : x ≠ 0 := by
    intro h
    apply h0
    have : (⟨x, hx⟩ : O) = 0 := Subtype.ext h
    rw [this, map_zero]
  obtain ⟨u, hu'⟩ := hu
  have hinv : ((u⁻¹ : Oˣ) : L) = x⁻¹ := by
    have h1 : ((u⁻¹ : Oˣ) : O) * (u : O) = 1 := by simp
    have h2 : ((u⁻¹ : Oˣ) : L) * x = 1 := by
      have := congrArg (fun t : O => (t : L)) h1
      simpa [hu'] using this
    exact eq_inv_of_mul_eq_one_left h2
  refine ⟨hinv ▸ ((u⁻¹ : Oˣ) : O).2, ?_⟩
  have e : (⟨x⁻¹, hinv ▸ ((u⁻¹ : Oˣ) : O).2⟩ : O) = ((u⁻¹ : Oˣ) : O) := Subtype.ext hinv.symm
  rw [e]
  have e2 : (⟨x, hx⟩ : O) = (u : O) := hu'.symm
  rw [e2]
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← map_mul]
  simp

def residueCompositeValuationSubring (O : ValuationSubring L) (W : ValuationSubring (IsLocalRing.ResidueField O)) :
    ValuationSubring L where
  carrier := {y | ∃ h : y ∈ O, IsLocalRing.residue O ⟨y, h⟩ ∈ W}
  mul_mem' {a b} ha hb := by
    obtain ⟨ha1, ha2⟩ := ha
    obtain ⟨hb1, hb2⟩ := hb
    refine ⟨O.mul_mem _ _ ha1 hb1, ?_⟩
    have : (⟨a * b, O.mul_mem _ _ ha1 hb1⟩ : O) = ⟨a, ha1⟩ * ⟨b, hb1⟩ := rfl
    rw [this, map_mul]
    exact W.mul_mem _ _ ha2 hb2
  one_mem' := ⟨O.one_mem, by
    have : (⟨1, O.one_mem⟩ : O) = 1 := rfl
    rw [this, map_one]; exact W.one_mem⟩
  add_mem' {a b} ha hb := by
    obtain ⟨ha1, ha2⟩ := ha
    obtain ⟨hb1, hb2⟩ := hb
    refine ⟨O.add_mem _ _ ha1 hb1, ?_⟩
    have : (⟨a + b, O.add_mem _ _ ha1 hb1⟩ : O) = ⟨a, ha1⟩ + ⟨b, hb1⟩ := rfl
    rw [this, map_add]
    exact W.add_mem _ _ ha2 hb2
  zero_mem' := ⟨O.zero_mem, by
    have : (⟨0, O.zero_mem⟩ : O) = 0 := rfl
    rw [this, map_zero]; exact W.zero_mem⟩
  neg_mem' {a} ha := by
    obtain ⟨ha1, ha2⟩ := ha
    refine ⟨O.neg_mem _ ha1, ?_⟩
    have : (⟨-a, O.neg_mem _ ha1⟩ : O) = -⟨a, ha1⟩ := rfl
    rw [this, map_neg]
    exact W.neg_mem _ ha2
  mem_or_inv_mem' x := by
    by_cases hx : x ∈ O
    · by_cases hw : IsLocalRing.residue O ⟨x, hx⟩ ∈ W
      · exact Or.inl ⟨hx, hw⟩
      · right
        have h0 : IsLocalRing.residue O ⟨x, hx⟩ ≠ 0 := fun h => hw (h ▸ W.zero_mem)
        obtain ⟨hi, hr⟩ := res_inv O hx h0
        exact ⟨hi, hr ▸ (W.mem_or_inv_mem _).resolve_left hw⟩
    · right
      have hi : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hx
      refine ⟨hi, ?_⟩
      have hlt : O.valuation x⁻¹ < 1 := by
        have h1 : ¬ O.valuation x ≤ 1 := fun h => hx ((O.valuation_le_one_iff x).1 h)
        push Not at h1
        rw [map_inv₀]
        exact inv_lt_one_of_one_lt₀ h1
      have : IsLocalRing.residue O ⟨x⁻¹, hi⟩ = 0 :=
        (IsLocalRing.residue_eq_zero_iff _).2 ((O.valuation_lt_one_iff _).2 hlt)
      rw [this]; exact W.zero_mem

theorem mem_residueCompositeValuationSubring (O : ValuationSubring L) (W : ValuationSubring (IsLocalRing.ResidueField O))
    (y : L) : y ∈ residueCompositeValuationSubring O W ↔ ∃ h : y ∈ O, IsLocalRing.residue O ⟨y, h⟩ ∈ W := Iff.rfl

end ValuationSubringChainComposite
end K
end PadicSections
