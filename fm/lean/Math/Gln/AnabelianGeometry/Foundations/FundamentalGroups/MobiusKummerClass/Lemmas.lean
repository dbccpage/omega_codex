import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MobiusKummerClass.Statements

noncomputable section

namespace PadicSections
namespace G
namespace ConstantsUnderRingMaps

theorem kSet_map {A B : Type} [Field A] [Field B] {p : ℕ} (f : HE.Cl A →+* HE.Cl B) {x : HE.Cl A}
    (hx : x ∈ HE.kSet (K := A) p) : f x ∈ HE.kSet (K := B) p := by
  obtain ⟨n, hn, h⟩ := hx
  exact ⟨n, hn, by rw [← map_pow, h]⟩

theorem kSet_equiv {A B : Type} [Field A] [Field B] {p : ℕ} (f : HE.Cl A ≃+* HE.Cl B) (x : HE.Cl A) :
    f x ∈ HE.kSet (K := B) p ↔ x ∈ HE.kSet (K := A) p := by
  refine ⟨fun h => ?_, fun h => kSet_map (f : HE.Cl A →+* HE.Cl B) h⟩
  have := kSet_map (p := p) (f.symm : HE.Cl B →+* HE.Cl A) h
  simpa using this

theorem kSet_bijOn {A B : Type} [Field A] [Field B] {p : ℕ} (f : HE.Cl A ≃+* HE.Cl B) :
    Set.BijOn f (HE.kSet (K := A) p) (HE.kSet (K := B) p) := by
  refine ⟨fun x hx => (kSet_equiv f x).2 hx, f.injective.injOn, fun y hy => ?_⟩
  exact ⟨f.symm y, (kSet_equiv f _).1 (by simpa using hy), by simp⟩

theorem constIso_comp {A B C D : Type} [Field A] [Field B] [Field C] [Field D] {p : ℕ}
    (f : HE.Cl A ≃+* HE.Cl B) (j : HE.Cl B → HE.Cl C) (g : HE.Cl C ≃+* HE.Cl D)
    (hj : HE.ConstIso p j) : HE.ConstIso p (fun x => g (j (f x))) := by
  obtain ⟨hb, h1, hm⟩ := hj
  refine ⟨((kSet_bijOn g).comp hb).comp (kSet_bijOn f), by simp [h1], fun x hx y hy => ?_⟩
  have hx' := (kSet_equiv f x).2 hx
  have hy' := (kSet_equiv f y).2 hy
  obtain ⟨ha, hmu⟩ := hm _ hx' _ hy'
  simp [map_add, map_mul, ha, hmu]

theorem fix_adjoin {K L : Type} [Field K] [Field L] [Algebra K L] (σ : L ≃ₐ[K] L) (S : Set L)
    (hS : ∀ x ∈ S, σ x = x) : ∀ y ∈ IntermediateField.adjoin K S, σ y = y := by
  let Q : IntermediateField K L :=
    ((σ : L →+* L).eqLocusField (RingHom.id L)).toIntermediateField (fun x => by
      show (σ : L →+* L) (algebraMap K L x) = RingHom.id L (algebraMap K L x)
      simp)
  have hle : IntermediateField.adjoin K S ≤ Q := IntermediateField.adjoin_le_iff.mpr (fun x hx => by
    show (σ : L →+* L) x = RingHom.id L x
    simpa using hS x hx)
  intro y hy
  have := hle hy
  change (σ : L →+* L) y = RingHom.id L y at this
  simpa using this

theorem val_lt_one_iff {K : Type} [Field K] (w : ValuationSubring K) (x : K) :
    w.valuation x < 1 ↔ x = 0 ∨ x⁻¹ ∉ w := by
  by_cases hx : x = 0
  · simp [hx]
  · simp only [hx, false_or]
    rw [← w.valuation_le_one_iff, map_inv₀, not_le]
    have h0 : w.valuation x ≠ 0 := by simpa using hx
    constructor
    · intro h; exact one_lt_inv₀ (zero_lt_iff.mpr h0) |>.mpr h
    · intro h; exact (one_lt_inv₀ (zero_lt_iff.mpr h0)).mp h

end ConstantsUnderRingMaps
end G
end PadicSections
