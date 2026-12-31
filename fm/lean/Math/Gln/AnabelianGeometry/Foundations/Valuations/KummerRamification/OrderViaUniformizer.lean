import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PointsReconstruction.LevelCompatibility
import Gln.AnabelianGeometry.Foundations.Curves.KummerPlaces.PlacesOverAndUnder
import Gln.AnabelianGeometry.Foundations.Curves.KummerPlaces.Main

noncomputable section
namespace PadicSections
namespace G

section Act
variable {ka K : Type} [Finite ka] [Field K] {l : ℕ}

theorem aRes5H1_mem_galoisImageValuationSubring (g : Gal ka K l) (V : ValuationSubring (M ka K l)) (a : M ka K l) :
    a ∈ galoisImageValuationSubring g V ↔ g.symm a ∈ V := Iff.rfl

theorem aRes5H1_galoisImageValuationSubring_mul (g h : Gal ka K l) (V : ValuationSubring (M ka K l)) :
    galoisImageValuationSubring (g * h) V = galoisImageValuationSubring g (galoisImageValuationSubring h V) := by
  ext a
  rw [aRes5H1_mem_galoisImageValuationSubring, aRes5H1_mem_galoisImageValuationSubring, aRes5H1_mem_galoisImageValuationSubring]
  rfl

theorem aRes5H1_galoisImageValuationSubring_one (V : ValuationSubring (M ka K l)) : galoisImageValuationSubring (1 : Gal ka K l) V = V := by
  ext a
  rfl

theorem aRes5H1_mem_restrictValuationSubring (E : IntermediateField K (M ka K l)) (V : ValuationSubring (M ka K l))
    (a : E) : a ∈ restrictValuationSubring E V ↔ (a : M ka K l) ∈ V := Iff.rfl

theorem aRes5H1_val (E : IntermediateField K (M ka K l)) (V : ValuationSubring (M ka K l))
    {c t : E} (ht : t ≠ 0) {n : ℤ} (h : (restrictValuationSubring E V).valuation c = (restrictValuationSubring E V).valuation t ^ n) :
    V.valuation (c : M ka K l) = V.valuation (t : M ka K l) ^ n :=
  valuation_algebraMap_eq_zpow (F := E) (M := M ka K l) (fun _ => Iff.rfl) ht h

theorem aRes5H1_lt (E : IntermediateField K (M ka K l)) (V : ValuationSubring (M ka K l)) (c : E) :
    (restrictValuationSubring E V).valuation c < 1 ↔ V.valuation (c : M ka K l) < 1 :=
  valuation_lt_one_iff_algebraMap (F := E) (M := M ka K l) (fun _ => Iff.rfl) c

end Act

section Ord
variable {F : Type} [Field F]

theorem aRes5H1_exists_lt {V : ValuationSubring F} (hV : V ≠ ⊤) :
    ∃ a : F, a ≠ 0 ∧ V.valuation a < 1 := by
  by_contra hc
  push Not at hc
  apply hV
  rw [eq_top_iff]
  intro b _
  by_contra hb
  have hb0 : b ≠ 0 := by rintro rfl; exact hb V.zero_mem
  have h1 := hc b⁻¹ (inv_ne_zero hb0)
  rw [map_inv₀] at h1
  have h2 : 1 < V.valuation b := by
    rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact hb
  have h0 : 0 < V.valuation b := lt_trans zero_lt_one h2
  have := (one_le_inv₀ h0).1 h1
  exact absurd h2 (not_lt.2 this)

theorem aRes5H1_unif_ne {V : ValuationSubring F} (hV : V ≠ ⊤) {t : F}
    (ht : ∀ a : F, V.valuation a < 1 → V.valuation a ≤ V.valuation t) : V.valuation t ≠ 0 := by
  intro h0
  obtain ⟨a, ha0, ha⟩ := aRes5H1_exists_lt hV
  have := ht a ha
  rw [h0, le_zero_iff, Valuation.zero_iff] at this
  exact ha0 this

theorem aRes5H1_unif_eq {V : ValuationSubring F} {t t' : F} (ht : V.valuation t < 1)
    (htm : ∀ a : F, V.valuation a < 1 → V.valuation a ≤ V.valuation t) (ht' : V.valuation t' < 1)
    (htm' : ∀ a : F, V.valuation a < 1 → V.valuation a ≤ V.valuation t') :
    V.valuation t = V.valuation t' :=
  le_antisymm (htm' t ht) (htm t' ht')

theorem aRes5H1_ord_unique {V : ValuationSubring F} (hV : V ≠ ⊤) {f : F} {m m' : ℤ}
    (h : HasOrderAtValuationSubring V f m) (h' : HasOrderAtValuationSubring V f m') : m = m' := by
  obtain ⟨t, ht, htm, hv⟩ := h
  obtain ⟨t', ht', htm', hv'⟩ := h'
  have he := aRes5H1_unif_eq ht htm ht' htm'
  rw [hv', ← he] at hv
  exact zpow_injective_of_lt_one (aRes5H1_unif_ne hV htm) ht hv.symm

theorem aRes5H1_ord_of {V : ValuationSubring F} {f t : F} {m : ℤ} (ht : V.valuation t < 1)
    (htm : ∀ a : F, V.valuation a < 1 → V.valuation a ≤ V.valuation t)
    (h : HasOrderAtValuationSubring V f m) : V.valuation f = V.valuation t ^ m := by
  obtain ⟨t', ht', htm', hv⟩ := h
  rw [hv, aRes5H1_unif_eq ht' htm' ht htm]

end Ord

end G
end PadicSections
end
