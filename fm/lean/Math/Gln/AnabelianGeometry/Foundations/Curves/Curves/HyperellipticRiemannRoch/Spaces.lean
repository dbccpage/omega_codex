import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

noncomputable section

namespace PadicSections
namespace K
namespace RiemannRochSubspace₂

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F]

def RiemannRochSpace₃ (D : PadicSections.B.HDiv K F) : Submodule K F where
  carrier := {h | PadicSections.B.InL D h}
  zero_mem' := by
    show PadicSections.B.InL D 0
    intro V t _
    simp
  add_mem' := by
    intro a b ha hb
    show PadicSections.B.InL D (a + b)
    intro V t ht
    exact (V.1.valuation.map_add a b).trans (max_le (ha V t ht) (hb V t ht))
  smul_mem' := by
    intro c a ha
    show PadicSections.B.InL D (c • a)
    intro V t ht
    rw [Algebra.smul_def, map_mul]
    have hc : V.1.valuation (algebraMap K F c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
    exact (mul_le_of_le_one_left' hc).trans (ha V t ht)

theorem mem_riemannRochSubspace_iff (D : PadicSections.B.HDiv K F) (h : F) : h ∈ RiemannRochSpace₃ D ↔ PadicSections.B.InL D h := Iff.rfl

theorem unif_val_pos (V : PadicSections.B.HPlace K F) {t : F} (ht : PadicSections.B.IsUnif V t) :
    0 < V.1.valuation t := zero_lt_iff.2 (PadicSections.B.Voc_unif_ne_zero V ht)

theorem unif_val_eq (V : PadicSections.B.HPlace K F) {t t' : F} (ht : PadicSections.B.IsUnif V t)
    (ht' : PadicSections.B.IsUnif V t') : V.1.valuation t = V.1.valuation t' :=
  le_antisymm (ht'.2 t ht.1) (ht.2 t' ht'.1)

theorem riemannRochSubspace_mono {E E' : PadicSections.B.HDiv K F} (hE : E ≤ E') : RiemannRochSpace₃ E ≤ RiemannRochSpace₃ E' := by
  intro h hh V t ht
  exact (hh V t ht).trans (zpow_le_zpow_right_of_le_one₀ (unif_val_pos V ht) ht.1.le
    (by have := hE V; omega))

theorem resid (V : PadicSections.B.HPlace K F) (hV : V.deg = 1) (a : F) (ha : a ∈ V.1) :
    ∃ c : K, V.1.valuation (a - algebraMap K F c) < 1 := by
  let one : V.ring := ⟨1, V.1.one_mem⟩
  have h1 : (Submodule.Quotient.mk one : V.ring ⧸ (V.max).comap V.ring.subtype) ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero]
    intro h
    have h2 : V.1.valuation (1 : F) < 1 := h
    simp at h2
  have hd : Module.finrank K (V.ring ⧸ (V.max).comap V.ring.subtype) = 1 := hV
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ h1).1 hd (Submodule.Quotient.mk ⟨a, ha⟩)
  refine ⟨c, ?_⟩
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at hc
  have h2 : ((c • one - ⟨a, ha⟩ : V.ring) : F) ∈ V.max := Submodule.mem_comap.1 hc
  have e : ((c • one - ⟨a, ha⟩ : V.ring) : F) = algebraMap K F c - a := by
    simp [one, Algebra.smul_def]
  rw [e] at h2
  change V.1.valuation _ < 1 at h2
  rwa [Valuation.map_sub_swap] at h2

end RiemannRochSubspace₂
end K
end PadicSections

end
