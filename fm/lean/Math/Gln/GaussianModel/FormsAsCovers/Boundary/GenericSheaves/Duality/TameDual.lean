import Gln.GaussianModel.FormsAsCovers.Boundary.GenericSheaves.Duality.Defs
import Gln.GaussianModel.AllRanks.CuspForms.Dual

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Boundary.Long.Mirror

open NumberField GaussianFoundations.Ideles RamanujanBound.Cusp RamanujanBound.Cusp.Spectrum Grand.Cusp mixedEmbedding FormsAsCovers.Tests.Cusp
open scoped Matrix Matrix.Norms.Operator Classical

variable {E : Type} [Field E] [NumberField E] {k N : ℕ} {φ : GA k E → ℂ}

theorem isLip_comp {R X : Type} [NormedRing R] [NormedAddCommGroup X] {f : Rˣ → X} {g : Rˣ → Rˣ} (h : IsLip f) (c : Continuous g) (l : IsLip fun a => (g a).1) :
    IsLip fun a => f (g a) := fun C k => by
  obtain ⟨L, h⟩ := h _ (k.image c)
  obtain ⟨M, l⟩ := l C k
  exact ⟨|L| * M, fun a x b y => by grw [h _ ⟨a, x, rfl⟩ _ ⟨b, y, rfl⟩, mul_assoc, ← l a x b y, ← le_abs_self]⟩

theorem isLip_dual : IsLip fun a : GL (Fin k) (mixedSpace E) => (dual a).1 :=
  have : CompleteSpace (Matrix (Fin k) (Fin k) (mixedSpace E)) := FiniteDimensional.complete ℝ _
  isLip_smooth (F := fun a => (Ring.inverse a)ᵀ) (fun a => (Matrix.transposeLinearEquiv (Fin k) (Fin k) ℝ (mixedSpace E)).toContinuousLinearMap.contDiff.contDiffAt.comp _
    (contDiffAt_ringInverse ℝ a)) fun a => by rw [Ring.inverse_unit]; rfl

theorem isCusp_form (c : IsCusp φ) : IsCusp (form φ) := c.dual

theorem isTame_form (t : IsTame N φ) : IsTame N (form φ) where
  left γ g := by rw [form, map_mul, dual_global, t.left, form]
  level h m g := by
    have (a : GA k E) (i j) : (a.1ᵀ - 1) i j = (a.1 - 1) j i := by simp [Matrix.one_apply, eq_comm]
    rw [form, map_mul, t.level _ ⟨fun i j => (this h⁻¹ i j).symm ▸ m.2 j i, fun i j => (this h i j).symm ▸ m.1 j i⟩, form]
  lipschitz g := by
    have (a : GL (Fin k) (mixedSpace E)) : dual (archGL a) = archGL (dual a) := GA.ext (by simp [compArch_dual]) (by simp [comp_dual])
    simpa only [form, map_inv, map_mul, this] using isLip_comp (t.lipschitz (dual g)) continuous_dual isLip_dual
  decays a := by
    obtain ⟨B, b⟩ := height_dual k E
    obtain ⟨C, c⟩ := t.decays (k * a)
    refine ⟨|B| ^ a * C, fun g => ?_⟩
    have := height_pos g
    have := height_pos (dual g)
    grw [← c (dual g), ← mul_assoc, pow_mul, ← mul_pow, form]
    gcongr
    exact (b (dual g)).trans (by gcongr; exact le_abs_self B)

end FormsAsCovers.Boundary.Long.Mirror
