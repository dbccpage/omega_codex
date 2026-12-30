import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionRiemannRoch.Defs
import Gln.AnabelianGeometry.Foundations.Curves.SeparatingFunction.Lemmas

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B Classical

namespace GrdNineBUpVal

variable {κ F : Type} [Field κ] [Field F] [Algebra κ F]

theorem const_val (x : HPlace κ F) {c : κ} (hc : c ≠ 0) :
    x.1.valuation (algebraMap κ F c) = 1 :=
  GrdNineDGlue.val_one (x.2.1 c) (by rw [← map_inv₀]; exact x.2.1 _)
    ((_root_.map_ne_zero _).2 hc)

theorem uniq (x : HPlace κ F) {f : F} {c c' : κ} (h : HasValueAtPlace x f c) (h' : HasValueAtPlace x f c') :
    c = c' := by
  by_contra hne
  have hlt : x.1.valuation (algebraMap κ F (c' - c)) < 1 := by
    have e : algebraMap κ F (c' - c) = (f - algebraMap κ F c) - (f - algebraMap κ F c') := by
      rw [map_sub]; ring
    rw [e]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h h')
  rw [const_val x (sub_ne_zero.2 (Ne.symm hne))] at hlt
  exact lt_irrefl _ hlt

theorem exists_val (x : HPlace κ F) (hdeg : x.deg = 1) {f : F} (hf : f ∈ x.1) :
    ∃ c, HasValueAtPlace x f c := by
  let one : x.ring := ⟨1, x.1.one_mem⟩
  let fr : x.ring := ⟨f, hf⟩
  set M := (x.max).comap x.ring.subtype
  have hq1 : (Submodule.Quotient.mk one : x.ring ⧸ M) ≠ 0 := by
    intro h
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h
    have h' : x.1.valuation (1 : F) < 1 := h
    rw [map_one] at h'
    exact lt_irrefl _ h'
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hq1).1 hdeg (Submodule.Quotient.mk fr)
  refine ⟨c, ?_⟩
  have h2 : (Submodule.Quotient.mk (fr - c • one) : x.ring ⧸ M) = 0 := by
    rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, hc, sub_self]
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h2
  have h3 : x.1.valuation (f - c • (1 : F)) < 1 := h2
  rwa [Algebra.smul_def, mul_one] at h3

def val (x : HPlace κ F) (f : F) : κ :=
  if h : ∃ c, HasValueAtPlace x f c then h.choose else 0

theorem val_eq (x : HPlace κ F) {f : F} {c : κ} (h : HasValueAtPlace x f c) : val x f = c := by
  have he : ∃ c, HasValueAtPlace x f c := ⟨c, h⟩
  rw [val, dif_pos he]
  exact uniq x he.choose_spec h

theorem val_spec (x : HPlace κ F) (hdeg : x.deg = 1) {f : F} (hf : f ∈ x.1) :
    HasValueAtPlace x f (val x f) := by
  obtain ⟨c, hc⟩ := exists_val x hdeg hf
  rw [val_eq x hc]; exact hc

def placeValueLinearMap (x : HPlace κ F) (hdeg : x.deg = 1) : x.ring →ₗ[κ] κ where
  toFun f := val x f
  map_add' f g := by
    refine val_eq x ?_
    have e : ((f + g : x.ring) : F) - algebraMap κ F (val x f + val x g) =
        ((f : F) - algebraMap κ F (val x f)) + ((g : F) - algebraMap κ F (val x g)) := by
      rw [map_add]; push_cast; ring
    unfold HasValueAtPlace
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _)
      (max_lt (val_spec x hdeg f.2) (val_spec x hdeg g.2))
  map_smul' c f := by
    refine val_eq x ?_
    have e : ((c • f : x.ring) : F) - algebraMap κ F (c • val x f) =
        algebraMap κ F c * ((f : F) - algebraMap κ F (val x f)) := by
      rw [smul_eq_mul, map_mul]
      have : ((c • f : x.ring) : F) = c • (f : F) := rfl
      rw [this, Algebra.smul_def]; ring
    show x.1.valuation (((c • f : x.ring) : F) - algebraMap κ F (c • val x f)) < 1
    rw [e, map_mul]
    calc x.1.valuation (algebraMap κ F c) * x.1.valuation ((f : F) - algebraMap κ F (val x f))
        ≤ 1 * x.1.valuation ((f : F) - algebraMap κ F (val x f)) :=
          mul_le_mul' ((x.1.valuation_le_one_iff _).2 (x.2.1 c)) le_rfl
      _ = _ := one_mul _
      _ < 1 := val_spec x hdeg f.2

theorem placeValueLinearMap_apply (x : HPlace κ F) (hdeg : x.deg = 1) (f : x.ring) : placeValueLinearMap x hdeg f = val x f :=
  rfl

end GrdNineBUpVal

end G
end PadicSections
