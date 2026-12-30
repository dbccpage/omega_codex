import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.Transitivity
import Gln.AnabelianGeometry.Foundations.Valuations.TowerPlaces.SimpleRootUniqueness

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem valuation_ringEquiv_lt_one_of_mem_iff {M : Type} [Field M] {W W' : ValuationSubring M} (σ : M ≃+* M)
    (hσ : ∀ x, σ x ∈ W' ↔ x ∈ W) {x : M} (hx : W.valuation x < 1) : W'.valuation (σ x) < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at hx ⊢
  rcases hx with h | h
  · left; rw [h, map_zero]
  · right
    rw [← map_inv₀, hσ]
    exact h

theorem valuation_eq_one_of_sub_const_lt_one₃ {M A : Type} [Field M] [Field A] (W : ValuationSubring M) (αA : A →+* M)
    (hA : ∀ a, αA a ∈ W) {m : M} {a : A} (ha : a ≠ 0) (h : W.valuation (m - αA a) < 1) :
    W.valuation m = 1 := by
  have h1 : W.valuation (αA a) = 1 := by
    apply le_antisymm ((W.valuation_le_one_iff _).2 (hA a))
    have h2 := (W.valuation_le_one_iff _).2 (hA a⁻¹)
    rw [map_inv₀, map_inv₀] at h2
    have hne : W.valuation (αA a) ≠ 0 := (Valuation.ne_zero_iff _).2 ((map_ne_zero αA).2 ha)
    exact (inv_le_one₀ (zero_lt_iff.2 hne)).1 h2
  rw [← h1]
  exact Valuation.map_eq_of_sub_lt _ (by rw [h1]; exact h)

theorem mem_of_valuation_sub_const_lt_one {M A : Type} [Field M] [Field A] (W : ValuationSubring M) (αA : A →+* M)
    (hA : ∀ a, αA a ∈ W) {m : M} {a : A} (h : W.valuation (m - αA a) < 1) : m ∈ W := by
  have hm : m - αA a ∈ W := (W.valuation_le_one_iff _).1 h.le
  simpa using W.add_mem _ _ hm (hA a)

theorem exists_algEquiv_of_congruent_places {L F M A T : Type} [Field L] [Field F] [Field M] [Field A] [Field T]
    [Algebra L F] [Algebra F M] [Algebra L T] [IsGalois F M] [Algebra.IsSeparable L T]
    (io : T →+* M) (hio : ∀ a : L, io (algebraMap L T a) = algebraMap F M (algebraMap L F a))
    (αA : A →+* M) (hαF : ∀ a, ∃ f, αA a = algebraMap F M f) (xi : T →+* A)
    (W W' : ValuationSubring M) (hA : ∀ a, αA a ∈ W) (hA' : ∀ a, αA a ∈ W')
    (hW : ∀ y, W.valuation (io y - αA (xi y)) < 1) (hW' : ∀ y, W'.valuation (io y - αA (xi y)) < 1)
    (hF : ∀ f : F, algebraMap F M f ∈ W ↔ algebraMap F M f ∈ W') :
    ∃ j : M ≃ₐ[F] M, (∀ y, j (io y) = io y) ∧ ∀ m, j m ∈ W' ↔ m ∈ W := by
  obtain ⟨σ, hσ⟩ := PadicSections.K.S3ValT.main F M inferInstance W W' hF
  refine ⟨σ, fun y => ?_, hσ⟩
  have hfixA : ∀ a, σ (αA a) = αA a := fun a => by
    obtain ⟨f, hf⟩ := hαF a
    rw [hf, AlgEquiv.commutes]
  have hfixL : ∀ c : L, σ (io (algebraMap L T c)) = io (algebraMap L T c) := fun c => by
    rw [hio, AlgEquiv.commutes]
  set g : L →+* M := io.comp (algebraMap L T)
  set p : M[X] := (minpoly L y).map g
  have hev : ∀ z : M, ∀ h : M →+* M, (∀ c, h (g c) = g c) →
      h ((minpoly L y).eval₂ g z) = (minpoly L y).eval₂ g (h z) := fun z h hh => by
    rw [Polynomial.hom_eval₂]
    congr 1
    exact RingHom.ext hh
  have hr1 : p.eval (io y) = 0 := by
    rw [Polynomial.eval_map, show io y = io y from rfl, ← Polynomial.hom_eval₂]
    · have : (minpoly L y).eval₂ (algebraMap L T) y = 0 := minpoly.aeval L y
      rw [this, map_zero]
  have hr2 : p.eval (σ (io y)) = 0 := by
    have hh := hev (io y) (σ : M →+* M) (fun c => hfixL c)
    have h0 : (minpoly L y).eval₂ g (io y) = 0 := by rw [← Polynomial.eval_map]; exact hr1
    rw [Polynomial.eval_map]
    change (minpoly L y).eval₂ g ((σ : M →+* M) (io y)) = 0
    rw [← hh, h0, map_zero]
  have hcoef : ∀ i, p.coeff i ∈ W' := fun i => by
    rw [Polynomial.coeff_map]
    exact mem_of_valuation_sub_const_lt_one W' αA hA' (hW' _)
  have h1 : io y ∈ W' := mem_of_valuation_sub_const_lt_one W' αA hA' (hW' y)
  have h2 : σ (io y) ∈ W' := (hσ _).2 (mem_of_valuation_sub_const_lt_one W αA hA (hW y))
  have hd : W'.valuation (σ (io y) - io y) < 1 := by
    have e : σ (io y) - io y = σ (io y - αA (xi y)) - (io y - αA (xi y)) := by
      rw [map_sub, hfixA]; ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _)
      (max_lt (valuation_ringEquiv_lt_one_of_mem_iff (σ : M ≃+* M) hσ (hW y)) (hW' y))
  have hsep : (minpoly L y).Separable := Algebra.IsSeparable.isSeparable L y
  have hder : Polynomial.aeval y (Polynomial.derivative (minpoly L y)) ≠ 0 :=
    hsep.aeval_derivative_ne_zero (minpoly.aeval L y)
  have hu : W'.valuation (p.derivative.eval (io y)) = 1 := by
    rw [Polynomial.derivative_map, Polynomial.eval_map, ← Polynomial.hom_eval₂]
    exact valuation_eq_one_of_sub_const_lt_one₃ W' αA hA' (a := xi _) ((map_ne_zero xi).2 hder) (hW' _)
  exact (root_eq_of_congr_of_derivative_unit W' p hcoef h1 h2 hr1 hr2 hd hu).symm

end G
end PadicSections
