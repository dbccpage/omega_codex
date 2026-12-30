import Gln.AnabelianGeometry.Foundations.Curves.IntegralClosureLift.PowerCongruence

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace IntegralLiftReduction

open FrobeniusLevelData FunctionFieldCuspElement

variable {X : FrobeniusLevelData}

abbrev B0 (X : FrobeniusLevelData) : Subalgebra X.Wk X.A := Algebra.adjoin X.Wk {X.Dt.y}

theorem red_mem_coordinateRing_of_mem (hX : X.IsFrobeniusLevelData) {b : X.A} (hb : b ∈ B0 X) : X.red b ∈ ReducedCoordinateRing X := by
  have hred := hX.2.2.2.2.2.2.2.2.2.2.2.1
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff.1 hx]; exact Algebra.subset_adjoin rfl
  | algebraMap r => rw [hred]; exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
  | mul x y _ _ h1 h2 => rw [map_mul]; exact mul_mem h1 h2

theorem exists_red_eq_of_mem_coordinateRing (hX : X.IsFrobeniusLevelData) {c : X.K} (hc : c ∈ ReducedCoordinateRing X) : ∃ b ∈ B0 X, X.red b = c := by
  have hred := hX.2.2.2.2.2.2.2.2.2.2.2.1
  induction hc using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff.1 hx]; exact ⟨_, Algebra.subset_adjoin rfl, rfl⟩
  | algebraMap r =>
    obtain ⟨w, rfl⟩ := IsLocalRing.residue_surjective r
    exact ⟨_, Subalgebra.algebraMap_mem _ w, hred w⟩
  | add x y _ _ h1 h2 =>
    obtain ⟨b1, hb1, e1⟩ := h1; obtain ⟨b2, hb2, e2⟩ := h2
    exact ⟨b1 + b2, add_mem hb1 hb2, by rw [map_add, e1, e2]⟩
  | mul x y _ _ h1 h2 =>
    obtain ⟨b1, hb1, e1⟩ := h1; obtain ⟨b2, hb2, e2⟩ := h2
    exact ⟨b1 * b2, mul_mem hb1 hb2, by rw [map_mul, e1, e2]⟩

def phi (hX : X.IsFrobeniusLevelData) : B0 X →+* ReducedCoordinateRing X :=
  (X.red.comp (B0 X).val.toRingHom).codRestrict (ReducedCoordinateRing X) (fun b => red_mem_coordinateRing_of_mem hX b.2)

theorem coe_coordinateRing_reduction (hX : X.IsFrobeniusLevelData) (b : B0 X) : ((phi hX b : ReducedCoordinateRing X) : X.K) = X.red b := rfl

theorem coordinateRing_reduction_surjective (hX : X.IsFrobeniusLevelData) : Function.Surjective (phi hX) := by
  intro c
  obtain ⟨b, hb, e⟩ := exists_red_eq_of_mem_coordinateRing hX c.2
  exact ⟨⟨b, hb⟩, Subtype.ext e⟩

theorem exists_red_eq_of_isIntegral (hX : X.IsFrobeniusLevelData) {g : X.K} (hg : IsIntegral (ReducedCoordinateRing X) g) : ∃ l : X.A, X.red l = g := by
  have hrange := hX.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have : g ∈ Set.range X.red := by
    rw [hrange]; exact ⟨g, (mem_integralClosure_iff _ _).2 hg, 0, by simp⟩
  exact this

theorem isIntegral_of_isIntegral_red (hX : X.IsFrobeniusLevelData) {l : X.A} (hg : IsIntegral (ReducedCoordinateRing X) (X.red l)) :
    IsIntegral (B0 X) l := by
  obtain ⟨f, hfm, hf⟩ := hg
  have hl : f ∈ Polynomial.lifts (phi hX) := by
    rw [Polynomial.lifts_iff_coeff_lifts]; intro n; exact coordinateRing_reduction_surjective hX _
  obtain ⟨F, hF, -, hFm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hfm
  have h1 : X.red (Polynomial.eval₂ (algebraMap (B0 X) X.A) l F) = 0 := by
    rw [Polynomial.hom_eval₂]
    have : X.red.comp (algebraMap (B0 X) X.A) = (algebraMap (ReducedCoordinateRing X) X.K).comp (phi hX) := by
      ext b; rfl
    rw [this, ← Polynomial.eval₂_map, hF]; exact hf
  have h2 : Polynomial.eval₂ (algebraMap (B0 X) X.A) l F ∈ X.pA := by
    rw [← hX.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact h1
  refine ⟨F ^ X.κ, hFm.pow _, ?_⟩
  rw [Polynomial.eval₂_pow]
  have := Ideal.pow_mem_pow h2 X.κ
  rw [PowerCongruenceModPrime.pIdeal_pow_eq_bot hX, Ideal.mem_bot] at this
  exact this

end IntegralLiftReduction
end Hzk
end G
end PadicSections
