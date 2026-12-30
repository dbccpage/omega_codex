import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.TestFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative NumberField

private theorem sc {p : ℕ} [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P] [Pf P] {A : FreePair₂ p P} {b : MulAut P × ℤ_[p]ˣ} {f : P}
    (h : A.IsNormalisedAutomorphism b f) (g : P) : (A.ex (b.1 g) = 1 ↔ A.ex g = 1) ∧ (A.ey (b.1 g) = 1 ↔ A.ey g = 1) := by
  obtain ⟨hσ, h1, h2, hx, hy⟩ := h
  let m : Multiplicative ℤ_[p] →* Multiplicative ℤ_[p] := ⟨⟨fun t => ofAdd (b.2 * toAdd t), by simp⟩, fun _ _ => by simp [mul_add]⟩
  have hm : Continuous m := by
    change Continuous fun t : Multiplicative ℤ_[p] => ofAdd (b.2 * toAdd t)
    fun_prop
  have key : ∀ e : P →ₜ* Multiplicative ℤ_[p], e (A.x (ofAdd (b.2 * 1))) = m (e (A.x (ofAdd 1))) →
      e (A.y (ofAdd (b.2 * 1))) = m (e (A.y (ofAdd 1))) → (e (b.1 g) = 1 ↔ e g = 1) := by
    intro e a1 a2
    have := continuous_hom_ext_of_topological_generators A.gen (e.toMonoidHom.comp b.1.toMonoidHom) (m.comp e.toMonoidHom) (e.continuous_toFun.comp hσ)
      (hm.comp e.continuous_toFun) (by
        rintro _ (rfl | rfl)
        · change e (b.1 _) = m (e _)
          rw [hx, a1]
        · change e (b.1 _) = m (e _)
          rw [hy, map_mul, map_mul, map_inv, mul_inv_cancel_comm, a2])
    have h : e (b.1 g) = ofAdd (b.2 * toAdd (e g)) := DFunLike.congr_fun this g
    rw [h]; simp
  exact ⟨key _ (by rw [A.xx, A.xx]; rfl) (by rw [A.xy, A.xy, map_one]), key _ (by rw [A.yx, A.yx, map_one]) (by rw [A.yy, A.yy]; rfl)⟩

theorem normalised_automorphism_subgroup : NormalisedAutomorphismSubgroup := by
  intro p _ P _ _ _ A
  have mul : ∀ b b' f f', A.IsNormalisedAutomorphism b f → A.IsNormalisedAutomorphism b' f' → A.IsNormalisedAutomorphism (b * b') (b.1 f' * f) := by
    intro b b' f f' h h'
    have s := sc h f'
    obtain ⟨a0, a1, a2, a3, a4⟩ := h
    obtain ⟨b0, b1, b2, b3, b4⟩ := h'
    refine ⟨a0.comp b0, by rw [map_mul, s.1.2 b1, a1, mul_one], by rw [map_mul, s.2.2 b2, a2, mul_one], fun t => ?_, fun t => ?_⟩
    · simp [a3, b3, mul_assoc]
    · simp [a4, b4, mul_assoc]
  refine ⟨⟨{ carrier := {b | ∃ f, A.IsNormalisedAutomorphism b f}
             one_mem' := ⟨1, continuous_id, map_one _, map_one _, by simp, by simp⟩
             mul_mem' := fun ⟨f, h⟩ ⟨f', h'⟩ => ⟨_, mul _ _ _ _ h h'⟩
             inv_mem' := fun {b} ⟨f, h⟩ => ?_ }, fun _ => Iff.rfl⟩, mul, fun b f h => ⟨h.1, fun g hg => (sc h g).1.2 hg, fun t => ?_⟩⟩
  · have s := sc h (b.1⁻¹ f)
    obtain ⟨a0, a1, a2, a3, a4⟩ := h
    rw [MulAut.apply_inv_self] at s
    refine ⟨(b.1⁻¹ f)⁻¹, a0.continuous_symm_of_equiv_compact_to_t2 (f := b.1.toEquiv), by rw [map_inv, s.1.1 a1, inv_one],
      by rw [map_inv, s.2.1 a2, inv_one], fun t => ?_, fun t => ?_⟩
    · apply b.1.injective
      simp [a3]
    · apply b.1.injective
      simp [a4, mul_assoc]
  · obtain ⟨a0, a1, a2, a3, a4⟩ := h
    refine ⟨A.x (ofAdd (b.2 * t)) * f * (A.x (ofAdd (b.2 * t)))⁻¹, ?_, ?_⟩
    · change A.ex _ = 1
      simp [a1]
    · simp [FreePair₂.Y, a3, a4, mul_assoc]
end ProPGrothendieck.MeasureValuedCocycles
