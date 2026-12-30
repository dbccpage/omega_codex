import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TrisecantLemma.DerivationsRankOne

noncomputable section

namespace PadicSections.G.TangentRelation

variable {k F M : Type} [Field k] [Field F] [Algebra k F] [Field M]

theorem core [IsAlgClosed k] (hF : PadicSections.B.IsFunField k F) (dr : Derivation k F F) (hdr : dr ≠ 0)
    (U : Submodule k F) (e : Fin 3 → F →+* M)
    (hek : ∀ i c, e i (algebraMap k F c) = e 2 (algebraMap k F c)) (α : Fin 3 → M)
    (h0 : α 0 ≠ 0) (h1 : α 1 ≠ 0) (h2 : α 2 = 1) (hrel : ∀ u ∈ U, ∑ i, α i * e i u = 0)
    (δ : M → M) (hadd : ∀ x y, δ (x + y) = δ x + δ y) (hmul : ∀ x y, δ (x * y) = x * δ y + y * δ x)
    (hδ2 : ∀ x, δ (e 2 x) = 0) (hne : ∃ i x, δ (e i x) ≠ 0) :
    ∃ c : Fin 4 → M, c ≠ 0 ∧ ∀ u ∈ U,
      c 0 * e 0 u + c 1 * e 0 (dr u) + c 2 * e 1 u + c 3 * e 1 (dr u) = 0 := by
  have hb : ∀ i, ∃ b : M, ∀ x, δ (e i x) = b * e i (dr x) := fun i =>
    PadicSections.G.DerivationTranscendenceDegreeOne.der_one hF dr hdr (e i) (fun x => δ (e i x))
      (fun a b => by rw [map_add, hadd]) (fun a b => by rw [map_mul, hmul])
      (fun c => by rw [hek, hδ2])
  obtain ⟨b0, hb0⟩ := hb 0
  obtain ⟨b1, hb1⟩ := hb 1
  have hδ0 : δ 0 = 0 := by
    have := hadd 0 0
    rw [add_zero] at this
    linear_combination -this
  refine ⟨![δ (α 0), α 0 * b0, δ (α 1), α 1 * b1], ?_, ?_⟩
  · intro hc
    have c1 : α 0 * b0 = 0 := congrFun hc 1
    have c3 : α 1 * b1 = 0 := congrFun hc 3
    have hb0' : b0 = 0 := (mul_eq_zero.mp c1).resolve_left h0
    have hb1' : b1 = 0 := (mul_eq_zero.mp c3).resolve_left h1
    obtain ⟨i, x, hx⟩ := hne
    apply hx
    match i with
    | ⟨0, _⟩ => exact (hb0 x).trans (by rw [hb0', zero_mul])
    | ⟨1, _⟩ => exact (hb1 x).trans (by rw [hb1', zero_mul])
    | ⟨2, _⟩ => exact hδ2 x
  · intro u hu
    have h := hrel u hu
    rw [Fin.sum_univ_three, h2, one_mul] at h
    have hd := congrArg δ h
    rw [hadd, hadd, hmul, hmul, hδ2, hb0, hb1, hδ0] at hd
    show δ (α 0) * e 0 u + α 0 * b0 * e 0 (dr u) + δ (α 1) * e 1 u + α 1 * b1 * e 1 (dr u) = 0
    linear_combination hd
