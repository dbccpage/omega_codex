import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Reduction.Stable
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Reduction.Lift
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Reduction.GoodReduction

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.GaloisCurve
open Polynomial StableReduction

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {g : ℕ} {G : Type} [Group G] [Fintype G] {n : ℕ}

theorem exists_presentation_of_le (hg : 2 ≤ g) (C : GaloisCurve k g G) (hn : 2 * g + 3 ≤ n) :
    ∃ W : Cover G n k, W.IsSmooth g ∧ Nonempty (C.Presentation W) := by
  obtain ⟨B, ι, h⟩ := C.exists_isQuotient (π := (1 : G →* Unit)) fun _ => ⟨1, rfl⟩
  obtain ⟨W, ⟨Δ, hW, hΔ⟩, ⟨j⟩⟩ := exists_presentation_of_unique hg B hn
  obtain ⟨W', j', hW', -⟩ := h.exists_presentation hW hΔ j
  exact ⟨W', ⟨Δ, hW', hΔ⟩, ⟨j'⟩⟩

theorem exists_presentation (hg : 2 ≤ g) (C : GaloisCurve k g G) :
    ∃ (n : ℕ) (W : Cover G n k), W.IsSmooth g ∧ Nonempty (C.Presentation W) :=
  ⟨_, C.exists_presentation_of_le hg le_rfl⟩

variable {T : Trait k} {C : GaloisCurve T.K g G} {C₀ : GaloisCurve k g G}

variable (C) in
theorem exists_stable_model (hg : 2 ≤ g) :
    ∃ (n : ℕ) (W : Cover G n T.O) (Δ : T.O[X]), W.IsStable g Δ ∧ (Δ.map (algebraMap T.O T.K)).Separable ∧
      Nonempty (C.Presentation (W.map (algebraMap T.O T.K))) := by
  obtain ⟨B, ι, h⟩ := C.exists_isQuotient (π := (1 : G →* Unit)) fun _ => ⟨1, rfl⟩
  obtain ⟨n, W, Δ, hW, hΔ, ⟨j⟩⟩ := exists_stable_model_of_unique hg B
  obtain ⟨W', j', hW', -⟩ := h.exists_stable_model hW hΔ j
  exact ⟨n, W', Δ, hW', hΔ, ⟨j'⟩⟩

theorem Reduction.isSmooth (hg : 2 ≤ g) (r : Reduction T C C₀) {W : Cover G n T.O} {Δ : T.O[X]}
    (hW : W.IsStable g Δ) (j : C.Presentation (W.map (algebraMap T.O T.K))) :
    Δ.Separable ∧ ∃ j₀ : C₀.Presentation (W.map (T.special : T.O →+* k)), r.Compatible W j j₀.expand :=
  let ⟨_, _, hW₀, ⟨j₀⟩⟩ := C₀.exists_presentation hg
  isSmooth_of_reduction r hW₀ j₀ hg hW j

theorem Reduction.ring_eq (hg : 2 ≤ g) {C₁ : GaloisCurve k g G} (r : Reduction T C C₀) (r' : Reduction T C C₁) :
    r.ring = r'.ring := by
  obtain ⟨_, _, hW₀, ⟨j₀⟩⟩ := C₀.exists_presentation hg
  obtain ⟨_, _, hW₁, ⟨j₁⟩⟩ := C₁.exists_presentation hg
  obtain ⟨N, W, e, ⟨Δ, hW, -⟩, H⟩ := exists_smooth_model r' hW₁ j₁
  simpa using (Valuation.isEquiv_iff_valuationSubring _ _).1
    (H (constantReduction r).isEquiv (isGauss_of_isStable r hW₀ j₀ hg hW e))

end MainClauses.AnabelianReciprocity.Forms.Moduli.GaloisCurve
