import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.AbelianSummands.Forest
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.AbelianSummands.LinkedPartsAreTwistsUpToDuality
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.AbelianSummands.Periods
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.AbelianSummands.Relations

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Summands
open ProP.Count
open Family.Varieties (tateFacts)

variable {p : ℕ} [Fact p.Prime] {ι : ℂ ≃+* ℂ_[p]} (hp : p ≠ 2)
include hp

theorem HasLineOrHyperplane.of_isLinked {g r i j : ℕ} {Ω : Mat g ℂ} {R W : Summand Ω r} {τ : ℂ ≃+* ℂ}
    (h : HasLineOrHyperplane (decomposition ι) (R.rep ι)) (hr : 2 ≤ r) (hΩ : IsVarietyOver ∅ Ω) (hτ : IsLocal ι τ)
    (full : IsFull numberGalois (W.rep ι)) (link : IsLinked numberGalois (shift τ i (R.rep ι)) (shift τ j (W.rep ι))) :
    HasLineOrHyperplane (decomposition ι) (W.rep ι) := by
  have le := decomposition_le_numberGalois ι
  have unit := (R.eventually_isUnit_rep ι tateFacts hp hΩ).filter_mono (decomposition_le_fixing (ι := ι) (by simp))
  rw [← hasLineOrHyperplane_shift hτ.normalises i] at h
  rw [← hasLineOrHyperplane_shift hτ.normalises j]
  obtain ⟨u, hu, twist⟩ | ⟨u, hu, twist⟩ := isTwist_of_isLinked hp hr hΩ full link
  · exact h.twist hu (le twist)
  · exact (h.contragredient ((hτ.normalises.tendsto i).eventually unit)).twist hu (le twist)

theorem localEndomorphismsAreScalar (inputs : Periods.Inputs ι)
    (axSenTate : ∀ (p : ℕ) [Fact p.Prime], AnabelianReciprocityLaw.DeRham.AxSenTate p) (core : MumfordTateTateForms.CoreGen) :
    LocalEndomorphismsAreScalar ι := by
  refine fun r hr => ⟨2 * r ^ 2 + 3, fun g Ω W τ π hΩ good hτ full unlinked lines weights comm => ?_⟩
  by_contra! hπ
  obtain ⟨V, n, _, hV, independent, window⟩ :=
    exists_globalForest tateFacts (Prime.independentOfPrime_of_core tateFacts core) hp hr hΩ hτ full unlinked
  obtain ⟨l, _, f, M, hl, frames, compares, bounds, constant⟩ :=
    exists_frames inputs axSenTate hp n (W.dimension_pos (by omega)) hΩ good hτ
  obtain ⟨κ⟩ := Seeds.Place.nonempty_ringEquiv (q := l)
  let part (v : V) := v.1.1
  let index (v : V) : Fin (n + 1) := ⟨v.1.2, hV _ v.2⟩
  obtain ⟨centre, same, star⟩ : ∃ centre : V → V, (∀ v, part (centre v) = part v) ∧
      ∀ v w, part v = part w → centre v = centre w :=
    ⟨fun v => Set.rangeSplitting part ⟨part v, v, rfl⟩, fun v => Set.apply_rangeSplitting part _,
      fun v w h => congrArg _ (Subtype.ext h)⟩
  obtain ⟨c, lower⟩ := edgesAreIndependent l κ g r n 1 Ω M f V part index centre hr (fun v => star _ _ (same v)) same
    bounds (denseOfConstant tateFacts l κ g r n Ω M τ V part index hl hr hΩ constant (independent l κ hl))
  obtain ⟨R, i, j, hj, link, mem⟩ := window c
  obtain ⟨Z, hZ, keeps⟩ := compares r _ W i j π (fun h => lines (h.of_isLinked hp hr hΩ hτ.1 full link)) lines
    (link.mono (decomposition_le_numberGalois ι)) weights comm hπ
  let w (x : Fin (2 * r ^ 2 + 3)) : V := ⟨_, mem x x.2⟩
  replace keeps (x : Fin (2 * r ^ 2 + 3)) := keeps x (index (w x)).is_le (by omega)
  obtain ⟨t, ht, upper⟩ := exists_edgesHaveDegree (fun v => (part v).conj c) index (centre := centre) (w := w) hr
    (fun v => by rw [same]) frames (fun x y h => by simpa [w, Fin.ext_iff] using h) (fun x => star (w x) (w 0) rfl) hZ
    (fun x => (keeps x).1) fun x => (keeps x).2
  have := lower t ht
  omega

end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Summands
