import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.TestFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative NumberField

theorem markedExtension_closure_perm_ker {p : ℕ} [Fact p.Prime] {G P E : Type} [Group G] [TopologicalSpace G] [Pf G] [Group P] [TopologicalSpace P] [Pf P]
    [Group E] [TopologicalSpace E] [Pf E] {n : ℕ} {χ : G →* ℤ_[p]ˣ} {s : G →* Equiv.Perm (Fin (n + 2))} (M : MarkedFreeProPExtension χ s P E) (hχ : Continuous χ) :
    PreservesGeneratorClassesOn M (closure (s.ker : Set G)) := by
  intro e he i _
  let S : Set (E × P) := {z | z.1 * M.j (M.c i (ofAdd 1)) * z.1⁻¹ = M.j (z.2 * M.c i (ofAdd (χ (M.π z.1) : ℤ_[p])) * z.2⁻¹)}
  have hS : IsClosed S := isClosed_eq (by fun_prop) (by fun_prop)
  have hT : IsClosed ((fun z => M.π z.1) '' S) := (hS.isCompact.image (by fun_prop)).isClosed
  obtain ⟨⟨e₀, q⟩, h, hπ⟩ := closure_minimal (t := (fun z => M.π z.1) '' S) (fun g hg => by
    obtain ⟨e, rfl⟩ := M.surj g
    obtain ⟨q, hq⟩ := M.mark e i
    rw [show s (M.π e) = 1 from hg] at hq
    exact ⟨(e, q), hq, rfl⟩) hT he
  dsimp only at hπ
  obtain ⟨r, hr⟩ := (M.ex (e * e₀⁻¹)).1 (by rw [map_mul, map_inv, hπ, mul_inv_cancel])
  refine ⟨r * q, ?_⟩
  have h' : e₀ * M.j (M.c i (ofAdd 1)) * e₀⁻¹ = M.j (q * M.c i (ofAdd (χ (M.π e₀) : ℤ_[p])) * q⁻¹) := h
  rw [hπ] at h'
  calc _ = (e * e₀⁻¹) * (e₀ * M.j (M.c i (ofAdd 1)) * e₀⁻¹) * (e * e₀⁻¹)⁻¹ := by group
    _ = _ := by rw [h', ← hr]; simp only [map_mul, map_inv]; group

theorem extension_pair_lemma : ExtensionPairLemma := by
  intro p _ G P E P' E' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ n χ s M M' hχ
  have : s.ker.topologicalClosure.FiniteIndex := Subgroup.finiteIndex_of_le s.ker.le_topologicalClosure
  exact ⟨s.ker.topologicalClosure, Subgroup.isOpen_of_isClosed_of_finiteIndex _ s.ker.isClosed_topologicalClosure,
    s.ker.is_normal_topologicalClosure, markedExtension_closure_perm_ker M hχ, markedExtension_closure_perm_ker M' hχ⟩
end ProPGrothendieck.MeasureValuedCocycles
