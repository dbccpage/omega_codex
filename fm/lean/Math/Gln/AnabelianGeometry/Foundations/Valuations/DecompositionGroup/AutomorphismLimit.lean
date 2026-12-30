import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.DecompositionGroup.FiniteOrbits

noncomputable section

namespace PadicSections
namespace G
namespace FamCut

open Filter

section
variable {M : Type} [Field M]

theorem ultrafilter_exists_eventually_eq_of_finite {ι : Type} (U : Ultrafilter ι) (f : ι → M) {s : Set M} (hs : s.Finite)
    (hf : ∀ i, f i ∈ s) : ∃ y, ∀ᶠ i in (U : Filter ι), f i = y := by
  have h : (⋃ y ∈ s, {i | f i = y}) ∈ U := by
    apply Filter.univ_mem'
    intro i
    exact Set.mem_biUnion (hf i) rfl
  obtain ⟨y, -, hy⟩ := (Ultrafilter.finite_biUnion_mem_iff hs).1 h
  exact ⟨y, hy⟩

theorem exists_ringEquiv_ultrafilter_limit {ι : Type} (U : Ultrafilter ι) (t : M) (ψ : ι → M ≃+* M)
    (ht : ∀ i, ψ i t = t) (hfin : ∀ x : M, {y | ∃ φ : M ≃+* M, φ t = t ∧ φ x = y}.Finite) :
    ∃ ψ₀ : M ≃+* M, ∀ x, (∀ᶠ i in (U : Filter ι), ψ i x = ψ₀ x) ∧
      (∀ᶠ i in (U : Filter ι), (ψ i).symm x = ψ₀.symm x) := by
  have hA : ∀ x, ∃ y, ∀ᶠ i in (U : Filter ι), ψ i x = y := fun x =>
    ultrafilter_exists_eventually_eq_of_finite U (fun i => ψ i x) (hfin x) (fun i => ⟨ψ i, ht i, rfl⟩)
  have hts : ∀ i, (ψ i).symm t = t := by
    intro i
    conv_lhs => rw [← ht i]
    exact (ψ i).symm_apply_apply t
  have hB : ∀ x, ∃ y, ∀ᶠ i in (U : Filter ι), (ψ i).symm x = y := fun x =>
    ultrafilter_exists_eventually_eq_of_finite U (fun i => (ψ i).symm x) (hfin x) (fun i => ⟨(ψ i).symm, hts i, rfl⟩)
  choose F hF using hA
  choose G hG using hB
  let ψ₀ : M ≃+* M :=
    { toFun := F
      invFun := G
      left_inv := fun x => by
        obtain ⟨i, h1, h2⟩ := ((hF x).and (hG (F x))).exists
        rw [← h2, ← h1]; exact (ψ i).symm_apply_apply x
      right_inv := fun x => by
        obtain ⟨i, h1, h2⟩ := ((hG x).and (hF (G x))).exists
        rw [← h2, ← h1]; exact (ψ i).apply_symm_apply x
      map_mul' := fun x y => by
        obtain ⟨i, h1, h2, h3⟩ := ((hF (x * y)).and ((hF x).and (hF y))).exists
        rw [← h1, ← h2, ← h3, map_mul]
      map_add' := fun x y => by
        obtain ⟨i, h1, h2, h3⟩ := ((hF (x + y)).and ((hF x).and (hF y))).exists
        rw [← h1, ← h2, ← h3, map_add] }
  exact ⟨ψ₀, fun x => ⟨hF x, hG x⟩⟩

end

end FamCut
end G
end PadicSections
