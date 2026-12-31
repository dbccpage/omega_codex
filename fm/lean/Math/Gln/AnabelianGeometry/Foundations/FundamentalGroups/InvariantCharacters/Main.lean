import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InvariantCharacters.Vanishing
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
open HE GeometricIndexFinite
theorem invariantCharacters_of_frobeniusOnTower (h0 : T0) : CuspInertiaGeneratorsBasis := by
  intro l p _ ka K _ _ _ hB H Z R De n s hH hZ hR ⟨V, v1, v2⟩ hD hs
  obtain rfl : De = GeometricGaloisSubgroup₇ p H := Subgroup.ext fun g => (hD g).trans mem_ge.symm
  obtain ⟨J, _, x, e, he, hf, hx⟩ := Vanishing₂.core h0 hB hH hZ v1.1 v2 s fun i =>
    ⟨(hs i).1, ⟨hR (hs i).2.1, fun h => v1.2 (h ▸ (hs i).2.1)⟩, (hs i).2.2⟩
  refine ⟨fun i => x (e i), fun i => (hx i).1, fun P _ _ hP f₀ Q _ _ π y hQ hπ f1 f2 => ⟨fun i => (hx i).2 P hP f₀ f1 f2, fun hy => ?_⟩⟩
  obtain ⟨f, ⟨g1, g2, g3⟩, -⟩ := hf Q hQ (Function.extend e y fun j => Function.surjInv hπ (f₀ (x j)))
  refine ⟨f, g1, g2, (hf P hP fun j => f₀ (x j)).unique ⟨Subgroup.isOpen_mono (fun g hg => ?_) g1, fun g hg => by simp [g2 g hg], fun j => ?_⟩ ⟨f1, f2, fun _ => rfl⟩,
    fun i => by rw [g3, he.extend_apply]⟩
  · simp [MonoidHom.mem_ker.1 hg]
  · rw [MonoidHom.comp_apply, g3]
    by_cases h : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := h; rw [he.extend_apply, hy]
    · rw [Function.extend_apply' _ _ _ h, Function.surjInv_eq hπ]
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
