import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part05

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem exists_finite_family_denominator_ne_zero {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (hS0a : S0a) {L : IntermediateField K Ω} (hL : IsAlgClosedFiniteTrdeg L)
    {A : T.M} (hA : T.IsFixedOverSubfield L A) :
    ∃ S : Set (Fin 2 → T.M), S.Finite ∧ (∀ B ∈ S, (∀ i, T.IsFixedOverSubfield L (B i)) ∧ ∑ i, B i = A) ∧
      ∀ X : T.M, ∃ B ∈ S, T.ThetaTranslateProduct B X ≠ 0 := by
  have hS := hS0a p K k Ω hp hU h T hT L hL
  set Bs : Set (Fin 2 → T.M) := {B | (∀ i, T.IsFixedOverSubfield L (B i)) ∧ ∑ i, B i = A} with hBs
  set G : Set (T.M → Ω) := T.ThetaTranslateProduct '' Bs with hG
  have hGS : G ⊆ T.Sec L 2 A := by
    rintro _ ⟨B, ⟨hB1, hB2⟩, rfl⟩
    have := hS.1 2 B le_rfl hB1
    rwa [hB2] at this
  obtain ⟨c, hc⟩ := hT.o13
  have hW : Module.Finite L (Submodule.span L (T.Sec L 2 A)) := (hc L 2 A hL hA le_rfl).1
  obtain ⟨s, hsG, hspan, hli⟩ := exists_linearIndependent L G
  have hsW : ∀ x ∈ s, x ∈ Submodule.span L (T.Sec L 2 A) :=
    fun x hx => Submodule.subset_span (hGS (hsG hx))
  let g : s → Submodule.span L (T.Sec L 2 A) := fun x => ⟨x, hsW x x.2⟩
  have hli' : LinearIndependent L g := by
    apply LinearIndependent.of_comp (Submodule.span L (T.Sec L 2 A)).subtype
    exact hli
  have hfs : Finite s := hli'.finite
  have hch : ∀ x : s, ∃ B ∈ Bs, T.ThetaTranslateProduct B = x := fun x => hsG x.2
  let ch : s → (Fin 2 → T.M) := fun x => Classical.choose (hch x)
  refine ⟨Set.range ch, Set.finite_range ch, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact (Classical.choose_spec (hch x)).1
  · intro X
    by_contra hno
    push_neg at hno
    have hs0 : ∀ x ∈ s, x X = 0 := by
      intro x hx
      have e := (Classical.choose_spec (hch ⟨x, hx⟩)).2
      have := hno (ch ⟨x, hx⟩) ⟨⟨x, hx⟩, rfl⟩
      rw [show ch ⟨x, hx⟩ = Classical.choose (hch ⟨x, hx⟩) from rfl, e] at this
      exact this
    have hle : Submodule.span L s ≤ LinearMap.ker (LinearMap.proj (R := L) (φ := fun _ : T.M => Ω) X) :=
      Submodule.span_le.2 fun x hx => by simp [hs0 x hx]
    obtain ⟨B, hB1, hB2, hB3⟩ := hS.2.2.2 2 A {X} le_rfl hA
    have hmem : T.ThetaTranslateProduct B ∈ Submodule.span L s := by
      rw [hspan]; exact Submodule.subset_span ⟨B, ⟨hB1, hB2⟩, rfl⟩
    have := hle hmem
    simp at this
    exact hB3 X (Finset.mem_singleton_self X) this

end PadicSections.G.Mv
