import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part18

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace SeparableClosureProperties

variable {p : ℕ} {K₂ k : Type} [Field K₂] [Field k] [Algebra K₂ k]

theorem sl_sep (hp : p.Prime) [CharP K₂ p] [IsAlgClosure K₂ k] :
    SL p (separableClosure K₂ k).toSubfield := by
  have : IsAlgClosed k := IsAlgClosure.isAlgClosed K₂
  have : Algebra.IsAlgebraic K₂ k := IsAlgClosure.isAlgebraic
  have : Fact p.Prime := ⟨hp⟩
  have : CharP k p := charP_of_injective_algebraMap (algebraMap K₂ k).injective p
  have : ExpChar (separableClosure K₂ k) p := by
    have : CharP (separableClosure K₂ k) p :=
      charP_of_injective_algebraMap (algebraMap K₂ (separableClosure K₂ k)).injective p
    exact ExpChar.prime hp
  refine ⟨(separableClosure.isSepClosure (F := K₂) (E := k)).sep_closed, fun c => ?_⟩
  obtain ⟨n, hn⟩ := IsPurelyInseparable.pow_mem (separableClosure K₂ k) p c
  obtain ⟨y, hy⟩ := hn
  refine ⟨n, ?_⟩
  rw [← hy]
  exact y.2

theorem ar_separableClosure_of_fg [IsAlgClosure K₂ k] (hfg : ∃ s : Finset K₂, Subfield.closure (s : Set K₂) = ⊤) :
    IsSeparableOverFinitelyGenerated (separableClosure K₂ k).toSubfield := by
  obtain ⟨s, hs⟩ := hfg
  let L := (separableClosure K₂ k).toSubfield
  let ι : K₂ →+* L := (algebraMap K₂ (separableClosure K₂ k))
  refine ⟨s.image ι, ?_⟩
  let A : Subfield L := Subfield.closure ((s.image ι : Finset L) : Set L)
  have hA : ∀ c : K₂, ι c ∈ A := by
    have h1 : (⊤ : Subfield K₂) ≤ A.comap ι := by
      rw [← hs, Subfield.closure_le]
      intro c hc
      exact Subfield.subset_closure (by simp [Finset.coe_image]; exact ⟨c, hc, rfl⟩)
    exact fun c => h1 trivial
  let j : K₂ →+* A := ι.codRestrict A hA
  let _ : Algebra K₂ A := j.toAlgebra
  constructor
  intro x
  have hx : IsSeparable K₂ (x : k) := (mem_separableClosure_iff).1 x.2
  have hq : ((minpoly K₂ (x : k)).map (algebraMap K₂ A)).Separable := Polynomial.Separable.map hx
  have hroot : Polynomial.aeval x ((minpoly K₂ (x : k)).map (algebraMap K₂ A)) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hc : (algebraMap A L).comp (algebraMap K₂ A) = ι := by ext c; rfl
    rw [hc]
    apply Subtype.val_injective
    show L.subtype (Polynomial.eval₂ ι x _) = L.subtype 0
    rw [Polynomial.hom_eval₂, map_zero]
    have h2 : L.subtype.comp ι = algebraMap K₂ k := by ext c; rfl
    rw [h2]
    simpa [Polynomial.aeval_def] using minpoly.aeval K₂ (x : k)
  exact hq.of_dvd (minpoly.dvd A x hroot)

end SeparableClosureProperties

end PadicSections.G.Mv
