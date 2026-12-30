import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

noncomputable section

open Classical

namespace PadicSections.G.SubfieldIsFunctionField

open PadicSections.B IntermediateField

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem alg_top_of (E : IntermediateField k Ω) (x : Ω) (hxE : x ∈ E)
    (htk : Transcendental k x) (halg : ∀ e ∈ E, IsAlgebraic (adjoin k {x}) e) :
    Algebra.IsAlgebraic (adjoin k ({(⟨x, hxE⟩ : E)} : Set E)) E := by
  have htkE : Transcendental k (⟨x, hxE⟩ : E) :=
    (transcendental_algebraMap_iff (algebraMap E Ω).injective).1 htk
  have hindΩ : AlgebraicIndependent k (fun _ : Unit => x) := algebraicIndependent_unique_type_iff.2 htk
  have hindE : AlgebraicIndependent k (fun _ : Unit => (⟨x, hxE⟩ : E)) :=
    algebraicIndependent_unique_type_iff.2 htkE
  refine ⟨fun e => ?_⟩
  rw [IntermediateField.isAlgebraic_adjoin_iff]
  by_contra hna
  have hna' : Transcendental (Algebra.adjoin k (Set.range (fun _ : Unit => (⟨x, hxE⟩ : E)))) e := by
    rwa [Set.range_const]
  have h1 := (hindE.option_iff_transcendental e).2 hna'
  have h2 : AlgebraicIndependent k (fun o : Option Unit => o.elim (e : Ω) (fun _ => x)) := by
    have he : (E.val : E →ₐ[k] Ω) ∘ (fun o : Option Unit => o.elim e (fun _ => (⟨x, hxE⟩ : E))) =
        fun o => o.elim (e : Ω) (fun _ => x) := by
      funext o; cases o <;> rfl
    rw [← he, AlgHom.algebraicIndependent_iff E.val E.val.injective]
    exact h1
  have h3 := (hindΩ.option_iff_transcendental (e : Ω)).1 h2
  rw [Set.range_const] at h3
  have h4 : IsAlgebraic (adjoin k {x}) (e : Ω) := halg _ e.2
  rw [IntermediateField.isAlgebraic_adjoin_iff] at h4
  exact h3 h4

theorem isFunField_sub (E : IntermediateField k Ω) (hfg : E.FG) (x : Ω) (hxE : x ∈ E)
    (htk : Transcendental k x) (halg : ∀ e ∈ E, IsAlgebraic (adjoin k {x}) e)
    (hcl : ∀ a ∈ E, IsAlgebraic k a → a ∈ Set.range (algebraMap k Ω)) : IsFunField k E := by
  have htkE : Transcendental k (⟨x, hxE⟩ : E) :=
    (transcendental_algebraMap_iff (algebraMap E Ω).injective).1 htk
  refine ⟨fg_top_iff.2 (essFiniteType_iff.2 hfg), ⟨⟨x, hxE⟩, htkE, alg_top_of E x hxE htk halg⟩, ?_⟩
  intro a ha
  have h1 : IsAlgebraic k (a : Ω) := (isAlgebraic_algebraMap_iff (algebraMap E Ω).injective).2 ha
  obtain ⟨c, hc⟩ := hcl _ a.2 h1
  exact ⟨c, Subtype.ext hc⟩

theorem mem_of_alg {K : Type} [Field K] [Algebra K Ω] (L : IntermediateField K Ω) (hL : IsAlgClosed L)
    {a : Ω} (ha : IsAlgebraic L a) : a ∈ L := by
  have hint : IsIntegral L a := ha.isIntegral
  have : FiniteDimensional L (adjoin L ({a} : Set Ω)) := adjoin.finiteDimensional hint
  have : Algebra.IsIntegral L (adjoin L ({a} : Set Ω)) := Algebra.IsIntegral.of_finite _ _
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := L)
    (K := adjoin L ({a} : Set Ω))).2 ⟨a, mem_adjoin_simple_self L a⟩
  have h2 : ((algebraMap L (adjoin L ({a} : Set Ω)) c : adjoin L ({a} : Set Ω)) : Ω) = a :=
    congrArg Subtype.val hc
  rw [← h2]; exact c.2

theorem alg_mono {A B : Subfield Ω} (h : A ≤ B) {y : Ω} (hy : IsAlgebraic A y) : IsAlgebraic B y := by
  let f : A →+* B := Subfield.inclusion h
  let _ : Algebra A B := f.toAlgebra
  have : IsScalarTower A B Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact hy.extendScalars (Subfield.inclusion h).injective

end PadicSections.G.SubfieldIsFunctionField
