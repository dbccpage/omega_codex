import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.GeneratingCurves.Defs
import Gln.AnabelianGeometry.Foundations.Curves.GenericValues.Main
import Gln.AnabelianGeometry.Foundations.Curves.RationalModel.Main

noncomputable section

open Classical

namespace PadicSections.G.GenericPointNonconstant

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians IntermediateField

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem range_k0 : Set.range (algebraMap (k0 K k Ω) Ω) = Set.range (algebraMap k Ω) := by
  ext y
  constructor
  · rintro ⟨⟨_, ⟨c, rfl⟩⟩, rfl⟩; exact ⟨c, rfl⟩
  · rintro ⟨c, rfl⟩; exact ⟨⟨_, ⟨c, rfl⟩⟩, rfl⟩

theorem alg_k {x a : Ω} (h : IsAlgebraic (adjoin (k0 K k Ω) {x}) a) :
    IsAlgebraic (adjoin k {x}) a := by
  have e : (adjoin (k0 K k Ω) {x}).toSubfield = (adjoin k {x}).toSubfield := by
    rw [adjoin_toSubfield, adjoin_toSubfield, range_k0]
  change IsAlgebraic (adjoin (k0 K k Ω) {x}).toSubfield a at h
  rw [e] at h
  exact h

def toConstantSubfield : k →+* (k0 K k Ω) where
  toFun c := ⟨algebraMap k Ω c, ⟨c, rfl⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a b)
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ a b)

theorem alg_k0 {a : Ω} (h : IsAlgebraic k a) : IsAlgebraic (k0 K k Ω) a := by
  let _ : Algebra k (k0 K k Ω) := (toConstantSubfield (K := K)).toAlgebra
  have : IsScalarTower k (k0 K k Ω) Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact h.tower_top (k0 K k Ω)


def GenericPointFieldFG : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic →
    ∀ P : C.CurvePlace₂, C.IsGenericPointOver (k0 K k Ω) P →
      (⊤ : IntermediateField k ↥(IntermediateField.adjoin k (C.ptF (k0 K k Ω) P : Set Ω))).FG

theorem nonconst {C : Cv K Ω} (h0 : C.IsCurveModel) : ∃ t ∈ C.F₀, t ∉ Set.range (algebraMap Ω C.F) := by
  by_contra hno
  push_neg at hno
  obtain ⟨x, hx, -⟩ := h0.1.2.1
  have hsub : C.FunctionSubfieldOver ⊤ ≤ (algebraMap Ω C.F).fieldRange := by
    refine (Subfield.closure_le).2 (Set.union_subset (fun f hf => ?_) ?_)
    · obtain ⟨a, rfl⟩ := hno f hf; exact ⟨a, rfl⟩
    · rintro _ ⟨a, -, rfl⟩; exact ⟨a, rfl⟩
  have hx' : x ∈ (algebraMap Ω C.F).fieldRange := hsub (by rw [h0.2.2.2.2.1]; exact Subfield.mem_top x)
  obtain ⟨c, rfl⟩ := hx'
  exact hx (isAlgebraic_algebraMap c)

theorem jGf_of (hfg : GenericPointFieldFG) : PadicSections.G.JacobianGeneratingPoints.JGf := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hMd P hP
  set E := adjoin k (C.ptF (k0 K k Ω) P : Set Ω) with hEdef
  obtain ⟨hGp, hconst, -, htr⟩ := (genericValuesStatement_holds p K k Ω hp hU C hMd.1 (k0 K k Ω)).2 P
  let Lk : IntermediateField k Ω := Subfield.toIntermediateField (C.ptF (k0 K k Ω) P).toSubfield
    (fun c => subset_adjoin K _ (Or.inl ⟨c, rfl⟩))
  have hE : ∀ a ∈ E, a ∈ C.ptF (k0 K k Ω) P := fun a ha =>
    ((adjoin_le_iff.2 (fun y hy => hy)) : E ≤ Lk) ha
  obtain ⟨t, ht0, htnc⟩ := nonconst hMd.1
  have htL : t ∈ C.FunctionSubfieldOver (k0 K k Ω) := Subfield.subset_closure (Or.inl ht0)
  have htP : t ∈ P.1 := (hGp.1 hP) t htL
  obtain ⟨htrans, halg⟩ := htr t htL htP htnc
  set x := C.vl P t with hx
  have htk0 : Transcendental (k0 K k Ω) x := htrans.1 hP
  have htk : Transcendental k x := fun h => htk0 (alg_k0 h)
  have hxE : x ∈ E := subset_adjoin k _ (subset_adjoin K _ (Or.inr ⟨t, htL, htP, rfl⟩))
  have htkE : Transcendental k (⟨x, hxE⟩ : E) :=
    (transcendental_algebraMap_iff (algebraMap E Ω).injective).1 htk
  refine ⟨hfg p K k Ω hp hU C hMd P hP, ⟨⟨x, hxE⟩, htkE, ?_⟩, ?_⟩
  · have hindΩ : AlgebraicIndependent k (fun _ : Unit => x) := algebraicIndependent_unique_type_iff.2 htk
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
    have h4 : IsAlgebraic (adjoin k {x}) (e : Ω) := alg_k (halg (e : Ω) (hE _ e.2))
    rw [IntermediateField.isAlgebraic_adjoin_iff] at h4
    exact h3 h4
  · intro a ha
    have h1 : IsAlgebraic k (a : Ω) := (isAlgebraic_algebraMap_iff (algebraMap E Ω).injective).2 ha
    obtain ⟨c, hc⟩ := (hconst hP (a : Ω) (hE _ a.2)).2 (alg_k0 h1)
    exact ⟨c, Subtype.ext hc⟩

end PadicSections.G.GenericPointNonconstant
