import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TwistedTowers.PlacesAndDivisors

noncomputable section

namespace PadicSections.G.FunctionFieldTransport

open PadicSections.B PadicSections.G.DivisorTransportEquiv

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
variable (e : F ≃+* F') (σ : k ≃+* k) (he : ∀ c, e (algebraMap k F c) = algebraMap k F' (σ c))

include he in
theorem adj_map (S : Set F) (y : F) (hy : y ∈ IntermediateField.adjoin k S) :
    e y ∈ IntermediateField.adjoin k (e '' S) := by
  have h : (IntermediateField.adjoin k S).toSubfield ≤
      ((IntermediateField.adjoin k (e '' S)).toSubfield).comap e.toRingHom := by
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
    rintro z (⟨c, rfl⟩ | hz)
    · change e (algebraMap k F c) ∈ IntermediateField.adjoin k (e '' S)
      rw [he]; exact IntermediateField.algebraMap_mem _ _
    · exact IntermediateField.subset_adjoin k (e '' S) ⟨z, hz, rfl⟩
  exact h hy

include he in
theorem hcomp : (algebraMap k F').comp (σ : k →+* k) = e.toRingHom.comp (algebraMap k F) :=
  RingHom.ext fun c => (he c).symm

include he in
theorem top_fg : (⊤ : IntermediateField k F).FG → (⊤ : IntermediateField k F').FG := by
  rintro ⟨S, hS⟩
  refine ⟨S.map e.toEquiv.toEmbedding, eq_top_iff.2 fun y _ => ?_⟩
  obtain ⟨x, rfl⟩ := e.surjective y
  have hx : x ∈ IntermediateField.adjoin k (S : Set F) := by rw [hS]; trivial
  have := adj_map e σ he _ x hx
  simpa using this

def aj (x : F) : IntermediateField.adjoin k {x} ≃+* IntermediateField.adjoin k {e x} where
  toFun z := ⟨e z, by simpa using adj_map e σ he {x} z z.2⟩
  invFun w := ⟨e.symm w, by
    simpa using adj_map e.symm σ.symm (he_symm e σ he) {e x} w w.2⟩
  left_inv z := Subtype.ext (by simp)
  right_inv w := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp)

include he in
theorem alg_iff (x : F) :
    Algebra.IsAlgebraic (IntermediateField.adjoin k {x}) F ↔
      Algebra.IsAlgebraic (IntermediateField.adjoin k {e x}) F' :=
  (Algebra.isAlgebraic_ringHom_iff_of_comp_eq (aj e σ he x) e (RingHom.ext fun _ => rfl)).symm

include he in
theorem isFun_of : IsFunField k F → IsFunField k F' := by
  rintro ⟨h1, ⟨x, hx, hx'⟩, h3⟩
  refine ⟨top_fg e σ he h1, ⟨e x, ?_, (alg_iff e σ he x).1 hx'⟩, fun a ha => ?_⟩
  · exact (transcendental_ringHom_iff_of_comp_eq σ e e.injective (hcomp e σ he)).2 hx
  · obtain ⟨b, rfl⟩ := e.surjective a
    obtain ⟨c, hc⟩ := h3 b ((isAlgebraic_ringHom_iff_of_comp_eq σ e e.injective (hcomp e σ he)).1 ha)
    exact ⟨σ c, by rw [← hc, he]⟩

include he in
theorem isFun_iff : IsFunField k F ↔ IsFunField k F' :=
  ⟨isFun_of e σ he, fun h => by
    have := isFun_of e.symm σ.symm (he_symm e σ he) h
    exact this⟩

end PadicSections.G.FunctionFieldTransport
