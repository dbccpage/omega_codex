import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisDescent.InertiaTransport
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerRelation.Galois

namespace PadicSections
namespace G

theorem aut_apply_mem_unramified_proL {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K] (l : ℕ)
    (S : Finset (B.HPlace ka K)) (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
    (E : IntermediateField (ConstantFieldCompositum₃ ka K) (AlgebraicClosure K))
    (hE : FiniteDimensional (ConstantFieldCompositum₃ ka K) E ∧ IsGalois (ConstantFieldCompositum₃ ka K) E ∧
      (∃ a : ℕ, Module.finrank (ConstantFieldCompositum₃ ka K) E = l ^ a) ∧ hcUnramOff ka K S E)
    {x : AlgebraicClosure K} (hx : x ∈ E) : σ x ∈ hcProL ka K l S := by
  obtain ⟨hfin, hgal, ⟨a, ha⟩, hun⟩ := hE
  let E1 : IntermediateField K (AlgebraicClosure K) :=
    (E.restrictScalars K).map (σ : AlgebraicClosure K →ₐ[K] AlgebraicClosure K)
  have hKE : ConstantFieldCompositum₃ ka K ≤ E1 := by
    intro y hy
    refine ⟨σ.symm y, ?_, by simp⟩
    show σ.symm y ∈ E
    simpa using E.algebraMap_mem ⟨σ.symm y, algEquiv_mem_constantExtension σ.symm hy⟩
  let E' : IntermediateField (ConstantFieldCompositum₃ ka K) (AlgebraicClosure K) :=
    IntermediateField.extendScalars hKE
  have memE' : ∀ y ∈ E, σ y ∈ E' := fun y hy => ⟨y, hy, rfl⟩
  have memE'' : ∀ y ∈ E', σ.symm y ∈ E := by
    rintro _ ⟨y, hy, rfl⟩
    simpa using hy
  let i : ConstantFieldCompositum₃ ka K ≃+* ConstantFieldCompositum₃ ka K :=
    { toFun := fun y => ⟨σ y, algEquiv_mem_constantExtension σ y.2⟩
      invFun := fun y => ⟨σ.symm y, algEquiv_mem_constantExtension σ.symm y.2⟩
      left_inv := fun y => Subtype.ext (by simp)
      right_inv := fun y => Subtype.ext (by simp)
      map_mul' := fun y z => Subtype.ext (by simp)
      map_add' := fun y z => Subtype.ext (by simp) }
  let j : E ≃+* E' :=
    { toFun := fun y => ⟨σ y, memE' y y.2⟩
      invFun := fun y => ⟨σ.symm y, memE'' y y.2⟩
      left_inv := fun y => Subtype.ext (by simp)
      right_inv := fun y => Subtype.ext (by simp)
      map_mul' := fun y z => Subtype.ext (by simp)
      map_add' := fun y z => Subtype.ext (by simp) }
  have hc : (algebraMap (ConstantFieldCompositum₃ ka K) E').comp i.toRingHom =
      j.toRingHom.comp (algebraMap (ConstantFieldCompositum₃ ka K) E) := by
    ext y
    rfl
  have hr := Algebra.finrank_eq_of_equiv_equiv i j hc
  have hg : IsGalois (ConstantFieldCompositum₃ ka K) E' := IsGalois.of_equiv_equiv (f := i) (g := j) (by ext y; rfl)
  have hfin' : FiniteDimensional (ConstantFieldCompositum₃ ka K) E' :=
    Module.finite_of_finrank_pos (by rw [← hr]; exact Module.finrank_pos)
  have hun' : hcUnramOff ka K S E' := by
    intro W' hW' hS
    apply inertiaSet_eq_singleton_of_comap i j (fun f => rfl) W'
    apply hun
    · intro h
      apply hW'
      ext z
      constructor
      · intro _; trivial
      · intro _
        have : j.symm z ∈ W'.comap j.toRingHom := by rw [h]; trivial
        simpa [ValuationSubring.mem_comap] using this
    · rintro ⟨V, hV, hVe⟩
      apply hS
      refine ⟨V, hV, ?_⟩
      rw [← hVe, ValuationSubring.comap_comap]
      congr 1
      ext k
      exact (σ.commutes k).symm
  have hle : E' ≤ hcProL ka K l S :=
    le_iSup (fun E : {E : IntermediateField (ConstantFieldCompositum₃ ka K) (AlgebraicClosure K) //
      FiniteDimensional (ConstantFieldCompositum₃ ka K) E ∧ IsGalois (ConstantFieldCompositum₃ ka K) E ∧
        (∃ a : ℕ, Module.finrank (ConstantFieldCompositum₃ ka K) E = l ^ a) ∧ hcUnramOff ka K S E} => E.1)
      ⟨E', hfin', hg, ⟨a, by rw [← hr, ha]⟩, hun'⟩
  exact hle (memE' x hx)
