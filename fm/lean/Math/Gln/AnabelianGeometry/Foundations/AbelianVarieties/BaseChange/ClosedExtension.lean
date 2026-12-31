import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.BaseChange.UniversalDomain
import Gln.AnabelianGeometry.Foundations.Curves.MovingMultiples.TranscendenceBound
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.TranscendenceDegreeCompositum

noncomputable section

open Classical

namespace PadicSections.G.ExtensionSeparable

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.UniversalDomainBaseChange

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {K' : IntermediateField K Ω}

theorem sep_mono {F0 : IntermediateField K Ω} {E : IntermediateField K' Ω}
    (h : F0 ≤ E.restrictScalars K) {a : Ω} (ha : IsSeparable F0 a) : IsSeparable E a := by
  let φ : F0 →+* E := (IntermediateField.inclusion h).toRingHom
  have hc : (algebraMap E Ω).comp φ = algebraMap F0 Ω := by ext; rfl
  have hz : Polynomial.aeval a ((minpoly F0 a).map φ) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hc, ← Polynomial.aeval_def, minpoly.aeval]
  exact (Polynomial.Separable.map (f := φ) ha).of_dvd (minpoly.dvd E a hz)

theorem isSeparable_adjoin_baseChange (F0 F1 : IntermediateField K Ω) (h : ∀ a ∈ F1, IsSeparable F0 a) :
    ∀ a ∈ IntermediateField.adjoin K' (F1 : Set Ω),
      IsSeparable (IntermediateField.adjoin K' (F0 : Set Ω)) a := by
  set E := IntermediateField.adjoin K' (F0 : Set Ω)
  have hle : IntermediateField.adjoin K' (F1 : Set Ω) ≤ (separableClosure E Ω).restrictScalars K' := by
    rw [IntermediateField.adjoin_le_iff]
    intro b hb
    rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars, mem_separableClosure_iff]
    refine sep_mono (E := E) ?_ (h b hb)
    intro x hx
    exact IntermediateField.subset_adjoin K' (F0 : Set Ω) hx
  intro a ha
  have := hle ha
  rw [IntermediateField.mem_restrictScalars, mem_separableClosure_iff] at this
  exact this

theorem k0_le {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    (hk : IsAlgClosure K k) : ∀ c ∈ k0 K k Ω, c ∈ k0 K' (algebraicClosure K' Ω) Ω := by
  have : Algebra.IsAlgebraic K k := hk.isAlgebraic
  rintro c ⟨x, rfl⟩
  have h1 : IsAlgebraic K ((IsScalarTower.toAlgHom K k Ω) x) :=
    (Algebra.IsAlgebraic.isAlgebraic x).algHom (IsScalarTower.toAlgHom K k Ω)
  have h2 : IsAlgebraic K' ((IsScalarTower.toAlgHom K k Ω) x) := h1.tower_top K'
  exact ⟨⟨_, mem_algebraicClosure_iff.mpr h2⟩, rfl⟩

theorem trdeg_adjoin_baseChange_le (F : IntermediateField K Ω) (n : ℕ) (hF : Algebra.trdeg K F ≤ n) :
    Algebra.trdeg K' (IntermediateField.adjoin K' (F : Set Ω)) ≤ n :=
  PadicSections.G.ThetaVarieties.trdeg_adjoin_le_of_trdeg_le K' F n hF

theorem cl_ext (hK : Algebra.trdeg K K' < Cardinal.aleph0) (hΩ : IsAlgClosed Ω)
    (L : IntermediateField K Ω) (hL : IsAlgClosedFiniteTrdeg L) :
    ∃ L' : IntermediateField K' Ω, IsAlgClosedFiniteTrdeg L' ∧ L ≤ L'.restrictScalars K := by
  have := hΩ
  let L1 : IntermediateField K Ω := (algebraicClosure ↥(K' ⊔ L) Ω).restrictScalars K
  have h1 : K' ⊔ L ≤ L1 := fun x hx => by
    show x ∈ algebraicClosure ↥(K' ⊔ L) Ω
    rw [mem_algebraicClosure_iff]
    exact isAlgebraic_algebraMap (⟨x, hx⟩ : ↥(K' ⊔ L))
  have hK1 : K' ≤ L1 := le_sup_left.trans h1
  refine ⟨IntermediateField.extendScalars hK1, ?_, ?_⟩
  · rw [cl_iff hK, IntermediateField.extendScalars_restrictScalars]
    refine ⟨?_, ?_⟩
    · show IsAlgClosed (algebraicClosure ↥(K' ⊔ L) Ω)
      exact (IsAlgClosed.algebraicClosure_eq_bot_iff (F := ↥(algebraicClosure ↥(K' ⊔ L) Ω)) (E := Ω)).mp
        (algebraicClosure.algebraicClosure_eq_bot (F := ↥(K' ⊔ L)) (E := Ω))
    · show Algebra.trdeg K ↥((algebraicClosure ↥(K' ⊔ L) Ω).restrictScalars K) < Cardinal.aleph0
      refine (PadicSections.G.TranscendenceDegreeSupBound.trdeg_cl_eq (K' ⊔ L)).trans_lt ?_
      exact lt_of_le_of_lt (PadicSections.G.TranscendenceDegreeSupBound.trdeg_sup_le K' L) (Cardinal.add_lt_aleph0 hK hL.2)
  · rw [IntermediateField.extendScalars_restrictScalars]
    exact le_sup_right.trans h1

end PadicSections.G.ExtensionSeparable
