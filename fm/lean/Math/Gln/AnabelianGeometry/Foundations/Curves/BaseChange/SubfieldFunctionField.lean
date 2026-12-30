import Gln.AnabelianGeometry.Foundations.Curves.BaseChange.SubfieldFinitelyGenerated

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

section
variable {k L κ F : Type} [Field k] [Field L] [Algebra k L] [Field κ] [Field F] [Algebra k κ]
  [Algebra κ F] [Algebra L F] (k' : IntermediateField k κ)

attribute [local instance] constantCompositumAlgebraConstants constantCompositumAlgebraBase constantCompositumAlgebraTop

theorem nmSub_key (hF : IsConstantCompositum k L κ F) (x0 : L)
    (halg : Algebra.IsAlgebraic (IntermediateField.adjoin k {x0}) L) (f : L) :
    IsAlgebraic (IntermediateField.adjoin k' {algebraMap L (constantCompositumSubfield (L := L) (F := F) k') x0})
      (algebraMap L (constantCompositumSubfield (L := L) (F := F) k') f) := by
  set φ := algebraMap L (constantCompositumSubfield (L := L) (F := F) k')
  set K1 := IntermediateField.adjoin k' {φ x0}
  set A0 := IntermediateField.adjoin k {x0}
  have hA0 : A0.toSubfield ≤ Subfield.comap φ K1.toSubfield := by
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
    rintro _ (⟨a, rfl⟩ | hs)
    · show φ (algebraMap k L a) ∈ K1
      rw [constantCompositum_compat_base k' hF]
      exact K1.algebraMap_mem _
    · rw [Set.mem_singleton_iff] at hs
      subst hs
      exact IntermediateField.mem_adjoin_simple_self k' (φ _)
  let ψ : A0 →+* K1 := RingHom.codRestrict (φ.comp (algebraMap A0 L)) K1 (fun y => hA0 y.2)
  obtain ⟨p, hp0, hpf⟩ := (Algebra.IsAlgebraic.isAlgebraic f : IsAlgebraic A0 f)
  refine ⟨p.map ψ, (Polynomial.map_ne_zero_iff ψ.injective).mpr hp0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have e : (algebraMap K1 (constantCompositumSubfield (L := L) (F := F) k')).comp ψ = φ.comp (algebraMap A0 L) :=
    RingHom.ext fun _ => rfl
  rw [e, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, hpf, map_zero]

theorem isAlgebraic_adjoin_constantCompositum (hF : IsConstantCompositum k L κ F) (x0 : L)
    (halg : Algebra.IsAlgebraic (IntermediateField.adjoin k {x0}) L) :
    Algebra.IsAlgebraic (IntermediateField.adjoin k' {algebraMap L (constantCompositumSubfield (L := L) (F := F) k') x0})
      (constantCompositumSubfield (L := L) (F := F) k') := by
  set K1 := IntermediateField.adjoin k' {algebraMap L (constantCompositumSubfield (L := L) (F := F) k') x0}
  set A := algebraicClosure K1 (constantCompositumSubfield (L := L) (F := F) k')
  have htop : (⊤ : Subfield (constantCompositumSubfield (L := L) (F := F) k')) ≤ A.toSubfield := by
    rw [← constantCompositum_closure_eq_top_self k', Subfield.closure_le]
    rintro _ (⟨f, rfl⟩ | ⟨a, rfl⟩)
    · exact mem_algebraicClosure_iff.mpr (nmSub_key k' hF x0 halg f)
    · apply mem_algebraicClosure_iff.mpr
      have e : algebraMap k' (constantCompositumSubfield (L := L) (F := F) k') a =
          algebraMap K1 (constantCompositumSubfield (L := L) (F := F) k') ⟨_, K1.algebraMap_mem a⟩ := rfl
      rw [e]
      exact isAlgebraic_algebraMap _
  exact ⟨fun z => mem_algebraicClosure_iff.mp (htop (Subfield.mem_top z))⟩

theorem transcendental_algebraMap_constantCompositum [IsAlgClosed k'] (hF : IsConstantCompositum k L κ F) (x0 : L)
    (halg : Algebra.IsAlgebraic (IntermediateField.adjoin k {x0}) L) :
    Transcendental k' (algebraMap L (constantCompositumSubfield (L := L) (F := F) k') x0) := by
  intro hx
  obtain ⟨f0, hf0⟩ := exists_algebraMap_not_mem_constants hF
  apply hf0
  have : Algebra.IsAlgebraic k' (IntermediateField.adjoin k' {algebraMap L (constantCompositumSubfield (L := L) (F := F) k') x0}) :=
    IntermediateField.isAlgebraic_adjoin_simple hx.isIntegral
  have h1 := IsAlgebraic.restrictScalars (R := k') (nmSub_key k' hF x0 halg f0)
  obtain ⟨c, hc⟩ := constantCompositum_constants_algebraically_closed k' _ h1
  refine ⟨(c : κ), ?_⟩
  have := congrArg Subtype.val hc
  rw [constantCompositum_coe_algebraMap_constants, coe_algebraMap_constantCompositum] at this
  exact this

theorem isFunField_constantCompositum [IsAlgClosed k'] (hF : IsConstantCompositum k L κ F) : B.IsFunField k' (constantCompositumSubfield (L := L) (F := F) k') := by
  obtain ⟨x0, -, halg⟩ := hF.1.2.1
  exact ⟨fg_top_constantCompositum k' hF, ⟨_, transcendental_algebraMap_constantCompositum k' hF x0 halg, isAlgebraic_adjoin_constantCompositum k' hF x0 halg⟩, constantCompositum_constants_algebraically_closed k'⟩

end

theorem constantCompositumIsFunctionField_holds : constantCompositumIsFunctionField := by
  intro k L κ F _ _ _ _ _ _ _ _ _ _ hF k' hk'
  exact constantCompositum_isBaseChange k' hF (isFunField_constantCompositum k' hF)

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
