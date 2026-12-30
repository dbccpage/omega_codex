import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProPGroupsOfCurves
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OpenImageReduction.OpenQuotient

noncomputable section
namespace ProPGrothendieck.ProPGroupsOfCurves
open IntermediateField ProPGrothendieck.OpenImageReduction
theorem exists_curve_over_constants {p : ℕ} {P : Set ℕ} {K k Q E : Type} [Field K] [CharZero K] [Field k] [Algebra K k] [Group Q] [TopologicalSpace Q] [CompactSpace Q]
    [Group E] [TopologicalSpace E] [T2Space E] {j : Q →* E} {π : E →* (k ≃ₐ[K] k)} (fm : IsProSigmaExtension p P j π) {Z} (z : IsCompleteCurveKernel p P π Z) :
    ∃ (K1 Ω : Type) (_ : Field K1) (_ : CharZero K1) (_ : Algebra K K1) (_ : FiniteDimensional K K1) (_ : Field Ω) (_ : Algebra K1 Ω) (_ : Algebra K Ω)
      (_ : IsScalarTower K K1 Ω) (_ : IsAlgClosed Ω) (L : IntermediateField K1 Ω) (C : _) (e : algebraicClosure K Ω ≃ₐ[K] k) (φ : (Ω ≃ₐ[L] Ω) →* E) (h : Ge L →* Q),
      Cv L C ∧ Continuous φ ∧ Function.Surjective φ ∧ Continuous h ∧ Function.Surjective h ∧ h.ker = NuS L C P ∧ φ.ker = (NuS L C P).map (Ge L).subtype ∧
      j.range.comap φ = Ge L ∧ (∀ s, j (h s) = φ s.1) ∧ (∀ (s : Ω ≃ₐ[L] Ω) (x y : algebraicClosure K Ω), (y : Ω) = s x → e y = π (φ s) (e x)) ∧
      Z = ((NuS L ∅ {p}).map (Ge L).subtype).map φ := by
  obtain ⟨-, j1, j2, jk⟩ := fm
  obtain ⟨Ω, _, _, _, L0, a0, C, φ, e, ⟨g1, g2, g3, f1, f, g4, g5⟩, g6⟩ := z
  have ef : Algebra.EssFiniteType K L0 := essFiniteType_iff.2 g1
  obtain ⟨K1, _, _, fd, _, _, m, cl⟩ : ∃ (K1 : Type) (_ : Field K1) (_ : Algebra K K1) (_ : FiniteDimensional K K1) (_ : Algebra K1 Ω) (_ : IsScalarTower K K1 Ω),
      (∀ c, algebraMap K1 Ω c ∈ L0) ∧ ∀ x ∈ L0, IsAlgebraic K x → ∃ c, algebraMap K1 Ω c = x :=
    ⟨algebraicClosure K L0, _, _, finite_of_isAlgebraic_of_essFiniteType K _ L0, inferInstance, .of_algebraMap_eq fun _ => rfl, fun c => c.1.2,
      fun x hx h => ⟨⟨⟨x, hx⟩, mem_algebraicClosure_iff.2 (isAlgebraic_iff.2 h)⟩, rfl⟩⟩
  obtain ⟨L, rfl⟩ : ∃ M : IntermediateField K1 Ω, M.restrictScalars K = L0 := ⟨L0.toSubfield.toIntermediateField m, rfl⟩
  have : CharZero K1 := charZero_of_injective_algebraMap (algebraMap K K1).injective
  have : Algebra.EssFiniteType K L := ef
  obtain ⟨C, φ, g3, f1, f, e2, g4, g5, g6⟩ : ∃ (C : Set (ValuationSubring L)) (φ : (Ω ≃ₐ[L] Ω) →* E), C.Finite ∧ Continuous φ ∧ Function.Surjective φ ∧
      j.range.comap φ = Ge L ∧ φ.ker = (NuS L C P).map (Ge L).subtype ∧ (∀ (s : Ω ≃ₐ[L] Ω) (x y : algebraicClosure K Ω), (y : Ω) = s x → e y = π (φ s) (e x)) ∧
      Z = ((NuS L ∅ {p}).map (Ge L).subtype).map φ := ⟨C, φ, g3, f1, f, (comap_range_eq_geometric_group jk g5).trans (hn_ge L), g4.trans (map_NuS_restrictScalars L C P), g5,
        g6.trans (congrArg (Subgroup.map φ) (map_NuS_restrictScalars (K := K) L ∅ {p}))⟩
  obtain ⟨h, r⟩ := exists_geometricGroup_hom_of_comap_range_eq j2 e2
  exact ⟨K1, Ω, _, ‹_›, _, fd, _, _, _, ‹_›, ‹_›, L, C, e, φ, h, ⟨essFiniteType_iff.1 (.of_comp K K1 L), (trdeg_restrictScalars_eq (K := K) L).trans g2, eq_bot_iff.2 fun x hx =>
    let ⟨c, hc⟩ := cl x x.2 ((isAlgebraic_iff_of_constantExtension K K1 _).1 (isAlgebraic_iff.1 (mem_algebraicClosure_iff.1 hx))); ⟨c, Subtype.ext hc⟩, a0, g3⟩, f1, f,
    (j1.isClosedEmbedding j2).isEmbedding.continuous_iff.2 ((f1.comp continuous_subtype_val).congr fun s => (r s).symm),
    fun y => let ⟨s, o⟩ := f (j y); ⟨⟨s, e2.le ⟨y, o.symm⟩⟩, j2 ((r _).trans o)⟩, Subgroup.ext fun s => by
      rw [← Subgroup.mem_map_iff_mem (K := NuS L C P) (Ge L).subtype_injective, ← g4, MonoidHom.mem_ker, MonoidHom.mem_ker, ← map_eq_one_iff j j2, r]; rfl,
    g4, e2, r, g5, g6⟩
end ProPGrothendieck.ProPGroupsOfCurves
