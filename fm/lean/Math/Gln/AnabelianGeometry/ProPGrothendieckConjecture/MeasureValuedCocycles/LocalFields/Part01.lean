import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.LocalFields.FixedFieldStatements

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open NumberField AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.SecondMomentDistributions (ProP)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (MarkSys)
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Eps Gam Geo)
open AbsoluteGrothendieck.L0 (Qb IsLine1)
open AbsoluteGrothendieck.GenusZeroProLGluing (IsPadicPower₂ Fre IsMarkedExtension₂ chi InL Can CanI IsEmbeddingOverBase Out Iso IsMarkedExtensionIso IsMarkedMap)
open AbsoluteGrothendieck.ThricePuncturedLine (G1E IsProLTripodExtension ThricePuncturedLineConclusion CjP)
variable (l : ℕ) [Fact l.Prime]
omit [Fact l.Prime] in
theorem exists_apply_eq_of_isAlgebraic₃ {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {j : Kb k →+* Ω} (ho : IsEmbeddingOverBase k j) {z : Ω} (hz : IsAlgebraic k z) :
    ∃ s, j s = z := by
  letI : Algebra (Kb k) Ω := j.toAlgebra
  haveI : IsScalarTower k (Kb k) Ω := IsScalarTower.of_algebraMap_eq fun c => (ho c).symm
  exact minpoly.mem_range_of_degree_eq_one (Kb k) z
    (IsAlgClosed.degree_eq_one_of_irreducible (Kb k) (minpoly.irreducible (hz.isIntegral.tower_top)))

theorem local_field_lemma_one : LineGroupIsMarkedExtension₂ l := by
  intro k _ _ E _ _ _ pr x ε h Ω _ _ _ _ _ j hε hp hT ho
  obtain ⟨π, p1, p2, p3, p4, p5, -, p6⟩ := hT Ω j ho
  have := AbsoluteGrothendieck.GenusZeroProLGluing.co_cpt hp
  have hy : Function.Injective (![0, 1] : Fin 2 → k) := fun a b e => by
    fin_cases a <;> fin_cases b <;> simp_all
  obtain ⟨z, hz, hν⟩ := AbsoluteGrothendieck.GenusZeroProLGluing.line_group_free_on_conj_canonical_generators (l := l) (K := k) (ζ := fun M => j (ε M)) (fun M => (hε.1 M).map_of_injective j.injective)
    (fun M N => by rw [← map_pow, hε.2]) (m := 0) hy (π := AbsoluteGrothendieck.GenusZeroProLGluing.co_geo ho p3)
    (continuous_induced_rng.2 (p1.comp continuous_subtype_val)) (fun f => by
      obtain ⟨γ, hγ⟩ := p2 f
      refine ⟨⟨γ, fun w hw => ?_⟩, Subtype.ext hγ⟩
      obtain ⟨s, rfl⟩ := exists_apply_eq_of_isAlgebraic₃ ho hw
      rw [← p3, hγ, f.2, AlgEquiv.one_apply]) fun γ => Subtype.ext_iff.trans (p4 γ)
  refine ⟨z, π, hz, ⟨p1, p3, fun γ hγ => (p4 γ).2 ?_, fun c => ?_⟩, p2, p4, fun c => ?_, p6⟩
  · have hg : γ ∈ Geo k Ω := by
      obtain ⟨O, a, -, -, i⟩ := hγ
      exact i.1
    exact ⟨hg, fun V _ _ _ hV => hV ⟨γ, hg⟩ hγ⟩
  · obtain ⟨ν, a, b⟩ := hν c
    obtain ⟨f, hf⟩ := isConj_iff.1 b.symm
    exact ⟨ν, f, a, (congrArg Subtype.val hf).symm⟩
  · obtain ⟨ν, a, b⟩ := hν c
    obtain ⟨f, hf⟩ := isConj_iff.1 b
    obtain ⟨g, y, h1, h2⟩ := (p5 c).2 ν a
    refine ⟨f * g, y, h1, ?_⟩
    have e : AbsoluteGrothendieck.GenusZeroProLGluing.co_geo ho p3 ν = g * y * g⁻¹ := Subtype.ext h2
    rw [← hf, e]
    congr 1
    group
end ProPGrothendieck.MeasureValuedCocycles
