import Gln.AnabelianGeometry.ProPReciprocityLaw.Cusps.Assembly
import Gln.AnabelianGeometry.ProPReciprocityLaw.Cusps.Profinite
import Gln.AnabelianGeometry.ProPReciprocityLaw.Cusps.Specialization

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Cusps
open Filter Topology MulAction Forms.Rigidity Descent
open AnabelianReciprocityLaw (Extension)
open scoped Pointwise

theorem puncturedCurvesAreGeometric_of (baseChange : ProfiniteBaseChange) : PuncturedCurvesAreGeometric := by
  intro p K _ _ X hp hX h
  have := Fact.mk hp
  obtain ⟨M⟩ := isPuncturedCurve_iff.1 h
  exact ⟨Specialization.eventually_isUnramifiedAt M hX, fun v _ =>
    have := Algebra.charZero_of_charZero K (v.adicCompletion K)
    exists_isGroupOfCurve_iff.2 (M.nonempty_completion baseChange v)⟩

variable [RiemannExistence] {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] {X : Extension K}

theorem not_isGeometricWithCusps_of_inner (hX : IsProHyperbolic p X)
    (inner : ∀ e : X.E, ∃ d ∈ X.Δ, ∀ x ∈ X.Δ, e * x * e⁻¹ = d * x * d⁻¹) : ¬ IsGeometricWithCusps p X := fun h => by
  obtain ⟨ι⟩ := nonempty_embedding p K
  obtain ⟨Y, hY⟩ := exists_localCover hX h ι
  obtain ⟨N, A, g, hg, hP⟩ := (Y.eventually_exists_filling hX).exists
  obtain ⟨C, -, -, hC⟩ := A.exists_curve hX hP hY localGalois_le_globalGalois
  let Z := Subgroup.centralizer (X.Δ : Set X.E)
  have : CompactSpace Z := isCompact_iff_compactSpace.1 (Set.isClosed_centralizer _).isCompact
  let m : X.Δ × Z →* X.E := X.Δ.subtype.noncommCoprod Z.subtype fun d z => z.2 d d.2
  have onto : Function.Surjective m := fun e => by
    obtain ⟨d, hd, h⟩ := inner e
    refine ⟨(⟨d, hd⟩, ⟨d⁻¹ * e, fun x hx => ?_⟩), mul_inv_cancel_left d e⟩
    rw [mul_assoc, mul_inv_eq_iff_eq_mul.1 (h x hx)]
    group
  have isOpen := (A.π.comp m).isOpenMap_of_sigmaCompact (A.surjective_π.comp onto)
    (A.continuous_π.comp (continuous_subtype_val.fst'.mul continuous_subtype_val.snd')) _
    ((geometricPart N).isOpen.preimage continuous_fst)
  refine Examples.not_eventually_inner C hg hP ((hC _ (isOpen.mem_nhds ⟨1, N.one_mem, map_one _⟩)).mono ?_)
  rintro σ ⟨_, ⟨⟨d, z⟩, hd, rfl⟩, -, h⟩
  refine ⟨A.q ⟨d, hd⟩, A.surjective_q.forall.2 fun x => A.marking.isEmbedding.injective ((h _).trans ?_)⟩
  simp only [← map_mul, ← map_inv, A.marking_q, MonoidHom.comp_apply]
  refine congrArg A.π (show d.1 * z * x.1.1 * m (d, z)⁻¹ = d * x.1.1 * d.1⁻¹ from ?_)
  rw [map_inv, mul_assoc d.1, ← z.2 _ x.1.2, show m (d, z) = d * z from rfl]
  group

theorem bothCasesOccurWithCusps_of (baseChange : ProfiniteBaseChange) (examples : ProfiniteExamples) :
    BothCasesOccurWithCusps := by
  intro p g n hp hgn
  have := Fact.mk hp
  obtain ⟨K, _, _, X, hX, type, model⟩ := exists_puncturedModel_of_type examples p hgn
  obtain ⟨X', hX', type', inner⟩ := exists_inner type hgn
  exact ⟨K, ‹_›, ‹_›, X, X', hX, type, isPuncturedCurve_iff.2 model, hX', type', fun _ e _ => inner e,
    fun h => not_isGeometricWithCusps_of_inner hX' inner (puncturedCurvesAreGeometric_of baseChange p K X' hp hX' h)⟩

end MainClauses.AnabelianReciprocity.ProP.Cusps
