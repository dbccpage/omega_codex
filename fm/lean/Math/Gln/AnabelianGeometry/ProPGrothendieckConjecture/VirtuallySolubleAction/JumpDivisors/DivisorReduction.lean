import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.JumpDivisors.NormalisingGroupDivisors
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.StableFamilies
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.FunctionRing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Splittings.SaturatedIdeal

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module Submodule
theorem ho_of (_ : BoundedFunctionRingProperties ∧ SpansStabiliseUniformly ∧ CommonConstituentsAreRare ∧ RisingFamiliesPersist ∧ SplittingSymmetries ∧ YK' ∧ StableFamilyInclusion) (oc : TranslateCount) (ni : NoIdempotentAtTrivialCharacter) (ja : JumpDivisorsFiniteContainPolar) (js : JumpDivisorsLayerProperty) (jl : PolarDivisorsLayerProperty) (jt : ProjectorPolarDivisorsCondition) : NoOrthogonalSplitting := by
  intro p _ Q _ _ _ _ _ _ g a b G₀ h1 h2 h3 h4 h5 E _ _ _ _ κ h6 h7 U₀ h8 h9 P gp cp np nd Y m y1 y2 y3 M n m1 m2 m3
  replace ja := ja p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 Y m y1 y2 y3 M n m1 m2 m3
  replace js := js p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 Y m y1 y2 y3 M n m1 m2 m3
  replace jl := jl p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 Y m y1 y2 y3 M n m1 m2 m3
  replace jt := jt p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 Y m y1 y2 y3 M n m1 m2 m3
  replace ni := ni p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 U₀ le_rfl h9.1 (M U₀) (m1.1.2 U₀ le_rfl h9.1).1.1
  have fv := fun U o => (kf_holds p Q g a b G₀ h1 h2 h3 h4 h5 U U o o).1
  obtain ⟨h, x, χ, u⟩ := universalStatement_holds p Q g a b G₀ h1 h2 h3 h4 h5 U₀ h9.1
  generalize κ.range = G at *
  by_contra! c
  refine not_exists.2 nd (oc p Q g a b G₀ h1 h2 h3 h4 h5 P (h8.trans gp) cp U₀ (fun U => JumpDivisors G (Y U)) (fun U => ProjectorPolarDivisors (M U)) h9 (fun U l o => ⟨(ja U l o).1, fun S s => ⟨s.1, fun k r => ?_⟩, (ja U l o).2, js U l o, jl U l o, jt U l o⟩) (ni ?_))
  · obtain ⟨_, -⟩ := (boundedRingNoetherianFactorial_holds p U (fv U o)).2.1
    exact ho_nat cp gp np o (y1.1.2 U l o).1.1 (y2 U l o).2 r s
  obtain ⟨_, -⟩ := (boundedRingNoetherianFactorial_holds p U₀ (fv U₀ h9.1)).2.1
  obtain ⟨r, t⟩ : ∃ r, HoldsOffThinSet fun ψ : Pt p U₀ => finrank ℂ_[p] (ContinuousTwistedCocycles ψ) = r := by
    by_cases z : ∀ ψ : Pt p U₀, Continuous ψ → ψ = 1
    · exact ⟨_, Th_of_forall_continuous fun ψ c => by rw [z ψ c]⟩
    push Not at z
    obtain ⟨ψ, c, z⟩ := z
    obtain ⟨y, z⟩ := DFunLike.ne_iff.1 z
    obtain ⟨F, k⟩ := exists_evaluation_universalCharacter (ub_of_uv h2 u)
    refine ⟨2 * h - 1, _, sub_mem (character_apply_mem_boundedFunctions y) (character_apply_mem_boundedFunctions 1), ⟨ψ, trivial, c, by simpa [sub_eq_zero] using z⟩, fun ζ _ c o => ?_⟩
    have e : (F ζ).toMonoidHom.comp χ = ζ := MonoidHom.ext (k ζ c).2
    have := (cocycles_eq_g3Z_and_finrank h1 h2 u (k ζ c).1 (by rw [e]; rintro rfl; simp at o)).2
    rwa [e] at this
  have t' := Th_and_of_isDomain t (m1.2 U₀ le_rfl h9.1)
  rw [Subgroup.relIndex_self, mul_one] at t'
  have ne : r ≠ n + 1 := fun z => c.2 (holdsOffThinSubset_mono t' fun ψ _ d o => by
    obtain ⟨-, -, -, _, x, -, -, -, w⟩ := fv U₀ h9.1
    have := i1_fd x w ψ
    obtain ⟨O, i, cr, s⟩ := (m1.1.2 U₀ le_rfl h9.1).1.2
    exact eq_of_le_of_finrank_eq (s O le_rfl i le_rfl cr ψ d).2.1 (by rw [o.1, o.2, z]))
  refine holdsOffThinSubset_mono (Th_and_of_isDomain (m2 U₀ le_rfl h9.1).2 t') fun ψ _ _ o => ⟨o.1, fun z => ?_, fun z => ne (by rw [← o.2.1, ← o.2.2, z])⟩
  have : finrank ℂ_[p] (TwistedCoboundaries ψ) ≤ 1 := (finrank_span_le_card _).trans (by simp)
  have := c.1
  rw [← z, o.2.2] at *
  omega
end ProPGrothendieck.VirtuallySolubleAction
