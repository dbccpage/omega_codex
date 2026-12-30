import Gln.AnabelianGeometry.ReciprocityLaw.LObjectEntireness.Character
import Gln.AnabelianGeometry.ReciprocityLaw.LObjectEntireness.Numerators
import Gln.AnabelianGeometry.ReciprocityLaw.LObjectEntireness.ZetaFactor
import Gln.AnabelianGeometry.ReciprocityLaw.Composition

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObjectEntireness
open NumberField Filter Topology

theorem criterion_of (unramified : ElementaryUnramified) (grouped : EntireInduced)
    (pole : PoleInduced) (G : GaloisSteps) (C : CurveSteps) (fillings : Weights.FillingsExist)
    (pure : Step.AbelianPure) (tate : ∀ (p : ℕ) [Fact p.Prime], DeRham.AxSenTate p)
    (ring : ∀ (p : ℕ) [Fact p.Prime], ∃ P : DeRham.DeRhamRing p,
      DeRham.FontaineMazur P ∧ DeRham.ConstituentsAreDeRham P)
    (either : LFunctions.AbelianOrCyclotomic)
    (entire : ∀ (K : Type) [Field K] [NumberField K] (X : Extension K), X.IsHyperbolic →
      ∀ (p : ℕ) [Fact p.Prime] ι, X.IsAdmissible p → X.IsCurve →
      ∀ (Y : X.Level) (V : Y.Layer p), HasEntirePartialLFunction V.ρ ι) :
    LObjectEntirenessCriterion := by
  intro K _ _ X hX p _ ε hε _ φ hφ x hx
  have value := hε.values φ hφ x hx
  have law := reciprocityLaw_of G C K X hX
  have decided (odd : p ≠ 2) (η : GaloisGroup K → ℤ_[p]ˣ) (ofCurve : X.IsCurve → η = ε)
      (near : X.IsAdmissible p → ∃ θ : GaloisGroup K →ₜ* ℤ_[p]ˣ, (∀ᶠ σ in 𝓝 1, θ σ = η σ) ∧
        ∀ (Y : X.Level) (V : Y.Layer p),
          ∃ Z, HasValue x (CompletedGroupRing.permutation p Y.R) Z ∧ V.IsZetaFunction θ Z) (ι) :
      X.CurveIffEntire η x ι := by
    unfold Extension.CurveIffEntire
    tfae_have 1 → 2
    | curve => by
      obtain rfl := ofCurve curve
      have hp : X.IsAdmissible p := ⟨odd, G.dirichlet_of_forall fun v => (law.everyPlace curve v).2,
        fun v _ => (law.everyPlace curve v).2, (law.everyPrime curve p).1⟩
      refine ⟨hp, fun Y => ?_⟩
      obtain ⟨V⟩ := (C.layers K X hX).2 Y p
      obtain ⟨T, hT⟩ := (eventually_cofinite.1
        (eventually_hasNumerator_iff (value Y V) unramified hX)).exists_finset
      obtain ⟨S, Q, c, f, hS, hf, hQ, h⟩ := grouped K _ _ _ _ ι (entire K X hX p ι hp curve Y V) T
      refine ⟨f, ⟨S, fun v => induced fun w : Above Y.L v => Q w.1, c, fun v hv => ?_, h⟩, hf⟩
      obtain ⟨σ, hσ, hP⟩ := not_not.1 (mt (hT v).2 fun h => hv (hS h))
      exact (hP _).2 (congrArg induced (funext fun w => ((hQ v hv w).2 _ (hσ w)).symm))
    tfae_have 2 → 3 := fun ⟨hp, h⟩ =>
      ⟨hp, fun Y => (h Y).imp fun _ hf => ⟨hf.1, fun s _ => hf.2.analyticAt s⟩⟩
    tfae_have 3 → 1
    | ⟨hp, h⟩ => by
      refine ((C.curveIffCurveOver K X).trans (C.curveOverIffModel K K X)).2
        (C.curveOfWeights K X p hX (G.abelianOfBasis K X p hX fun R => ?_) hp.density)
      obtain ⟨θ, hθ, value⟩ := near hp
      obtain ⟨W, agree, isOpen, one⟩ :=
        eventually_nhds_iff.1 ((X.continuous.tendsto' 1 1 (map_one _)).eventually hθ)
      obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen one
      obtain ⟨Y, V, hR, hV⟩ := either K X p hX hp (R ⊓ N.toOpenSubgroup)
      refine ⟨Y, V, hR.trans inf_le_left, hV.resolve_right fun hV => ?_⟩
      obtain ⟨Y, V, le, zeta⟩ := exists_hasZetaFactor G.abelianIffWeil hX hV ι
      have same : Y.elementaryFactor η = Y.elementaryFactor θ := funext₂ fun r _ => by
        simp only [Extension.Level.elementaryFactor, agree r (hN (hR (le r.2)).2)]
      obtain ⟨f, ⟨S, P, c, hP, hf⟩, analytic⟩ := h Y
      replace hP : ∀ v ∉ S, Y.HasNumerator θ x v (P v) := by
        simpa only [Extension.Level.HasNumerator, same] using hP
      refine pole K _ _ _ _ ι zeta S P c f (fun v hv => coeff_numerator (value Y V) (hP v hv)) ?_ hf
        analytic
      filter_upwards [eventually_hasNumerator_iff (value Y V) unramified hX,
        S.eventually_cofinite_notMem] with v ⟨σ, hσ, h⟩ hv using ⟨σ, hσ, (h _).1 (hP v hv)⟩
    tfae_finish
  obtain ⟨B, fontaineMazur, -⟩ := ring p
  refine ⟨fun Y V hV => ?_,
    fun odd => decided odd _ (fun _ => rfl) fun _ => ⟨ε, .of_forall fun _ => rfl, value⟩,
    fun odd => decided odd _ (fun curve => (funext (hε.cyclotomic curve)).symm)
      (exists_character hX hφ hx fillings (tate p) fontaineMazur pure)⟩
  filter_upwards [eventually_hasNumerator_iff (value Y V) unramified hX, eventually_above K hV]
    with v ⟨σ, hσ, h⟩ hV
  exact ⟨_, fun w => LFunctions.Partial.hasEulerPolynomial (hV w) (hσ w), h⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObjectEntireness
