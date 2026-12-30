import Gln.GaussianModel.ArthurParameters.Arithmetic.AutomorphicSpace
import Gln.GaussianModel.ArthurParameters.Arithmetic.AdelicCoordinates
import Gln.GaussianModel.ArthurParameters.SquareIntegrable.Defs

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Chevalley
open NumberField Matrix Arithmetic MeasureTheory GaussianFoundations.Ideles
open scoped AdeleRing MatrixGroups
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] {C : Cartan ι} (G : Chevalley C n)
variable {E : Type} [Field E] [NumberField E] (v : Place E)

def borelSets (Ω : Type) [MeasurableSpace Ω] : BooleanSubalgebra (Set Ω) :=
  ⟨⟨{s | MeasurableSet s}, fun _ p _ q => p.union q, fun _ p _ q => p.inter q⟩, .compl, .empty⟩

variable (E) in
def colours : RamanujanBound.Colours (G.Space E) := ⟨borelSets _, fun _ => id, G.measure E⟩

variable {Γ : Type} [Group Γ] [MulAction Γ (G.Space E)] (τ : Γ →* G.points (v.adicCompletion E))
variable (act : ∀ (γ : Γ) (ω : G.Space E), γ • ω = G.place v (τ γ) • ω)
include act

theorem measurableConstSMul : MeasurableConstSMul Γ (G.Space E) := ⟨fun γ => by simpa only [act] using measurable_const_smul _⟩
theorem smulInvariant : SMulInvariantMeasure Γ _ (G.measure E) := ⟨fun γ s _ => by simp only [act, measure_preimage_smul]⟩

theorem invariant : (G.colours E).Invariant Γ :=
  have := G.measurableConstSMul v τ act
  have := G.smulInvariant v τ act
  ⟨fun γ s (h : MeasurableSet s) => h.const_smul γ, fun γ s _ => measure_smul (G.measure E) γ s⟩

theorem isSymmetric : IsSymmetric (G.colours E) Γ := ⟨fun f l h => G.ergodic_away v l.memLp.aemeasurable fun g k =>
  h (.smul g) ⟨measurePreserving_smul g (G.measure E), fun s => (MeasurableEquiv.smul g).measurableSet_preimage (s := s), fun γ ω => by
    simp only [MeasurableEquiv.smul_apply, act, smul_smul, (G.commute_place v k _).eq]⟩⟩

theorem isAdelic [Group.FG Γ] (alg : ∀ γ a b, @IsAlgebraic ℤ _ _ _ (Ring.toIntAlgebra _) ((τ γ).1 a b)) : RamanujanBound.IsAdelic Γ (G.Space E) := by
  have : Countable Γ := let ⟨_, _, _, s⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.1 ‹Group.FG Γ›; s.countable
  have : Countable (Matrix n n E) := have := countable E; inferInstanceAs (Countable (n → n → E))
  have : Countable SL[n, E] := Subtype.countable
  have := G.measurableConstSMul v τ act
  let := ((algebraMap E (Adele E)).comp (Rat.castHom E)).toAlgebra
  have int {x} (h : IsIntegral ℚ x) : IsIntegral ℚ (adeleAt v x) := by
    have {R : Type} [CommRing R] [Algebra ℚ R] (f : Adele E →+* R) (y) (P : Polynomial ℚ) : f (P.aeval y) = P.aeval (f y) :=
      (P.aeval_algHom_apply f.toRatAlgHom y).symm
    refine ⟨_, Polynomial.monic_X.mul (minpoly.monic h), Adele.ext ?_ fun w => ?_⟩ <;> rw [← Polynomial.aeval_def, this]
    · simp
    · obtain rfl | ne := eq_or_ne w v <;> simp [*]
  obtain ⟨m, ρ, u, c, inj, h⟩ := exists_linear (algebraMap E (Adele E)) (G.toSpecialLinearGroup₂.comp ((G.place v).comp τ)) fun γ i j => by
    have alg : IsAlgebraic ℤ ((τ γ).1 i j) := by convert alg γ i j; exact Subsingleton.elim ..
    have alg := (alg.extendScalars (algebraMap ℤ ℚ).injective_int).isIntegral
    change IsIntegral ℚ (matrixAt v (τ γ).1 i j)
    rw [matrixAt_apply]
    split_ifs
    exacts [isIntegral_one.add (int (alg.sub isIntegral_one)), isIntegral_zero.add (int (alg.sub isIntegral_zero))]
  have emb := measurableEmbedding_sec (Λ := G.rational E)
  have sec := mk_sec (Λ := G.rational E)
  generalize Arithmetic.sec (G.rational E) = σ at emb sec
  let φ : SL[n, E] →* SL[n, 𝔸[E]] := Matrix.SpecialLinearGroup.map (algebraMap E _)
  have i : Function.Injective φ := fun _ _ e => Matrix.SpecialLinearGroup.ext _ _ fun i j => AdeleRing.algebraMap_injective (𝓞 E) E congr($e i j)
  have (γ : Γ) (ω : G.Space E) : ∃ a, φ a = G.toSpecialLinearGroup₂ ((σ (γ • ω))⁻¹ * (G.place v (τ γ) * σ ω)) := by
    obtain ⟨a, m, e⟩ := QuotientGroup.eq.1 ((sec _).trans ((act γ ω).trans (congrArg (G.place v (τ γ) • ·) (sec ω).symm)))
    exact ⟨G.toSpecialLinearGroup₂ ⟨a, m⟩, Subtype.ext congr($e.1)⟩
  choose a e using this
  have k : Continuous (G.toSpecialLinearGroup₂ (R := 𝔸[E])) := G.isClosedEmbedding_points.continuous.subtype_mk _
  refine isAdelic_of_adeles (a := fun γ ω => (a γ ω, γ)) (ρ := ρ) (u := fun ω => u (G.toSpecialLinearGroup₂ (σ ω)⁻¹)) (fun γ b => ?_)
    (fun γ δ ω => Prod.ext (i (by simp [e, mul_smul, mul_assoc])) rfl) ((c.comp k).measurable.comp emb.measurable.inv)
    (fun _ _ e => emb.injective (inv_injective (G.isClosedEmbedding_points.injective congr(($(inj e)).1)))) fun γ ω i => ?_
  · simp only [Prod.ext_iff, ← i.eq_iff, e]
    exact .inter ((emb.measurable.comp (measurable_const_smul γ)).inv.mul (emb.measurable.const_mul _)
      (isClosed_eq k (continuous_const (y := φ b.1))).measurableSet) (.const (γ = b.2))
  · exact (congrArg (u · i) (show _ = φ (a γ ω) * _ by simp [e, mul_assoc])).trans (h (a γ ω, γ) (G.toSpecialLinearGroup₂ (σ ω)⁻¹) i)

end ArthurParameters.Chevalley
