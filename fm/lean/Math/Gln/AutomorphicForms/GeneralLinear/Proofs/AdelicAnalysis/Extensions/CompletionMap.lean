import Gln.AutomorphicForms.GeneralLinear.AdelicAnalysis.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdelicExtensionEmbedding
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis HeightOneSpectrum

variable {k k' : Type} [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k']

theorem lies (w : Pl k') (v : Pl k) (h : w.under (𝓞 k) = v) : w.asIdeal.LiesOver v.asIdeal := ⟨by rw [← h]; rfl⟩

def placeCompletionMap (w : Pl k') (v : Pl k) (h : w.under (𝓞 k) = v) : (v.valuation k).Completion →+* (w.valuation k').Completion :=
  haveI := lies w v h
  UniformSpace.Completion.mapRingHom (algebraMap (WithVal (v.valuation k)) (WithVal (w.valuation k')))
    (uniformContinuous_algebraMap_liesOver k k' v w).continuous

theorem continuous_placeCompletionMap (w : Pl k') (v : Pl k) (h : w.under (𝓞 k) = v) : Continuous (placeCompletionMap w v h) :=
  UniformSpace.Completion.continuous_map

theorem ram_eq (w : Pl k') (v : Pl k) (h : w.under (𝓞 k) = v) :
    v.asIdeal.ramificationIdx' w.asIdeal = w.asIdeal.ramificationIdx (𝓞 k) :=
  haveI := lies w v h
  Ideal.ramificationIdx'_eq_ramificationIdx _ _ v.ne_bot

open scoped WithZeroTopology in
theorem valued_placeCompletionMap (w : Pl k') (v : Pl k) (h : w.under (𝓞 k) = v) (x : (v.valuation k).Completion) :
    Valued.v (placeCompletionMap w v h x) = Valued.v x ^ w.asIdeal.ramificationIdx (𝓞 k) := by
  have := lies w v h
  refine UniformSpace.Completion.induction_on x ?_ fun a => ?_
  · have c1 : Continuous (fun y : (v.valuation k).Completion => (Valued.v y : WithZero (Multiplicative ℤ))) :=
      Valued.continuous_valuation_of_surjective (Valued.valuedCompletion_surjective_iff.mpr <| .of_comp (v.valuation_surjective k))
    have c2 : Continuous (fun y : (w.valuation k').Completion => (Valued.v y : WithZero (Multiplicative ℤ))) :=
      Valued.continuous_valuation_of_surjective (Valued.valuedCompletion_surjective_iff.mpr <| .of_comp (w.valuation_surjective k'))
    exact isClosed_eq (c2.comp (continuous_placeCompletionMap w v h)) (c1.pow _)
  · rw [placeCompletionMap, UniformSpace.Completion.mapRingHom_coe, Valued.valuedCompletion_apply, Valued.valuedCompletion_apply, ← ram_eq w v h]
    exact (valuation_liesOver k' v w a.ofVal).symm

def loc (w : Pl k') (v : Pl k) (h : w.under (𝓞 k) = v) : v.adicCompletion k →+* w.adicCompletion k' :=
  (adicCompletion.equiv k' w).symm.toRingHom.comp ((placeCompletionMap w v h).comp (adicCompletion.equiv k v).toRingHom)

theorem loc_cont (w : Pl k') (v : Pl k) (h : w.under (𝓞 k) = v) : Continuous (loc w v h) :=
  (adicCompletion.continuous_ofCompletion k' w).comp ((continuous_placeCompletionMap w v h).comp (adicCompletion.continuous_toCompletion k v))

theorem loc_val (w : Pl k') (v : Pl k) (h : w.under (𝓞 k) = v) (x : v.adicCompletion k) :
    Valued.v (loc w v h x) = Valued.v x ^ w.asIdeal.ramificationIdx (𝓞 k) :=
  valued_placeCompletionMap w v h x.toCompletion

theorem loc_alg (w : Pl k') (v : Pl k) (h : w.under (𝓞 k) = v) (x : k) :
    loc w v h (algebraMap k _ x) = algebraMap k' _ (algebraMap k k' x) := by
  have := lies w v h
  apply adicCompletion.ext
  rw [algebraMap_adicCompletion_toCompletion]
  show placeCompletionMap w v h (algebraMap k (v.adicCompletion k) x).toCompletion = _
  rw [algebraMap_adicCompletion_toCompletion, placeCompletionMap]
  exact UniformSpace.Completion.mapRingHom_coe _ _

theorem under_tendsto : Tendsto (fun w : Pl k' => w.under (𝓞 k)) cofinite cofinite := by
  refine Filter.Tendsto.cofinite_of_finite_preimage_singleton fun v => ?_
  have hf := IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 k')
  refine Set.Finite.of_finite_image (f := fun w : Pl k' => w.asIdeal) (hf.subset ?_) fun a _ b _ e => HeightOneSpectrum.ext e
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨w.isPrime, lies w v hw⟩

end GeneralLinearForms.Proofs₂.AdelicExtensionEmbedding
