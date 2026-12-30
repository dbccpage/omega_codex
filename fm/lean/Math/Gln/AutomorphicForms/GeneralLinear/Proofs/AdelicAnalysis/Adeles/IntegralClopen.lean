import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Adeles.SmallIntegers

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdeleNormBasics
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k]

theorem cont_mix : Continuous (InfiniteAdeleRing.ringEquiv_mixedSpace k) := by
  refine Continuous.prodMk (continuous_pi fun v => ?_) (continuous_pi fun v => ?_)
  · exact (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal v.2).continuous.comp (continuous_apply v.1)
  · exact (InfinitePlace.Completion.isometry_extensionEmbedding v.1).continuous.comp (continuous_apply v.1)

theorem cont_mix_symm : Continuous (InfiniteAdeleRing.ringEquiv_mixedSpace k).symm := by
  refine continuous_pi fun v => ?_
  by_cases hv : v.IsReal
  · have : (fun y => (InfiniteAdeleRing.ringEquiv_mixedSpace k).symm y v) =
        fun y => (InfinitePlace.Completion.isometryEquivRealOfIsReal hv).symm (y.1 ⟨v, hv⟩) := by
      funext y
      apply (InfinitePlace.Completion.isometryEquivRealOfIsReal hv).injective
      rw [IsometryEquiv.apply_symm_apply]
      exact congrArg (fun z : mixedEmbedding.mixedSpace k => z.1 ⟨v, hv⟩) ((InfiniteAdeleRing.ringEquiv_mixedSpace k).apply_symm_apply y)
    rw [this]
    exact (IsometryEquiv.continuous _).comp ((continuous_apply _).comp continuous_fst)
  · have hv' := InfinitePlace.not_isReal_iff_isComplex.1 hv
    have : (fun y => (InfiniteAdeleRing.ringEquiv_mixedSpace k).symm y v) =
        fun y => (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hv').symm (y.2 ⟨v, hv'⟩) := by
      funext y
      apply (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hv').injective
      rw [IsometryEquiv.apply_symm_apply]
      exact congrArg (fun z : mixedEmbedding.mixedSpace k => z.2 ⟨v, hv'⟩) ((InfiniteAdeleRing.ringEquiv_mixedSpace k).apply_symm_apply y)
    rw [this]
    exact (IsometryEquiv.continuous _).comp ((continuous_apply _).comp continuous_snd)

theorem continuous_infinitePart₃ : Continuous (pinf (k := k)) := cont_mix.comp continuous_fst
theorem continuous_einf : Continuous (infiniteInclusion (k := k)) := Continuous.prodMk cont_mix_symm continuous_const
theorem continuous_adeleLocalComponent (v : Pl k) : Continuous (pv v) := (RestrictedProduct.continuous_eval v).comp continuous_snd

theorem cont_single (v : Pl k) :
    Continuous (RestrictedProduct.single (fun w : Pl k => w.adicCompletionIntegers k) v) := by
  have hS : cofinite ≤ 𝓟 ({v}ᶜ : Set (Pl k)) := by simp
  let g : v.adicCompletion k → RestrictedProduct (fun w : Pl k => w.adicCompletion k)
      (fun w : Pl k => (w.adicCompletionIntegers k : Set (w.adicCompletion k))) (𝓟 ({v}ᶜ : Set (Pl k))) :=
    fun x => ⟨Pi.single v x, by
      rw [eventually_principal]; intro w hw
      rw [Pi.single_eq_of_ne hw]; exact zero_mem _⟩
  have hg : Continuous g := RestrictedProduct.continuous_rng_of_principal.2 (continuous_single v)
  exact (RestrictedProduct.continuous_inclusion hS).comp hg

theorem cont_ev (v : Pl k) : Continuous (ev v) := Continuous.prodMk continuous_const (cont_single v)

theorem ext' (x y : Ad k) (h : pinf x = pinf y) (h' : ∀ v, pv v x = pv v y) : x = y :=
  Prod.ext ((InfiniteAdeleRing.ringEquiv_mixedSpace k).injective h) (RestrictedProduct.ext _ _ h')

theorem einf' (x : EE k) : pinf (infiniteInclusion x) = x ∧ ∀ v, pv v (infiniteInclusion x) = 0 :=
  ⟨(InfiniteAdeleRing.ringEquiv_mixedSpace k).apply_symm_apply x, fun _ => rfl⟩

theorem ev' (v : Pl k) (x : v.adicCompletion k) : pinf (ev v x) = 0 ∧ pv v (ev v x) = x ∧ ∀ w ≠ v, pv w (ev v x) = 0 :=
  ⟨map_zero (InfiniteAdeleRing.ringEquiv_mixedSpace k), RestrictedProduct.single_eq_same (fun w : Pl k => w.adicCompletionIntegers k) v x,
    fun w hw => RestrictedProduct.single_eq_of_ne (fun w : Pl k => w.adicCompletionIntegers k) x hw⟩

theorem integralAdele_iff_mem_adicCompletionIntegers (x : Ad k) : IsIntegralAdele₂ x ↔ ∀ v, x.2 v ∈ v.adicCompletionIntegers k :=
  forall_congr' fun v => nrm_int v _

theorem alg' (x : k) : pinf (algebraMap k (Ad k) x) = mixedEmbedding k x ∧ (∀ v, pv v (algebraMap k (Ad k) x) = algebraMap k _ x) ∧
    (IsIntegralAdele₂ (algebraMap k (Ad k) x) ↔ ∃ o : 𝓞 k, (o : k) = x) := by
  have h2 : ∀ v, pv v (algebraMap k (Ad k) x) = algebraMap k _ x := fun v => rfl
  have hv : ∀ v : Pl k, Valued.v (algebraMap k (v.adicCompletion k) x) = v.valuation k x := fun v =>
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v x
  refine ⟨(InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp (x := x)).symm, h2, ?_, ?_⟩
  · intro h
    refine HeightOneSpectrum.mem_integers_of_valuation_le_one k x fun v => ?_
    have := (nrm_int v _).1 (h v)
    rwa [h2, HeightOneSpectrum.mem_adicCompletionIntegers, hv] at this
  · rintro ⟨o, rfl⟩ v
    rw [h2, nrm_int, HeightOneSpectrum.mem_adicCompletionIntegers, hv]
    exact v.valuation_le_one (K := k) o

theorem ae' (x : Ad k) : ∀ᶠ v in cofinite, ‖pv v x‖ ≤ 1 :=
  x.2.2.mono fun v h => (nrm_int v _).2 h

theorem ex' (e : EE k) (f : ∀ v : Pl k, v.adicCompletion k) (h : ∀ᶠ v in cofinite, ‖f v‖ ≤ 1) :
    ∃ x : Ad k, pinf x = e ∧ ∀ v, pv v x = f v :=
  ⟨((InfiniteAdeleRing.ringEquiv_mixedSpace k).symm e, ⟨f, h.mono fun v h => (nrm_int v _).1 h⟩),
    (InfiniteAdeleRing.ringEquiv_mixedSpace k).apply_symm_apply e, fun _ => rfl⟩

theorem den' (x : Ad k) : ∃ N : ℕ, N ≠ 0 ∧ IsIntegralAdele₂ ((N : Ad k) * x) := by
  have hf : {v | ¬ ‖pv v x‖ ≤ 1}.Finite := ae' x
  obtain ⟨N, hN, h⟩ := small hf.toFinset (fun v => (max 1 ‖pv v x‖)⁻¹) (fun v => by positivity)
  refine ⟨N, hN, fun v => ?_⟩
  rw [map_mul, map_natCast, norm_mul]
  by_cases hv : ‖pv v x‖ ≤ 1
  · exact mul_le_one₀ (nrm_nat v N) (norm_nonneg _) hv
  · have := h v (hf.mem_toFinset.2 hv)
    calc _ ≤ (max 1 ‖pv v x‖)⁻¹ * max 1 ‖pv v x‖ := by gcongr; exact le_max_right _ _
      _ = 1 := inv_mul_cancel₀ (by positivity)

theorem opn' : IsClopen {x : Ad k | IsIntegralAdele₂ x} := by
  constructor
  · have : {x : Ad k | IsIntegralAdele₂ x} = ⋂ v, (fun x => ‖pv v x‖) ⁻¹' Set.Iic 1 := by ext x; simp [IsIntegralAdele₂]
    rw [this]
    exact isClosed_iInter fun v => isClosed_Iic.preimage (continuous_adeleLocalComponent v).norm
  · have : {x : Ad k | IsIntegralAdele₂ x} = Prod.snd ⁻¹' {f : FiniteAdeleRing (𝓞 k) k | ∀ v, f.1 v ∈ v.adicCompletionIntegers k} := by
      ext x; exact integralAdele_iff_mem_adicCompletionIntegers x
    rw [this]
    exact (RestrictedProduct.isOpen_forall_mem fun v => Valued.isOpen_valuationSubring _).preimage continuous_snd

end GeneralLinearForms.Proofs₂.AdeleNormBasics
