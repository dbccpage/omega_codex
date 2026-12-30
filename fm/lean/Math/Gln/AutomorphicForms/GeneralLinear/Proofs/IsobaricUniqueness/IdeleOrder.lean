import Gln.AutomorphicForms.GeneralLinear.Proofs.IsobaricUniqueness.FinitePartOrder

open NumberField IsDedekindDomain RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.IsobaricIdeleOrder
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis

variable {k : Type} [Field k] [NumberField k]

theorem ord_finite (x : (Ad k)ˣ) : {v : Pl k | ord v x ≠ 0}.Finite := by
  have h1 : ∀ᶠ v in Filter.cofinite, fin (x : Ad k) v ∈ v.adicCompletionIntegers k :=
    RestrictedProduct.eventually _ _ (fin (x : Ad k))
  have h2 : ∀ᶠ v in Filter.cofinite, fin ((x⁻¹ : (Ad k)ˣ) : Ad k) v ∈ v.adicCompletionIntegers k :=
    RestrictedProduct.eventually _ _ (fin ((x⁻¹ : (Ad k)ˣ) : Ad k))
  exact Filter.eventually_cofinite.mp ((h1.and h2).mono (fun v hv => (ord_eq_zero_iff v x).mpr hv))

theorem ord_open : IsOpen {x : (Ad k)ˣ | ∀ v : Pl k, ord v x = 0} := by
  have hU : IsOpen {f : FiniteAdeleRing (𝓞 k) k | ∀ v, f v ∈ v.adicCompletionIntegers k} :=
    RestrictedProduct.isOpen_forall_mem (fun v => Valued.isOpen_valuationSubring _)
  have hc1 : Continuous (fun x : (Ad k)ˣ => fin (x : Ad k)) :=
    continuous_snd.comp Units.continuous_val
  have hc2 : Continuous (fun x : (Ad k)ˣ => fin ((x⁻¹ : (Ad k)ˣ) : Ad k)) :=
    continuous_snd.comp Units.continuous_coe_inv
  have he : {x : (Ad k)ˣ | ∀ v : Pl k, ord v x = 0} =
      (fun x : (Ad k)ˣ => fin (x : Ad k)) ⁻¹' {f | ∀ v, f v ∈ v.adicCompletionIntegers k} ∩
      (fun x : (Ad k)ˣ => fin ((x⁻¹ : (Ad k)ˣ) : Ad k)) ⁻¹' {f | ∀ v, f v ∈ v.adicCompletionIntegers k} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, ord_eq_zero_iff, forall_and]
  rw [he]
  exact (hU.preimage hc1).inter (hU.preimage hc2)

theorem ord_alg (γ : 𝓞 k) (x : (Ad k)ˣ) (hγ : γ ≠ 0) (hx : (x : Ad k) = algebraMap k (Ad k) γ) (v : Pl k) :
    ord v x = multiplicity v.asIdeal (Ideal.span {γ}) := by
  rw [ord, hx, localComponent_algebraMap, HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
  rw [show ((γ : k)) = algebraMap (𝓞 k) k γ from rfl, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity v hγ, WithZero.log_exp]
  ring

theorem order_det_eq_zero_of_mem_maximalCompact (v : Pl k) (h : GL (Fin 1) (v.adicCompletion k)) (hh : h ∈ KO v 1) (w : Pl k) :
    ord w (Matrix.GeneralLinearGroup.det (finitePlaceEmbedding v h : G k 1)) = 0 := by
  by_cases hw : w = v
  · subst hw
    obtain ⟨g, rfl⟩ := hh
    rw [ord, cp_det_jFin_self, Matrix.GeneralLinearGroup.map_apply]
    have hu : IsUnit ((g : Matrix (Fin 1) (Fin 1) (w.adicCompletionIntegers k)) 0 0) := by
      have := (Matrix.GeneralLinearGroup.det g).isUnit
      rwa [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_unique] at this
    have h1 := HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mp hu
    simp only [ValuationSubring.coe_subtype] at *
    rw [h1]
    simp
  · rw [ord, cp_det_jFin_of_ne v w h hw]
    simp

theorem ord_unif (v : Pl k) (ϖ : (v.adicCompletion k)ˣ) (hϖ : Unif v ϖ) (w : Pl k) :
    ord w (Matrix.GeneralLinearGroup.det (finitePlaceEmbedding v (blockScalarDiagonal 1 ϖ) : G k 1)) = if w = v then 1 else 0 := by
  by_cases hw : w = v
  · subst hw
    rw [ord, cp_det_jFin_self, if_pos rfl]
    have h1 : ((blockScalarDiagonal 1 ϖ : GL (Fin 1) (w.adicCompletion k)) : Matrix (Fin 1) (Fin 1) (w.adicCompletion k)) 0 0 =
        (ϖ : w.adicCompletion k) := by
      simp [blockScalarDiagonal]
    rw [h1, hϖ, WithZero.log_exp]
    rfl
  · rw [ord, cp_det_jFin_of_ne v w _ hw, if_neg hw]
    simp

theorem main : GeneralLinearForms.TwistsAndConjugates.UniformiserAndDetCompatibility → GeneralLinearForms.IsobaricUniqueness.St_ord := by
  intro _ k _ _
  exact ⟨ord, fun v x y => ord_mul v x y, ord_finite, ord_open, fun γ x hγ hx v => ord_alg γ x hγ hx v,
    fun v h hh w => order_det_eq_zero_of_mem_maximalCompact v h hh w, fun v ϖ hϖ w => ord_unif v ϖ hϖ w⟩

end GeneralLinearForms.Proofs₂.IsobaricIdeleOrder
