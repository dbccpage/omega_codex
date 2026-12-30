import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.HaarModulus.LocalNorms

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal NNReal Topology Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdelicHaarModulus
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k]

def dc (a : (Ad k)ˣ) : ℝ≥0 := distribHaarChar (Ad k) a

theorem red [(muA k).IsAddHaarMeasure] (a : (Ad k)ˣ) (h : (dc a : ℝ) = Real.exp (ln a)) :
    (muA k).map (a.val * ·) = ENNReal.ofReal (Real.exp (-ln a)) • muA k := by
  ext s hs
  rw [Measure.map_apply (by fun_prop : Continuous fun x : Ad k => a.val * x).measurable hs, Measure.smul_apply, smul_eq_mul]
  have e : (a.val * ·) ⁻¹' s = a⁻¹ • s := by
    ext x; rw [Set.mem_inv_smul_set_iff]; rfl
  rw [e, ← distribHaarChar_mul, map_inv]
  congr 1
  rw [Real.exp_neg, ← h, ← NNReal.coe_inv, ENNReal.ofReal_coe_nnreal]
  rfl

abbrev Gam (k : Type) [Field k] [NumberField k] : AddSubgroup (Ad k) := (algebraMap k (Ad k)).toAddMonoidHom.range

instance : Countable (Gam k) :=
  haveI : Countable k := (Module.finBasis ℚ k).equivFun.toEquiv.injective.countable
  (Set.countable_range (algebraMap k (Ad k))).to_subtype

theorem isAddFundamentalDomain_of_existsUnique₂ (μ : Measure (Ad k)) (D : Set (Ad k)) (hm : MeasurableSet D) (h : ∀ x : Ad k, ∃! ξ : k, algebraMap k _ ξ + x ∈ D) :
    IsAddFundamentalDomain (Gam k) D μ := by
  refine IsAddFundamentalDomain.mk' hm.nullMeasurableSet fun x => ?_
  obtain ⟨ξ, h1, h2⟩ := h x
  refine ⟨⟨algebraMap k _ ξ, ξ, rfl⟩, h1, ?_⟩
  rintro ⟨_, ξ', rfl⟩ h3
  have := h2 ξ' h3
  subst this; rfl

abbrev io : kˣ →* (Ad k)ˣ := Units.map (algebraMap k (Ad k)).toMonoidHom

theorem haarModulus_principalIdele [(muA k).IsAddHaarMeasure] (hD : muA k (D0 k) = 1) (hm : MeasurableSet (D0 k))
    (h : ∀ x : Ad k, ∃! ξ : k, algebraMap k _ ξ + x ∈ D0 k) (c : kˣ) : dc (io c) = 1 := by
  have f1 := isAddFundamentalDomain_of_existsUnique₂ (muA k) _ hm h
  have f2 : IsAddFundamentalDomain (Gam k) (io c • D0 k) (muA k) := by
    refine isAddFundamentalDomain_of_existsUnique₂ (muA k) _ (hm.const_smul _) fun x => ?_
    obtain ⟨ξ, h1, h2⟩ := h ((io c)⁻¹ • x)
    have key : ∀ ζ : k, algebraMap k (Ad k) ζ + x ∈ io c • D0 k ↔ algebraMap k (Ad k) (c⁻¹.val * ζ) + (io c)⁻¹ • x ∈ D0 k := by
      intro ζ
      rw [Set.mem_smul_set_iff_inv_smul_mem, smul_add]
      have : (io c)⁻¹ • algebraMap k (Ad k) ζ = algebraMap k (Ad k) (c⁻¹.val * ζ) := by
        rw [map_mul, ← map_inv]; rfl
      rw [this]
    refine ⟨c.val * ξ, (key _).2 (by simpa using h1), fun ζ hζ => ?_⟩
    have := h2 _ ((key ζ).1 hζ)
    rw [← this]; simp
  refine distribHaarChar_eq_of_measure_smul_eq_mul (μ := muA k) (s := D0 k) (by rw [hD]; exact one_ne_zero)
    (by rw [hD]; exact ENNReal.one_ne_top) ?_
  rw [f2.measure_eq f1]; simp

end GeneralLinearForms.Proofs₂.AdelicHaarModulus
