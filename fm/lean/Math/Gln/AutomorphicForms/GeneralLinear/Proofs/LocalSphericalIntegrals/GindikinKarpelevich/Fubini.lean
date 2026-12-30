import Gln.AutomorphicForms.GeneralLinear.LocalSphericalIntegrals.Statement
import Gln.AutomorphicForms.GeneralLinear.TwistsAndConjugates.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology symmDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.GindikinKarpelevichZonalFunction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.SpinorGroup GeneralLinearForms.LocalSphericalIntegrals

theorem fubini_integral_integral_eq_of_measurePreserving {X U : Type} [MeasurableSpace X] [MeasurableSpace U] (μ : Measure X) [SFinite μ] (ν : Measure U) [IsProbabilityMeasure ν]
    (f : X → U → ℂ) (H : X → ℂ) (hH : Integrable H μ) (hm : AEStronglyMeasurable (Function.uncurry f) (μ.prod ν)) (L : U → X → X)
    (hL : ∀ u, MeasurePreserving (L u) μ μ) (hE : ∀ u, MeasurableEmbedding (L u)) (hf : ∀ x u, f x u = H (L u x)) :
    Integrable (fun x => ∫ u, f x u ∂ν) μ ∧ ∫ x, ∫ u, f x u ∂ν ∂μ = ∫ x, H x ∂μ := by
  have hi : Integrable (Function.uncurry f) (μ.prod ν) := by
    rw [integrable_prod_iff' hm]
    constructor
    · refine Filter.Eventually.of_forall fun u => ?_
      have : (fun x => Function.uncurry f (x, u)) = H ∘ L u := by funext x; exact hf x u
      rw [this]
      exact ((hL u).integrable_comp_emb (hE u)).2 hH
    · have : (fun u => ∫ x, ‖Function.uncurry f (x, u)‖ ∂μ) = fun _ => ∫ x, ‖H x‖ ∂μ := by
        funext u
        rw [← (hL u).integral_comp (hE u) fun x => ‖H x‖]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        show ‖f x u‖ = ‖H (L u x)‖
        rw [hf]
      rw [this]
      exact integrable_const _
  refine ⟨hi.integral_prod_left, ?_⟩
  rw [integral_integral_swap hi]
  have : (fun u => ∫ x, f x u ∂μ) = fun _ => ∫ x, H x ∂μ := by
    funext u
    rw [← (hL u).integral_comp (hE u) H]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => hf x u)
  rw [this]
  simp

theorem number (a : Multiset ℂ) (n : ℕ) (h : a.card = n) : ∃ z : Fin n → ℂ, a = Finset.univ.val.map z := by
  obtain ⟨l, rfl⟩ := Quot.exists_rep a
  have hl : l.length = n := h
  subst hl
  refine ⟨l.get, ?_⟩
  rw [Fin.univ_val_map, List.ofFn_get]
  rfl

section
variable {R : Type} [CommRing R] {n : ℕ}
theorem transposeInverse_transposeInverse₂ (g : GL (Fin n) R) : transposeInverse₃ (transposeInverse₃ g) = g := Units.ext (by simp [transposeInverse₃])
theorem uni_one : Uni (1 : GL (Fin n) R) := fun a b _ => by simp [Matrix.one_apply]
theorem diagonal_const_one₃ : dg (fun _ : Fin n => (1 : Rˣ)) = 1 := Units.ext (by simp [dg])
end

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem order_one_eq_zero₂ : od (1 : kv v) = 0 := by simp [od]

theorem order_det_of_mem_integralGL (u : GL (Fin n) (kv v)) (hu : u ∈ KO v n) : od (GeneralLinearGroup.det u).val = 0 := by
  obtain ⟨u0, rfl⟩ := hu
  have e : (GeneralLinearGroup.det (GeneralLinearGroup.map (v.adicCompletionIntegers k).subtype u0)).val =
      ((GeneralLinearGroup.det u0).val : kv v) := by
    rw [GeneralLinearGroup.map_det]; rfl
  rw [e]
  set x := GeneralLinearGroup.det u0
  have h1 : Valued.v (x.val : kv v) ≤ 1 := x.val.2
  have h2 : Valued.v ((x⁻¹).val : kv v) ≤ 1 := (x⁻¹).val.2
  have h3 : Valued.v (x.val : kv v) * Valued.v ((x⁻¹).val : kv v) = 1 := by
    rw [← map_mul, ← Subring.coe_mul, Units.mul_inv]; simp
  have h4 : Valued.v (x.val : kv v) = 1 := by
    refine le_antisymm h1 ?_
    calc (1 : _) = Valued.v (x.val : kv v) * Valued.v ((x⁻¹).val : kv v) := h3.symm
      _ ≤ Valued.v (x.val : kv v) * 1 := by gcongr
      _ = _ := mul_one _
  simp [od, h4]

theorem transposeInverse_mem_integralGL₂ (hc : AdelicAnalysis.St_cmp) (u : GL (Fin n) (kv v)) (hu : u ∈ KO v n) : transposeInverse₃ u ∈ KO v n := by
  rw [(hc k n).ko] at hu ⊢
  exact fun a b => ⟨(hu b a).2, (hu b a).1⟩

theorem qs_add_rh_eq_mul_sqrt_zpow (hq : NumberFieldPlaces.St_q1) (d : Bool) (s ε : ℂ) (hε : ε ≠ 0) :
    qs v (s + rh d n) = qs v s / ε * ε * (√(q v) : ℂ) ^ (1 - (n : ℤ) - d.toNat) := by
  have q0 : (0 : ℝ) < q v := by linarith [(hq k).1 v]
  have qc : (q v : ℂ) ≠ 0 := by exact_mod_cast q0.ne'
  rw [div_mul_cancel₀ _ hε]
  unfold qs
  have e1 : (√(q v) : ℂ) = (q v : ℂ) ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow q0.le]; norm_num
  rw [e1, ← Complex.cpow_int_mul, neg_add, Complex.cpow_add _ _ qc]
  congr 2
  unfold rh
  push_cast
  ring

end GeneralLinearForms.Proofs₂.GindikinKarpelevichZonalFunction
