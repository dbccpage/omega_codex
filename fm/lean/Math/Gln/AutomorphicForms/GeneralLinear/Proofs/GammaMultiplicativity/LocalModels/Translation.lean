import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.IdeleClassTwists
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.TestFunctionTransforms
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.Admissibility.TranslateFactorisation
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.TestFunctions.CongruenceAwayFromPlace

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

namespace GeneralLinearForms.Proofs₂.GammaLocalModels
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.RecurrencesAndSeparation
open GeneralLinearForms.Proofs₂.CuspFormAdmissibility₂ (cj sat_tr split lev_tr)

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem act_map {H H' : Type} [Group H] (m : H' →₀ ℂ) (f : H' → H) (φ : H → ℂ) (g : H) :
    act (m.mapDomain f) φ g = m.sum fun x c => c * φ (g * f x) := by
  unfold act
  exact Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

theorem eventually_norm_localComponent_eq_one (B : AdeleComponentProperties k) (M : (Ad k)ˣ) : ∀ᶠ u in cofinite, ‖pv u M.val‖ = 1 := by
  filter_upwards [B.ae M.val, B.ae M⁻¹.val] with u h1 h2
  have h : ‖pv u M.val‖ * ‖pv u M⁻¹.val‖ = 1 := by
    rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
  nlinarith [norm_nonneg (pv u M.val), norm_nonneg (pv u M⁻¹.val)]

theorem localComponent_rat_dc_mem_KO (hc : St_cmp) (hm : St_mat) (u : Pl k) (c : kˣ) (h : ‖pv u (algebraMap k (Ad k) c.val)‖ = 1) :
    gv u (rat (dc n c)) ∈ KO u n := by
  have e1 := (((hm k n).map _ (algebraMap k (Ad k))).2.2.1 fun i : Fin n => c ^ (n - 1 - i.val))
  have e2 := fun t => (((hm (Ad k) n).map _ (pv u)).2.2.1 t)
  have : gv u (rat (dc n c)) = _ := (congrArg (GeneralLinearGroup.map (pv u)) e1).trans (e2 _)
  rw [this]
  refine GeneralLinearForms.Proofs₂.TorusLaurentExpansion.diagonal_mem_maximalCompact hc u _ fun j => ?_
  simp only [map_pow, Units.val_pow_eq_pow_val, norm_pow]
  have : ‖((Units.map (pv u).toMonoidHom (Units.map (algebraMap k (Ad k)).toMonoidHom c)) : u.adicCompletion k)‖ = 1 := h
  rw [this, one_pow]

theorem localModel_translate (C : AdelicGLComponentProperties k n) (hk : GeneralLinearForms.LocalZetaFunction.CongruenceSubgroupConjugate) (v : Pl k) χ (φ : G k n → ℂ) F (y : G k n) (h : IsInducedModelOf v χ φ F) :
    IsInducedModelOf v χ (fun g => φ (g * y)) (fun x => F (x * gv v y)) := by
  obtain ⟨h1, ⟨t, ht, h2⟩, h3⟩ := h
  refine ⟨fun a s g ha => ?_, ?_, fun m hm => ?_⟩
  · show F (a * dg s * g * gv v y) = _ * F (g * gv v y)
    rw [mul_assoc]; exact h1 a s _ ha
  · obtain ⟨t', a1, -, a3⟩ := hk k v n t (gv v y)⁻¹ ht
    refine ⟨t', a1, fun κ hκ g => ?_⟩
    show F (g * κ * gv v y) = F (g * gv v y)
    have := h2 _ (a3 κ hκ) (g * gv v y)
    rw [← this]
    congr 1
    simp only [MonoidHom.id_apply]
    group
  · set f : GL (Fin n) (v.adicCompletion k) → GL (Fin n) (v.adicCompletion k) := fun x => (gv v y)⁻¹ * x * gv v y
    have z : act (m.mapDomain f) F = 0 := by
      funext g
      have := congrFun hm (g * (gv v y)⁻¹)
      rw [act_map]
      unfold act at this
      refine Eq.trans ?_ this
      refine Finsupp.sum_congr fun x _ => ?_
      show _ * F _ = _ * F _
      congr 2
      simp only [f]; group
    have := h3 _ z
    funext g
    have e := congrFun this (g * y)
    unfold aJ at e ⊢
    rw [← Finsupp.mapDomain_comp, act_map] at e
    rw [act_map]
    refine Eq.trans ?_ e
    refine Finsupp.sum_congr fun x _ => ?_
    show _ * φ (g * finitePlaceEmbedding v x * y) = _ * φ (g * y * finitePlaceEmbedding v (f x))
    rw [mul_assoc g, cj C, ← mul_assoc g]

end GeneralLinearForms.Proofs₂.GammaLocalModels
