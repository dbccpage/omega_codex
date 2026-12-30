import Gln.AutomorphicForms.GeneralLinear.KernelsHeckeCharacters.LocalCharacterExtension

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnitLogarithmExtension
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.KernelsHeckeCharacters

theorem ext_lin {V : Type} [AddCommGroup V] [Module ℝ V] {s : ℕ} (f : Fin s → V) (h : LinearIndependent ℝ f)
    (θ : Fin s → ℝ) : ∃ L : V →ₗ[ℝ] ℝ, ∀ j, L (f j) = θ j := by
  obtain ⟨L, hL⟩ := LinearMap.exists_extend ((Module.Basis.span h).constr ℝ θ)
  refine ⟨L, fun j => ?_⟩
  have h1 : L (f j) = (L.comp (Submodule.span ℝ (Set.range f)).subtype) (Module.Basis.span h j) := by
    simp [Module.Basis.span_apply]
  rw [h1, hL, Module.Basis.constr_basis]

theorem circ (z : ℂˣ) (N : ℕ) (hN : 0 < N) (h : z ^ N = 1) : ∃ t : ℝ, (z : ℂ) * exp (I * t) = 1 := by
  have hz : ‖(z : ℂ)‖ = 1 := by
    have : (z : ℂ) ^ N = 1 := by rw [← Units.val_pow_eq_pow_val, h]; rfl
    exact Complex.norm_eq_one_of_pow_eq_one this hN.ne'
  refine ⟨-arg (z : ℂ), ?_⟩
  have h2 := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
  rw [hz] at h2
  have h3 : exp (I * ((-arg (z : ℂ) : ℝ) : ℂ)) = (exp (arg (z : ℂ) * I))⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; push_cast; ring
  rw [h3]
  have h4 : exp (arg (z : ℂ) * I) = z := by simpa using h2
  rw [h4]; exact mul_inv_cancel₀ z.ne_zero

theorem logAbsInfinitePlaces_prod {k : Type} [Field k] [NumberField k] {s : ℕ} (e : Fin s → k) (he : ∀ j, e j ≠ 0) (n : Fin s → ℤ) :
    logAbsInfinitePlaces (∏ j, e j ^ n j) = ∑ j, (n j : ℝ) • logAbsInfinitePlaces (e j) := by
  funext w
  simp only [logAbsInfinitePlaces, map_prod, map_zpow₀, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Real.log_prod (fun j _ => zpow_ne_zero _ ((map_ne_zero w).2 (he j)))]
  exact Finset.sum_congr rfl fun j _ => Real.log_zpow _ _

theorem main : PlacesSeparatingRootsOfUnity → CongruenceUnitsGenerators → ArchimedeanCharacterCancelsOnUnits := by
  intro hmu het k _ _ v ξ N hN hξ
  obtain ⟨T, hvT, hT⟩ := hmu k v
  obtain ⟨s, e, he, hli, hgen⟩ := het k T hT
  have he0 : ∀ j, e j ≠ 0 := fun j => (he j).1.1
  let E : Fin s → (v.adicCompletion k)ˣ := fun j =>
    Units.mk0 (algebraMap k (v.adicCompletion k) (e j)) ((map_ne_zero _).2 (he0 j))
  have hc : ∀ j, ∃ t : ℝ, ((ξ (E j) : ℂˣ) : ℂ) * exp (I * t) = 1 := fun j =>
    circ _ N hN (by have := DFunLike.congr_fun hξ (E j); simpa using this)
  choose θ hθ using hc
  obtain ⟨L, hL⟩ := ext_lin _ hli θ
  refine ⟨T, L, hvT, fun x y hy hx hxT => ?_⟩
  obtain ⟨n, rfl⟩ := hgen x hx hxT
  have hyE : y = ∏ j, E j ^ n j := by
    apply Units.ext
    rw [hy, map_prod, Units.coe_prod]
    exact Finset.prod_congr rfl fun j _ => by rw [map_zpow₀, Units.val_zpow_eq_zpow_val]; rfl
  rw [logAbsInfinitePlaces_prod e he0, map_sum, hyE, map_prod, Units.coe_prod]
  have h5 : exp (I * ((∑ j, L ((n j : ℝ) • logAbsInfinitePlaces (e j)) : ℝ) : ℂ)) = ∏ j, exp (I * θ j) ^ n j := by
    rw [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_smul, hL, ← Complex.exp_int_mul]; congr 1; simp; ring
  rw [h5, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun j _ => ?_
  rw [map_zpow, Units.val_zpow_eq_zpow_val, ← mul_zpow, hθ, one_zpow]

end GeneralLinearForms.Proofs₂.UnitLogarithmExtension
