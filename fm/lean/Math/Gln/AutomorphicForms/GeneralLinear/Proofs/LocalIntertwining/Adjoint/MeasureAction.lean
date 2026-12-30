import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalIntertwining.Adjoint.SmoothMean

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalIntertwiningAdjoint
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.LocalIntertwining GeneralLinearForms.ClassAdmissibility

section gen
variable {H : Type} [Group H]

theorem act_add (μ ν : H →₀ ℂ) (φ : H → ℂ) : act (μ + ν) φ = act μ φ + act ν φ := by
  funext g
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)

theorem act_smul (c : ℂ) (μ : H →₀ ℂ) (φ : H → ℂ) : act (c • μ) φ = c • act μ φ := by
  funext g
  show (c • μ).sum _ = c * μ.sum _
  rw [Finsupp.sum_smul_index (fun _ => by simp), Finsupp.mul_sum]
  exact Finsupp.sum_congr fun _ _ => by simp [mul_assoc]

def measureActionLinear (φ : H → ℂ) : (H →₀ ℂ) →ₗ[ℂ] (H → ℂ) where
  toFun μ := act μ φ
  map_add' μ ν := act_add μ ν φ
  map_smul' c μ := act_smul c μ φ

@[simp] theorem measureActionLinear_apply (φ : H → ℂ) (μ : H →₀ ℂ) : measureActionLinear φ μ = act μ φ := rfl

theorem act_single (y : H) (c : ℂ) (φ : H → ℂ) : act (Finsupp.single y c) φ = fun g => c * φ (g * y) := by
  funext g
  exact Finsupp.sum_single_index (by simp)

theorem act_zero (φ : H → ℂ) : act 0 φ = 0 := (measureActionLinear φ).map_zero

def tr (x : H) (μ : H →₀ ℂ) : H →₀ ℂ := μ.mapDomain (x * ·)

theorem sum_tr (x : H) (μ : H →₀ ℂ) (f : H → ℂ) : (tr x μ).sum (fun y c => c * f y) = μ.sum fun y c => c * f (x * y) :=
  Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)

theorem act_tr (x : H) (μ : H →₀ ℂ) (φ : H → ℂ) : act (tr x μ) φ = fun g => act μ φ (g * x) := by
  funext g
  show (tr x μ).sum (fun y c => c * φ (g * y)) = μ.sum fun y c => c * φ (g * x * y)
  rw [sum_tr x μ fun y => φ (g * y)]
  simp only [mul_assoc]

def cv (μ ν : H →₀ ℂ) : H →₀ ℂ := μ.sum fun y c => c • tr y ν

theorem act_convolution₃ (μ ν : H →₀ ℂ) (φ : H → ℂ) : act (cv μ ν) φ = act μ (act ν φ) := by
  rw [← measureActionLinear_apply, cv, map_finsuppSum]
  funext g
  rw [Finsupp.sum_apply']
  refine Finsupp.sum_congr fun y _ => ?_
  rw [map_smul, measureActionLinear_apply, act_tr]
  rfl

theorem map_tr {H' : Type} [Group H'] (j : H →* H') (x : H) (μ : H →₀ ℂ) : (tr x μ).mapDomain j = tr (j x) (μ.mapDomain j) := by
  unfold tr
  rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  congr 1
  funext y
  simp

theorem mapDomain_convolution {H' : Type} [Group H'] (j : H →* H') (μ ν : H →₀ ℂ) : (cv μ ν).mapDomain j = cv (μ.mapDomain j) (ν.mapDomain j) := by
  unfold cv
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by rw [add_smul])]
  rw [← Finsupp.mapDomain.addMonoidHom_apply, map_finsuppSum]
  refine Finsupp.sum_congr fun y _ => ?_
  rw [Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_smul, map_tr]

theorem ad_add (μ ν : H →₀ ℂ) : ad (μ + ν) = ad μ + ad ν := by
  unfold ClassAdmissibility.ad
  rw [Finsupp.mapDomain_add, Finsupp.mapRange_add (by simp)]

theorem ad_single (x : H) (c : ℂ) : ad (Finsupp.single x c) = Finsupp.single x⁻¹ (conj c) := by
  unfold ClassAdmissibility.ad
  rw [Finsupp.mapDomain_single, Finsupp.mapRange_single]

theorem ad_zero : ad (0 : H →₀ ℂ) = 0 := by
  unfold ClassAdmissibility.ad
  rw [Finsupp.mapDomain_zero, Finsupp.mapRange_zero]

theorem ad_ad (μ : H →₀ ℂ) : ad (ad μ) = μ := by
  induction μ using Finsupp.induction_linear with
  | zero => rw [ad_zero, ad_zero]
  | add a b ha hb => rw [ad_add, ad_add, ha, hb]
  | single x c => rw [ad_single, ad_single, inv_inv, Complex.conj_conj]

theorem map_ad {H' : Type} [Group H'] (j : H →* H') (μ : H →₀ ℂ) : (ad μ).mapDomain j = ad (μ.mapDomain j) := by
  induction μ using Finsupp.induction_linear with
  | zero => simp [ad_zero]
  | add a b ha hb => rw [ad_add, Finsupp.mapDomain_add, Finsupp.mapDomain_add, ad_add, ha, hb]
  | single x c => rw [ad_single, Finsupp.mapDomain_single, Finsupp.mapDomain_single, ad_single, map_inv]

end gen

end GeneralLinearForms.Proofs₂.LocalIntertwiningAdjoint
