import Gln.GaussianModel.AbcAndZeta.Foundations.RankModule.Dimension
import Gln.ForMathlib.ValuedLattice.RealFiltration.Map

open ValuedModule CatZeroCone
open scoped ENNReal NNReal RealInnerProductSpace

variable {R : Type} [CommRing R] {M N : RankModule R} {ι : Type} [Fintype ι]

namespace RankModule

variable (M) in
abbrev Filtration : Type 1 := RealFiltration (M.Sub Unit)

namespace Filtration

open MeasureTheory MetricLattice RealFiltration

section Pi

variable {J κ : Type} [Fintype J] [Fintype κ] (e : (Σ _ : J, κ) ≃ ι)
  (y y' : J → RealFiltration (M.Sub κ))

noncomputable def pi : RealFiltration (M.Sub ι) :=
  ofValEqSum y (fun a => Sub.pi e fun j => (y j).step a)
    (fun _ _ le => Sub.pi_mono fun j => (y j).antitone_step le)
    (fun _ => dim_pi ..) (by simp [← Fintype.card_congr e])

theorem step_pi (a : ℝ) : (pi e y).step a = Sub.pi e fun j => (y j).step a := rfl

theorem lovasz_pi {χ : M.Sub ι → ℝ} {χ' : J → M.Sub κ → ℝ}
    (additive : ∀ S, χ (Sub.pi e S) = ∑ j, χ' j (S j))
    (integrable : ∀ j, Integrable (layerCakeIntegrand (χ' j) (y j).step)) :
    lovasz χ (pi e y) = ∑ j, lovasz (χ' j) (y j) := by
  simp only [lovasz, ← integral_finsetSum _ fun j _ => integrable j]
  congr with a
  by_cases le : a ≤ 0 <;> simp [layerCakeIntegrand, le, step_pi, ← additive]

theorem mean_pi : (pi e y).mean = ∑ j, (y j).mean :=
  lovasz_pi e y (dim_pi e) fun j => (y j).integrable_layerCakeIntegrand_val

theorem inner_pi : ⟪pi e y, pi e y'⟫ = ∑ j, ⟪y j, y' j⟫ := by
  have indicators (S : J → M.Sub κ) :
      ⟪indicator (Sub.pi e S), pi e y'⟫ = ∑ j, ⟪indicator (S j), y' j⟫ := by
    simp only [inner_indicator_eq_lovasz_val_inf]
    exact lovasz_pi e y' (by simp [val_eq_dim, Sub.pi_inf_pi, dim_pi])
      fun j => (y' j).integrable_layerCakeIntegrand_val_inf (S j)
  simp only [inner_eq_lovasz (pi e y), inner_eq_lovasz (y _)]
  exact lovasz_pi e y indicators fun j => integrable_layerCakeIntegrand_inner_indicator ..

theorem pi_coneAdd : pi e (fun j => y j ∔ y' j) = pi e y ∔ pi e y' :=
  eq_coneAdd_of_step_mem_uIcc fun _ _ =>
    ⟨Sub.pi_inf_pi.trans_le (Sub.pi_mono fun _ => step_inf_step_le_step_coneAdd ..),
      (Sub.pi_mono fun _ => step_coneAdd_le_sup ..).trans_eq Sub.pi_sup_pi.symm⟩

end Pi

noncomputable abbrev box (y : ι → M.Filtration) : RealFiltration (M.Sub ι) := pi (.sigmaPUnit ι) y

noncomputable def pow (x : M.Filtration) (ι : Type) [Fintype ι] : RealFiltration (M.Sub ι) :=
  box fun _ => x

theorem pow_eq_box (x : M.Filtration) : x.pow ι = box fun _ => x := rfl

theorem smul_box (t : NNReal) (y : ι → M.Filtration) : t • box y = box (t • y ·) := by
  ext1 a
  obtain rfl | ne := eq_or_ne t 0
  · by_cases le : a ≤ 0 <;> simp [RealFiltration.zero_smul, step_pi, step_zero, le]
  · simp only [step_pi, step_smul ne]

end Filtration

end RankModule

namespace ValuedModule.Reduction

variable {O S : Type} [CommRing O] [CommRing S] [Algebra O R] {σ : O →+* S} {N : RankModule S}
  (r : M.Reduction σ N) (x : M.Filtration)

noncomputable def toMetricLatticeHom (ι : Type) [Fintype ι] :
    MetricLatticeHom (M.Sub ι) (N.Sub ι) :=
  ⟨⟨_, r.isLax.monotone⟩, r.dim_app, r.app_top⟩

noncomputable def mapFiltration : N.Filtration := x.map (r.toMetricLatticeHom Unit)

theorem step_mapFiltration (c : ℝ) : (r.mapFiltration x).step c = r.app (x.step c) := rfl

@[simp] theorem mapFiltration_zero : r.mapFiltration 0 = 0 := RealFiltration.map_zero _

theorem mapFiltration_smul (t : ℝ≥0) : r.mapFiltration (t • x) = t • r.mapFiltration x :=
  RealFiltration.map_smul _ t x

theorem norm_mapFiltration : ‖r.mapFiltration x‖ = ‖x‖ := RealFiltration.norm_map _ x

theorem mean_mapFiltration : (r.mapFiltration x).mean = x.mean := RealFiltration.mean_map _ x

theorem map_pow : (x.pow ι).map (r.toMetricLatticeHom ι) = (r.mapFiltration x).pow ι :=
  RealFiltration.ext fun a => r.app_pow (x.step a)

theorem mapFiltration_action {G : Type} [Monoid G] {a : M.Action G} {b : N.Action G}
    (h : r.IsEquivariant a b) (g : G) (x : M.Filtration) :
    r.mapFiltration ((a g).mapFiltration x) = (b g).mapFiltration (r.mapFiltration x) :=
  RealFiltration.ext fun c => h g (x.step c)

end ValuedModule.Reduction

namespace ValuedModule.Hom

variable (φ : M.Hom N) (x y : M.Filtration)

theorem isometry_mapFiltration : Isometry φ.mapFiltration := RealFiltration.isometry_map _ φ.app_inf

theorem mapFiltration_coneAdd : φ.mapFiltration (x ∔ y) = φ.mapFiltration x ∔ φ.mapFiltration y :=
  RealFiltration.map_coneAdd _ x y φ.app_inf

theorem inner_mapFiltration : ⟪φ.mapFiltration x, φ.mapFiltration y⟫ = ⟪x, y⟫ :=
  RealFiltration.inner_map _ x y φ.app_inf

end ValuedModule.Hom
