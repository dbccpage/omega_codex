import Gln.GaussianModel.AbcAndZeta.Foundations.Sections.Parabolic

open Filter Topology RankModule ValuedModule MetricLattice CatZeroCone EuclideanCone RealFiltration
open scoped NNReal RealInnerProductSpace

namespace ParabolicBundle

section Ring

variable {A : Type} [CommRing A] {M : RankModule A} (s : OnePoint A) (e : ℕ) (z z' : M.Filtration)

noncomputable def expansionHom : MetricLatticeHom (M.Sub (Fin e)) (M.Sub (Fin e)) where
  toFun U := U.comap (jetMatrix s e e)
  monotone' _ _ := Sub.comap_mono _
  val_map := dim_comap_of_isUnit (isUnit_jetMatrix s e)
  map_top := Sub.comap_top _

noncomputable def jetFiltration : RealFiltration (M.Sub (Fin e)) :=
  (Filtration.box fun j : Fin e => z.translate j).map (expansionHom s e)

theorem step_jetFiltration (a : ℝ) : (jetFiltration s e z).step a =
    (Sub.box fun j : Fin e => z.step (a - j)).comap (jetMatrix s e e) := rfl

theorem mean_jetFiltration : (jetFiltration s e z).mean = e * z.mean + ∑ j : Fin e, (j : ℝ) := by
  simp [jetFiltration, mean_map, Filtration.mean_pi, mean_translate, Finset.sum_add_distrib]

theorem map_expansionHom_pow : (z.pow (Fin e)).map (expansionHom s e) = z.pow (Fin e) :=
  (eq_of_le_of_mean_le (fun _ => Sub.map_le_iff_le_comap.1 (Sub.map_pow_le ..))
    (mean_map ..).le).symm

theorem inner_pow_jetFiltration :
    ⟪z.pow (Fin e), jetFiltration s e z'⟫ = e * ⟪z, z'⟫ + ∑ j : Fin e, j * z.mean := by
  rw [← map_expansionHom_pow s, jetFiltration, inner_map _ _ _ (Sub.comap_inf _)]
  simp [Filtration.pow_eq_box, Filtration.inner_pi, inner_translate, Finset.sum_add_distrib]

theorem jetFiltration_coneAdd :
    jetFiltration s e (z ∔ z') = jetFiltration s e z ∔ z'.pow (Fin e) := by
  have term (j : ℝ) : (z ∔ z').translate j = z.translate j ∔ z' := by
    simpa only [RealFiltration.translate_zero, add_zero]
      using (translate_coneAdd_translate z z' j 0).symm
  calc jetFiltration s e (z ∔ z')
    _ = ((Filtration.box fun j : Fin e => z.translate j) ∔ z'.pow _).map (expansionHom s e) := by
        simp only [jetFiltration, term, Filtration.pi_coneAdd, Filtration.pow_eq_box]
    _ = _ := by rw [map_coneAdd _ _ _ (Sub.comap_inf _), map_expansionHom_pow, jetFiltration]

end Ring

variable {K : Type} [Field K] {M : RankModule K} {s : OnePoint K} {z : M.Filtration} {e : ℕ}
  {c : ∀ e, M.Sub (Fin e)}

theorem lovasz_dim_map_evalMatrix {R : ℕ} (hz : z.HasIntegerJumps R) (A : M.Sub (Fin e)) :
    letI v (U) := dim ((A ⊓ U).map (evalMatrix s e))
    lovasz v (jetFiltration s e z) =
      ∑ j ∈ .range (2 * R), v (parabolicSectionsAt s z (R - j) e) - R * v ⊤ := by
  set J := jetFiltration s e z
  refine lovasz_eq_sum_of_apply_ceil (by simp [dim_bot]) (fun a => ?ceil) (fun a low => ?low)
    fun a high => ?high
  case ceil =>
    have integer : J.step ⌈a⌉ = J.step a := by simp [J, step_jetFiltration, ← hz.step_ceil (_ - _)]
    rw [integer]
  case low =>
    have top : J.step a = ⊤ := parabolicSectionsAt_eq_top_of_step_eq_top (hz.isBounded.top a low)
    rw [top]
  case high =>
    have vanish : (A ⊓ J.step a).map (evalMatrix s e) ≤ ⊥ := by
      grw [inf_le_right, ← hz.isBounded.bot a high]
      exact map_evalMatrix_parabolicSectionsAt_le_step
    rw [le_bot_iff.1 vanish, dim_bot]

variable (c) in
noncomputable def sectionValues (s : OnePoint K) : M.Sub Unit := ⨆ e, (c e).map (evalMatrix s e)

theorem tendsto_dim_map_inf [Infinite K] (generic : ∀ᶠ t in cofinite, IsSaturatedAt c t) (a : ℝ) :
    Tendsto (fun k => dim ((c (k + 1) ⊓ parabolicSectionsAt s z a _).map (evalMatrix s _))) atTop
      (𝓝 (dim (sectionValues (c ⊓ parabolicSectionsAt s z a) s))) :=
  let ⟨_, ht, ne⟩ := (generic.and (eventually_cofinite_ne s)).exists
  have grows := (ht.inf (isSaturatedAt_parabolicSectionsAt ne.symm)).monotone_map_evalMatrix ne.symm
  (continuous_val.tendsto _).comp ((tendsto_atTop_iSup grows).comp (tendsto_add_atTop_nat 1))

namespace IsSaturatedAt

variable (hc : IsSaturatedAt c s)
include hc

theorem dim_inf_parabolicSectionsAt_succ (a : ℝ) (e : ℕ) :
    dim (c (e + 1) ⊓ parabolicSectionsAt s z a _) = dim (c e ⊓ parabolicSectionsAt s z (a - 1) e) +
      dim ((c (e + 1) ⊓ parabolicSectionsAt s z a _).map (evalMatrix s _)) := by
  rw [dim_eq_dim_comap_add_dim_map_evalMatrix s, Sub.comap_inf, hc,
    comap_localParameter_parabolicSectionsAt]

theorem inner_jetFiltration (e : ℕ) :
    letI v (k U) := dim ((c (k + 1) ⊓ U).map (evalMatrix s _))
    ⟪indicator (c e), jetFiltration s e z⟫ =
      ∑ k ∈ .range e, (dim (c k) + lovasz (v k) (jetFiltration s (k + 1) z)) := by
  induction e with
  | zero => simp [Subsingleton.elim (c 0) ⊥, inner_indicator_bot]
  | succ e ih =>
    let v (U) := dim ((c (e + 1) ⊓ U).map (evalMatrix s _))
    let J := jetFiltration s (e + 1) z
    let J' := (jetFiltration s e z).translate 1
    have step (a) : val (c (e + 1) ⊓ J.step a) - val (c e ⊓ J'.step a) = v (J.step a) :=
      sub_eq_of_eq_add' (hc.dim_inf_parabolicSectionsAt_succ a e)
    have divided : ⟪indicator (c (e + 1)), J⟫ - ⟪indicator (c e), J'⟫ = lovasz v J := by
      simp only [inner_indicator_eq_lovasz_val_inf, lovasz, ← MeasureTheory.integral_sub,
        integrable_layerCakeIntegrand_val_inf]
      congr with a
      rw [layerCakeIntegrand, layerCakeIntegrand, sub_sub_sub_comm, step, layerCakeIntegrand]
      split_ifs <;> simp [v, hc.dim_map_evalMatrix, val_eq_dim, dim_bot]
    rw [Finset.sum_range_succ, ← ih, ← divided, inner_translate, mean_indicator, val_eq_dim]
    ring

theorem inner_jetFiltration_zero (e : ℕ) :
    ⟪indicator (c e), jetFiltration s e 0⟫ = ∑ k ∈ Finset.range e, dim (c k) := by
  simp [hc.inner_jetFiltration, lovasz_dim_map_evalMatrix .zero]

end IsSaturatedAt

end ParabolicBundle
