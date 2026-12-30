import Gln.GaussianModel.AbcAndZeta.Foundations.Filtration.LatticePairing
import Gln.GaussianModel.AbcAndZeta.Foundations.Sections.WeightedFlag
import Gln.GaussianModel.AbcAndZeta.Foundations.Sections.BundleFiltration

open Filter Topology RankModule ValuedModule MetricLattice CatZeroCone EuclideanCone RealFiltration
open scoped NNReal RealInnerProductSpace

namespace ParabolicBundle

open Subbundle BundleFiltration FiltrationPairing

variable {K : Type} [Field K] [Infinite K] {M : RankModule K} (s : OnePoint K) (z : M.Filtration)

section Tower

variable {O A : Type} [CommRing O] [CommRing A] [Algebra O K] {σ : O →+* A}
  {N : ℕ+ → RankModule A} (r : ∀ e, M.Reduction σ (N e)) (Θ : ∀ e, (N e).Filtration)
  (s : OnePoint A)

noncomputable def jetPairing : FiltrationPairing (Subbundle M) 1 :=
  .ofTower (fun e => reducedInterpolation (r e) e) fun e => (jetFiltration s e (Θ e)).rescale e

theorem rescale_jetFiltration_coneAdd {N : RankModule A} (r : M.Reduction σ N) (w) (e : ℕ+) :
    (jetFiltration s e w).rescale e ∔ (z.map (const M)).map (reducedInterpolation r e) =
      (jetFiltration s e (w ∔ r.mapFiltration z)).rescale e := by
  rw [map_const_map_reducedInterpolation, jetFiltration_coneAdd, rescale_coneAdd]

theorem tendsto_jetPairing_indicator {x : Subbundle M} {c : ∀ e, M.Sub (Fin e)} {δ : ℝ}
    (le : c ≤ x.sections) (deficit : Tendsto (fun e : ℕ => e * val x - dim (c e)) atTop (𝓝 δ)) :
    letI weight (e : ℕ+) (w) := ⟪indicator ((r e).toMetricLatticeHom _ (c e)), jetFiltration s e w⟫
    Tendsto (fun e : ℕ+ => (e : ℝ)⁻¹ * (weight e (Θ e ∔ (r e).mapFiltration z) - weight e (Θ e)))
      (hyperfilter ℕ+) (𝓝 ((jetPairing r Θ s).degreeChange (z.map (const M)) x)) := by
  obtain ⟨C, bound⟩ := deficit.bddAbove_range
  have inside (e) : c e ≤ x.interpolation e := (le e).trans (sections_le_interpolation e)
  let f (e : ℕ+) := (r e).toMetricLatticeHom (Fin e)
  have near (e : ℕ+) : e * dist (reducedInterpolation (r e) e x) (f e (c e)) ≤ C := calc
    _ = dist (f e (x.interpolation e)) (f e (c e)) := mul_div_cancel₀ _ (by simp)
    _ = e * val x - dim (c e) := by
        rw [dist_comm, dist_of_le ((f e).monotone' (inside e)), (f e).val_map, (f e).val_map,
          val_eq_dim, dim_interpolation, val_eq_dim]
    _ ≤ C := bound ⟨e, rfl⟩
  let y (e : ℕ+) := (indicator (f e (c e))).rescale e
  let Ξ (e : ℕ+) := (jetFiltration s e (Θ e)).rescale e
  have limit : Tendsto (fun e : ℕ+ =>
      ⟪y e, Ξ e ∔ (z.map (const M)).map (reducedInterpolation (r e) e)⟫ - ⟪y e, Ξ e⟫)
      (hyperfilter ℕ+) (𝓝 ((jetPairing r Θ s).degreeChange (z.map (const M)) x)) :=
    tendsto_degreeChange_ofTower _ _ near
  simpa only [y, Ξ, rescale_jetFiltration_coneAdd, inner_rescale, mul_sub] using limit

theorem jetPairing_const (η : M.Filtration) :
    (jetPairing r Θ s).pair (η.map (const M)) (z.map (const M)) =
      (ofTower (r · |>.toMetricLatticeHom Unit) Θ).pair η z := by
  refine tendsto_nhds_unique ((tendsto_ofTower ..).congr fun e => ?_) (tendsto_ofTower ..)
  rw [rescale_jetFiltration_coneAdd, map_const_map_reducedInterpolation]
  simp [inner_rescale, inner_pow_jetFiltration, ← mul_sub, Reduction.mapFiltration]

end Tower

noncomputable def localPairing : FiltrationPairing (Subbundle M) 1 :=
  jetPairing (fun _ => (Hom.id M.toValuedModule).toReduction) 0 s

noncomputable def BundleFiltration.localDegree (ξ : BundleFiltration M) : ℝ :=
  (localPairing s).pair ξ (z.map (Subbundle.const M))

theorem BundleFiltration.mul_localDegree_add_le (ξ : BundleFiltration M) (z') {a b : ℝ≥0}
    (sum : a + b = 1) :
    a * ξ.localDegree s z + b * ξ.localDegree s z' ≤ ξ.localDegree s (a • z ∔ b • z') := by
  let J (e : ℕ+) (y : M.Filtration) := (jetFiltration s e y).rescale e
  have affine (e) : J e (a • z ∔ b • z') = a • J e z ∔ b • J e z' := by
    have shift (j : ℝ) : a • z.translate j ∔ b • z'.translate j = (a • z ∔ b • z').translate j := by
      rw [smul_translate, smul_translate, translate_coneAdd_translate, ← add_mul, ← NNReal.coe_add,
        sum, NNReal.coe_one, one_mul]
    simp only [J, jetFiltration, smul_rescale, ← rescale_coneAdd, ← RealFiltration.map_smul,
      ← map_coneAdd (expansionHom s e) _ _ (Sub.comap_inf _), Filtration.smul_box,
      ← Filtration.pi_coneAdd, shift]
  let weight (e y) := ⟪ξ.map (reducedInterpolation (Hom.id M.toValuedModule).toReduction e), J e y⟫
  have concave (e) : a * weight e z + b * weight e z' ≤ weight e (a • z ∔ b • z') := by
    simpa only [weight, affine, EuclideanCone.inner_smul_right] using
      inner_add_inner_le _ (a • J e z) (b • J e z')
  have limit (y) : Tendsto (fun e => weight e y - weight e 0) (hyperfilter ℕ+)
      (𝓝 (ξ.localDegree s y)) := by
    refine (tendsto_ofTower ..).congr fun e => ?_
    rw [rescale_jetFiltration_coneAdd, Pi.zero_apply, zero_coneAdd]
    rfl
  refine le_of_tendsto_of_tendsto' (((limit z).const_mul _).add ((limit z').const_mul _))
    (limit _) fun e => ?_
  linear_combination concave e - weight e 0 * (mod_cast sum : (a + b : ℝ) = 1)

@[simp] theorem localDegree_indicator_bot : localDegree s z (indicator ⊥) = 0 :=
  (localPairing s).degreeChange_bot _

@[simp] theorem localDegree_indicator_top : localDegree s z (indicator ⊤) = z.mean :=
  ((localPairing s).degreeChange_top _).trans (by simp [mean_map])

theorem localDegree_eq_lovasz {ξ : BundleFiltration M} (finite : ξ.IsFinite) :
    localDegree s z ξ = lovasz (localDegree s z <| indicator ·) ξ :=
  (localPairing s).eq_lovasz finite _

variable {s z} {R m : ℕ} {φ : RationalMap K} {x : Subbundle M} {ξ : BundleFiltration M}
  (hz : z.HasIntegerJumps R)
include hz

section Saturated

variable {c : ∀ e, M.Sub (Fin e)} {δ : ℝ} (le : c ≤ x.sections)
  (deficit : Tendsto (fun e : ℕ => e * val x - dim (c e)) atTop (𝓝 δ))
  (hc : IsSaturatedAt c s) (generic : ∀ᶠ t in cofinite, IsSaturatedAt c t)
include le deficit hc generic

theorem localDegree_indicator_of_le_sections : localDegree s z (indicator x) =
    ∑ j ∈ .range (2 * R), dim (sectionValues (c ⊓ parabolicSectionsAt s z (R - j)) s) -
      R * val x := by
  let gain (k) := ∑ j ∈ .range (2 * R), dim ((c (k + 1) ⊓ parabolicSectionsAt s z (R - j) _).map
    (evalMatrix s _)) - R * (dim (c (k + 1)) - dim (c k))
  have total (e) : ⟪indicator (c e), jetFiltration s e z⟫ - ⟪indicator (c e), jetFiltration s e 0⟫ =
      ∑ k ∈ .range e, gain k := by
    rw [hc.inner_jetFiltration_zero, hc.inner_jetFiltration]
    simp [gain, lovasz_dim_map_evalMatrix hz, hc.dim_map_evalMatrix, Finset.sum_add_distrib]
  have rank : Tendsto (fun k => dim (c (k + 1)) - dim (c k)) atTop (𝓝 (val x)) := by
    convert (deficit.sub (deficit.comp (tendsto_add_atTop_nat 1))).add_const (val x) using 2
    · push_cast [Function.comp_apply]
      ring
    · ring
  have means : Tendsto (fun e : ℕ+ => (e : ℝ)⁻¹ * ∑ k ∈ .range e, gain k) (hyperfilter ℕ+)
      (𝓝 (localDegree s z (indicator x))) := by
    simpa only [← total, Pi.zero_apply, zero_coneAdd] using!
      tendsto_jetPairing_indicator z (fun _ => (Hom.id M.toValuedModule).toReduction) 0 s le deficit
  refine tendsto_nhds_unique means ((Tendsto.cesaro ?_).comp PNat.tendsto_hyperfilter_atTop)
  exact (tendsto_finsetSum _ fun j _ => tendsto_dim_map_inf generic _).sub (rank.const_mul _)

theorem tendsto_sub_dim_inf_parabolicSectionsAt :
    Tendsto (fun e : ℕ => e * val x - dim (c e ⊓ parabolicSectionsAt s z R e)) atTop
      (𝓝 (δ + (R * val x - localDegree s z (indicator x)))) := by
  let V (a : ℝ) := sectionValues (c ⊓ parabolicSectionsAt s z a) s
  have raise (n : ℕ) (a : ℝ) (top : z.step (a - n) = ⊤) :
      Tendsto (fun e : ℕ => e * val x - dim (c e ⊓ parabolicSectionsAt s z a e)) atTop
        (𝓝 (δ + ∑ j ∈ .range n, (val x - dim (V (a - j))))) := by
    induction n generalizing a with
    | zero => simpa [parabolicSectionsAt_eq_top_of_step_eq_top (by simpa using top)]
    | succ n ih =>
      have divided (e : ℕ) : (e + 1) * val x - dim (c (e + 1) ⊓ parabolicSectionsAt s z a _) =
          e * val x - dim (c e ⊓ parabolicSectionsAt s z (a - 1) e) +
            (val x - dim ((c (e + 1) ⊓ parabolicSectionsAt s z a _).map (evalMatrix s _))) := by
        linarith [hc.dim_inf_parabolicSectionsAt_succ (z := z) a e]
      have lower := ih (a - 1) (by simpa [sub_sub, add_comm] using top)
      rw [← tendsto_add_atTop_iff_nat 1, Finset.sum_range_succ', ← add_assoc]
      simpa only [divided, Nat.cast_succ, Nat.cast_zero, sub_zero, sub_add_eq_sub_sub_swap] using
        lower.add ((tendsto_dim_map_inf generic a).const_sub (val x))
  have cost : R * val x - localDegree s z (indicator x) =
      ∑ j ∈ .range (2 * R), (val x - dim (V (R - j))) := by
    simp [localDegree_indicator_of_le_sections hz le deficit hc generic]
    ring!
  rw [cost]
  exact raise _ R (hz.isBounded.top _ (by simp [two_mul]))

end Saturated

theorem localDegree_indicator (hx : x ∈ finiteDegree M) :
    localDegree s z (indicator x) = ∑ j ∈ .range (2 * R),
      dim (sectionValues (x.sections ⊓ parabolicSectionsAt s z (R - j)) s) - R * val x :=
  localDegree_indicator_of_le_sections hz le_rfl (tendsto_sectionDeficit hx)
    (x.isSaturatedAt_sections s) (.of_forall x.isSaturatedAt_sections)

namespace BundleFiltration.HasFiniteDegreeSteps

variable (s) (hξ : ξ.HasFiniteDegreeSteps)
include hξ

theorem localDegree_le : localDegree s z ξ ≤ ⟪z, ξ.map (fibre s)⟫ := by
  have step (x) (hx : x ∈ finiteDegree M) :
      localDegree s z (indicator x) ≤ ⟪indicator (fibre s x), z⟫ :=
    calc localDegree s z (indicator x)
      _ ≤ ∑ j ∈ .range (2 * R), dim (fibre s x ⊓ z.step (R - j)) - R * val x := by
        rw [localDegree_indicator hz hx]
        gcongr with j
        refine iSup_le fun e => ?_
        grw [Pi.inf_apply, Sub.map_inf_le, map_evalMatrix_sections_le,
          map_evalMatrix_parabolicSectionsAt_le_step]
      _ = ⟪indicator (fibre s x), z⟫ := by
        rw [inner_indicator_eq_lovasz_val_inf, hz.lovasz_eq_sum (by simp [dim_bot, val_eq_dim]),
          inf_top_eq, MetricLatticeHom.val_map]
        rfl
  rw [localDegree_eq_lovasz s z hξ.isFinite, inner_comm, inner_eq_lovasz, lovasz_map]
  exact hξ.isFinite.lovasz_mono (by simp [MetricLatticeHom.map_bot, inner_indicator_bot])
    (by simp [MetricLatticeHom.map_top, inner_indicator_top]) fun a => step _ (hξ.stepsIn a)

theorem mul_localDegree_le (pos : 0 < m) (ramified : m ≤ φ.multiplicity s (φ s)) :
    m * localDegree (φ s) z ξ ≤ localDegree s ((m : ℝ≥0) • z) (ξ.map (Subbundle.pullback φ)) := by
  have step (x) (hx : x ∈ finiteDegree M) : m * localDegree (φ s) z (indicator x) ≤
      localDegree s ((m : ℝ≥0) • z) (indicator (Subbundle.pullback φ x)) := by
    set y := Subbundle.pullback φ x
    let values (a : ℝ) := sectionValues (x.sections ⊓ parabolicSectionsAt (φ s) z a) (φ s)
    let pulled (a : ℝ) := sectionValues (y.sections ⊓ parabolicSectionsAt s ((m : ℝ≥0) • z) a) s
    have values_le (i : ℕ) : values (R - (i / m : ℕ)) ≤ pulled (m * R - i) := iSup_le fun e => by
      have level : (m * R - i : ℝ) ≤ m * (R - (i / m : ℕ)) := by
        grw [mul_sub, ← Nat.cast_mul m (i / m), Nat.mul_div_le]
      grw [← map_evalMatrix_map_substitutionMatrix, Pi.inf_apply, Sub.map_inf_le,
        map_substitutionMatrix_sections_le,
        map_substitutionMatrix_parabolicSectionsAt_le φ pos ramified]
      refine le_iSup_of_le _ (Sub.map_mono _ ?_)
      exact inf_le_inf_left _ ((jetFiltration ..).antitone_step level)
    calc m * localDegree (φ s) z (indicator x)
      _ = ∑ i ∈ .range (2 * (m * R)), dim (values (R - (i / m : ℕ))) - m * R * val x := by
        rw [localDegree_indicator hz hx, mul_sub, ← Finset.sum_range_mul_div, mul_left_comm,
          mul_assoc]
      _ ≤ ∑ i ∈ .range (2 * (m * R)), dim (pulled (m * R - i)) - m * R * val x := by grw [values_le]
      _ = _ := by
        rw [localDegree_indicator (hz.natCast_smul m) (pullback_mem_finiteDegree φ hx),
          MetricLatticeHom.val_map, Nat.cast_mul]
  rw [localDegree_eq_lovasz _ _ hξ.isFinite, localDegree_eq_lovasz _ _ (hξ.isFinite.map _),
    ← lovasz_const_mul, lovasz_map]
  exact hξ.isFinite.lovasz_mono (by simp [MetricLatticeHom.map_bot])
    (by simp [MetricLatticeHom.map_top, mean_smul]) fun a => step _ (hξ.stepsIn a)

end BundleFiltration.HasFiniteDegreeSteps

end ParabolicBundle
