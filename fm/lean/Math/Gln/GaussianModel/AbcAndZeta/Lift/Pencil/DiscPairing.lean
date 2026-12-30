import Gln.GaussianModel.AbcAndZeta.ModuloPrime.ParabolicBundle.Taylor
import Gln.GaussianModel.AbcAndZeta.ModuloPrime.ParabolicBundle.Reduction
later_mathlib

open ParabolicBundle RankModule ValuedModule CatZeroCone EuclideanCone RealFiltration PlaceModule
  MetricLattice Filter Topology Subbundle BundleFiltration
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

variable {O K k : Type} [CommRing O] [Field K] [Algebra O K] [Field k] {M : RankModule K}
  {σ : O →+* k}

variable [Infinite K] [Infinite k]

namespace PlaceModule.IntegralStructure

variable {R : Type} [CommRing R] [Algebra O R] {P : PlaceModule R} (L : P.IntegralStructure O M)
  {s t : O} (η z : M.Filtration)

variable (s) in
def discPairing : FiltrationPairing (Subbundle M) 1 :=
  jetPairing (L.reduction ·) (P.adicFiltration O Unit ·) s

theorem discPairing_congr {ord : O → ℤ} [P.IsValuedBy ord] (congr : s - t ≠ 0 → 1 ≤ ord (s - t)) :
    L.discPairing t = L.discPairing s := by
  unfold discPairing jetPairing
  simp only [jetFiltration_eq_of_map_step_le _ (map_step_adicFiltration_le _ (mod_cast congr))]

variable (s)

theorem discPairing_const :
    (L.discPairing s).pair (η.map (const M)) (z.map (const M)) = L.pairing.pair η z :=
  jetPairing_const ..

local notation "J" => jetFiltration (M := M) (algebraMap O K s : K)

omit [Infinite K] in
theorem truncatedReesLattice_jetFiltration (e n : ℕ) [NeZero n] :
    L.truncatedReesLattice (J e z) n = jetFiltration s e (L.truncatedReesLattice z n) :=
  calc _ = jetFiltration s e (z.map (L.reductionValuationHom n)) ∔
          Filtration.pow (P.adicFiltration O Unit n) _ := by
        rw [truncatedReesLattice, coneAdd_comm, adicFiltration_eq_pow]
        exact congrArg (· ∔ _) ((L.reduction _).map_jetFiltration s e z)
    _ = _ := by rw [← jetFiltration_coneAdd, coneAdd_comm, truncatedReesLattice]

variable {ℓ : k →+* _} {above : ℓ.comp σ = algebraMap O _} {r} (hr : r = L.reductionAlong 1 above)
include hr

theorem localDegree_indicator_add_quotientDegree_le {x : Subbundle M} (hx : x ∈ finiteDegree M) :
    localDegree (algebraMap O K s : K) z (indicator x) + (r.subbundleHom x).quotientDegree ≤
      (L.discPairing s).degreeChange (z.map (const M)) x + x.quotientDegree := by
  let y (e : ℕ+) := indicator (x.sections e)
  let y' (e : ℕ+) := (y e).map (L.reductionValuationHom e)
  let gain (e w) := ⟪y' e, L.truncatedReesLattice (J e w) e⟫ - ⟪y' e, P.adicFiltration O _ e⟫
  have lower (e : ℕ+) : ⟪y e, J e z⟫ ≤ gain e z := calc
    _ ≤ ⟪y' e, (J e z).map (L.reductionValuationHom e)⟫ :=
        (isNormPreservingContraction_map _).inner_le_inner_map ..
    _ ≤ gain e z := le_sub_iff_add_le'.2 (inner_add_inner_le ..)
  have upper (e : ℕ+) : gain e 0 ≤ ∑ j ∈ .range e, dim ((r.subbundleHom x).sections j) := by
    let v := jetFiltration (M := (P.ballInterval 1).rankModule ℓ) (σ s) e 0
    have reduced : (J e 0).map (r.toMetricLatticeHom _) = v := by
      simpa [Reduction.mapFiltration, RealFiltration.map_zero] using r.map_jetFiltration s e 0
    have nonneg : v.step 0 = ⊤ := by simp [v, step_jetFiltration, step_zero, ← Sub.pow.eq_def]
    calc gain e 0 ≤ ⟪indicator (r.toMetricLatticeHom _ (x.sections e)), v⟫ := by
          rw [← reduced, ← RealFiltration.map_indicator]
          exact hr ▸ L.inner_truncatedReesLattice_sub_le _ _ _ above
      _ ≤ ⟪indicator ((r.subbundleHom x).sections e), v⟫ := by
          simpa using!
            mul_sub_le_inner_indicator_sub (r.app_le_sections x e) (le_top.trans nonneg.ge)
      _ = _ := (isSaturatedAt_sections _ _).inner_jetFiltration_zero e
  have level (e : ℕ+) : ⟪y e, J e z⟫ - ⟪y e, J e 0⟫ - (gain e z - gain e 0) ≤
      ∑ j ∈ .range e, (x.sectionDeficit j - (r.subbundleHom x).sectionDeficit j) := by
    have order : ⟪y e, J e 0⟫ = ∑ j ∈ .range e, dim (x.sections j) :=
      (x.isSaturatedAt_sections _).inner_jetFiltration_zero e
    simp only [sectionDeficit, MetricLatticeHom.val_map, Finset.sum_sub_distrib]
    linarith [lower e, upper e]
  have deficit : Tendsto x.sectionDeficit atTop (𝓝 x.quotientDegree) := tendsto_sectionDeficit hx
  have point : Tendsto (fun e : ℕ+ => (e : ℝ)⁻¹ * (⟪y e, J e z⟫ - ⟪y e, J e 0⟫)) (hyperfilter ℕ+)
      (𝓝 (localDegree (algebraMap O K s : K) z (indicator x))) := by
    let ι := (Hom.id M.toValuedModule).toReduction
    have local_eq : localDegree (algebraMap O K s : K) z (indicator x) =
        (jetPairing (fun _ => ι) 0 (algebraMap O K s : K)).degreeChange (z.map (const M)) x := rfl
    rw [local_eq]
    refine (tendsto_jetPairing_indicator z (fun _ => ι) 0 _ le_rfl deficit).congr fun e => ?_
    simp [ι, y]
    rfl
  have disc : Tendsto (fun e : ℕ+ => (e : ℝ)⁻¹ * (gain e z - gain e 0)) (hyperfilter ℕ+)
      (𝓝 ((L.discPairing s).degreeChange (z.map (const M)) x)) := by
    have gain_eq (e : ℕ+) : gain e z - gain e 0 =
        ⟪y' e, jetFiltration s e (P.adicFiltration O Unit e ∔ (L.reduction e).mapFiltration z)⟫ -
          ⟪y' e, jetFiltration s e (P.adicFiltration O Unit e)⟫ := by
      simp only [gain, truncatedReesLattice_jetFiltration]
      simp [truncatedReesLattice, RealFiltration.map_zero]
      rfl
    simp only [gain_eq, y', y, RealFiltration.map_indicator]
    exact tendsto_jetPairing_indicator z (L.reduction ·) _ s le_rfl deficit
  have degrees : Tendsto (fun e : ℕ => (e : ℝ)⁻¹ *
      ∑ j ∈ .range e, (x.sectionDeficit j - (r.subbundleHom x).sectionDeficit j)) atTop
      (𝓝 (x.quotientDegree - (r.subbundleHom x).quotientDegree)) :=
    (deficit.sub (tendsto_sectionDeficit (r.subbundleHom_mem hx))).cesaro
  rw [add_comm _ x.quotientDegree, ← sub_le_sub_iff]
  refine le_of_tendsto_of_tendsto' (point.sub disc) (degrees.comp PNat.tendsto_hyperfilter_atTop)
    fun e => ?_
  grw [← mul_sub, level, Function.comp_apply]

theorem localDegree_add_degree_le {ξ : BundleFiltration M} (hξ : ξ.HasFiniteDegreeSteps) :
    ξ.localDegree (algebraMap O K s : K) z + degree (ξ.map r.subbundleHom) ≤
      (L.discPairing s).pair ξ (z.map (const M)) + ξ.degree := by
  let point (x) := localDegree (algebraMap O K s : K) z (indicator x)
  let disc := (L.discPairing s).degreeChange (z.map (const M))
  let reduced (x) := (r.subbundleHom x).quotientDegree
  have bot : point ⊥ + reduced ⊥ = disc ⊥ + quotientDegree (M := M) ⊥ := by
    simp [-OrderHom.toFun_eq_coe, point, disc, reduced, MetricLatticeHom.map_bot]
  have top : point ⊤ + reduced ⊤ = disc ⊤ + quotientDegree (M := M) ⊤ := by
    simp [-OrderHom.toFun_eq_coe, point, disc, reduced, MetricLatticeHom.map_top, mean_map]
  calc _ = lovasz point ξ + lovasz reduced ξ := by
        rw [localDegree_eq_lovasz _ z hξ.isFinite, degree, lovasz_map]
    _ = lovasz (point + reduced) ξ := (hξ.isFinite.lovasz_add ..).symm
    _ ≤ lovasz (disc + quotientDegree) ξ := hξ.isFinite.lovasz_mono bot top fun a =>
        L.localDegree_indicator_add_quotientDegree_le s z hr (hξ.stepsIn a)
    _ = lovasz disc ξ + ξ.degree := hξ.isFinite.lovasz_add ..
    _ = _ := by rw [(L.discPairing s).eq_lovasz hξ.isFinite]; rfl

end PlaceModule.IntegralStructure
