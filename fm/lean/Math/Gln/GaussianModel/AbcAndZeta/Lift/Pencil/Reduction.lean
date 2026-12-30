import Gln.GaussianModel.AbcAndZeta.Lift.Pencil.DiscPairing
import Gln.GaussianModel.AbcAndZeta.Lift.FiltrationCone.LocalPairing
import Gln.GaussianModel.AbcAndZeta.Lift.FiltrationCone.Defs
later_mathlib

open ParabolicBundle LimitBundleFiltration CatZeroCone EuclideanCone EuclideanCone.Ultralimit
  NumberField Filter FastGrowingBounds FiltrationCone MetricLatticeHom
open scoped NNReal RealInnerProductSpace Topology

noncomputable section

variable {F : Type} [Field F] [NumberField F] {G : FiltrationCone F}
  (P : ResiduePoint (𝓞 F)) {ι : Type} [Fintype ι]

namespace ResiduePoint

def redBundleFiltration (ω : LimitBundleFiltration G) : LimitBundleFiltration (G.LimitFibre P) :=
  mapUltralimit (G.reductionAt P).subbundleHom ω

variable (ω : LimitBundleFiltration G)

theorem norm_redBundleFiltration : ‖P.redBundleFiltration ω‖ = ‖ω‖ := norm_mapUltralimit ..

theorem redBundleFiltration_const (y : G) : P.redBundleFiltration (const y) = const (P.red y) :=
  (represents_mapUltralimit _ (represents_mapUltralimit _ y.represents_out)).unique
    (represents_mapUltralimit _ (represents_mapUltralimit _ y.represents_out))
    fun _ => RealFiltration.ext fun _ => (G.reductionAt P).subbundleHom_const _

theorem inner_const_le_redBundleFiltration (y : G) :
    ⟪ω, const y⟫ ≤ ⟪P.redBundleFiltration ω, const (P.red y)⟫ := by
  rw [← redBundleFiltration_const]
  exact inner_le_inner_mapUltralimit ..

theorem dist_fibre_redBundleFiltration_le (y : G) (s) :
    dist ((P.redBundleFiltration ω).fibre s) (P.red y) ≤ dist ω (const y) := by
  grw [← fibre_const s (P.red y), dist_fibre_le, ← redBundleFiltration_const]
  exact dist_mapUltralimit_le ..

variable {ω}

theorem degreeLE_redBundleFiltration_of_injective {s : ι → OnePoint (𝓞 F)} {z : ι → G} {b : ℝ}
    (h : ω.DegreeLE (∑ w, localParabolicDegree ((s w).map (algebraMap _ F)) (z w) ω - b))
    (apart : Function.Injective fun w => (s w).map P.toResidue) :
    (P.redBundleFiltration ω).DegreeLE
      (∑ w, localParabolicDegree ((s w).map P.toResidue) (P.red (z w))
        (P.redBundleFiltration ω) - b) := by
  let r := G.reductionAt P
  let ν : ι ↪ OnePoint F :=
    ⟨_, (Option.map_injective RingOfIntegers.coe_injective).comp (.of_comp apart)⟩
  let x : ι ↪ OnePoint (AlgebraicClosure (ZMod P.p)) := ⟨_, apart⟩
  obtain ⟨D, model⟩ := exists_isIntegralApproximation ν z
  have reduced : IsIntegralApproximation x (fun w => P.red (z w))
      fun k => (D k).reduceTo r x := ⟨fun _ => rfl, fun w => by
    simpa only [RealFiltration.map_smul] using! represents_mapUltralimit _ (model.represents w)⟩
  obtain ⟨ζ, c, hζ, limit, bound⟩ := model.degreeLE_iff_exists_represents.1 h
  refine reduced.degreeLE_iff_exists_represents.2 ⟨_, c, represents_mapUltralimit _ hζ, limit,
    fun k => ?_⟩
  obtain ⟨generated, le⟩ := bound k
  have grows : (D k).degree (ζ k) ≤ ((D k).reduceTo r x).degree ((ζ k).map r.subbundleHom) :=
    r.degree_le_degree_map (fun w => congr($(model.markedPoint_eq k) w)) (fun _ => rfl) generated
  exact ⟨r.hasFiniteDegreeSteps_map_subbundleHom generated, by grw [le, grows]; rfl⟩

def discPairing (s : 𝓞 F) : BusemannPairing (LimitBundleFiltration G) 1 :=
  ((G.lattices P.ideal).discPairing s).atScales _ dyadicScale_pos

variable {s t : 𝓞 F} {y : G}

theorem discPairing_congr (congr : P.toResidue s = P.toResidue t) :
    P.discPairing (G := G) t = P.discPairing s := by
  rw [discPairing, (G.lattices P.ideal).discPairing_congr fun ne =>
    (P.ideal.one_le_ord_algebraMap_iff ne).2 ((RingHom.sub_mem_ker_iff _).2 congr), discPairing]

theorem discPairing_const (η : G) :
    (P.discPairing s).pair (const η) (const y) = (limitLatticePairing P.ideal).pair η y := by
  obtain ⟨w, hw⟩ := exists_represents η
  obtain ⟨x, hx⟩ := exists_represents y
  let L := G.lattices P.ideal
  have term (k) : L.pairing.pair (w k) (dyadicScale k • x k) = (L.discPairing s).pair
      ((w k).map (Subbundle.const _)) (dyadicScale k • (x k).map (Subbundle.const _)) := by
    rw [← RealFiltration.map_smul, L.discPairing_const]
  exact tendsto_nhds_unique ((L.discPairing s).tendsto_atScales dyadicScale_pos
      (represents_mapUltralimit _ hw) (represents_mapUltralimit _ hx))
    ((L.pairing.tendsto_atScales dyadicScale_pos hw hx).congr fun k => by rw [term])

theorem degreeLE_redBundleFiltration_sub {d : ℝ} (h : ω.DegreeLE d) :
    (P.redBundleFiltration ω).DegreeLE
      (d - (localParabolicDegree (s : F) y ω - (P.discPairing s).pair ω (const y))) := by
  obtain ⟨ζ, D, hζ, limit, bound⟩ := h
  obtain ⟨x, hx⟩ := exists_represents y
  let z (k) := dyadicScale k • x k
  let reduced (k) : BundleFiltration (G.fibre P).M :=
    (ζ k).map (G.reductionAt P).subbundleHom
  let pair (k) := ((G.lattices P.ideal).discPairing s).pair (ζ k) ((z k).map (Subbundle.const _))
  have pairs : Tendsto (fun k => pair k / dyadicScale k) (hyperfilter ℕ)
      (𝓝 ((P.discPairing s).pair ω (const y))) := by
    simpa only [pair, z, RealFiltration.map_smul] using!
      BusemannPairing.tendsto_atScales _ dyadicScale_pos hζ (represents_mapUltralimit _ hx)
  have rigid (k) : (ζ k).localDegree (s : F) (z k) + (reduced k).degree ≤ pair k + (ζ k).degree :=
    (G.lattices P.ideal).localDegree_add_degree_le _ _ rfl (bound k).1
  have stage (k) : (reduced k).degree / dyadicScale k ≤
      D k - ((ζ k).localDegree (s : F) (z k) / dyadicScale k - pair k / dyadicScale k) := by
    have bounded : (ζ k).degree / dyadicScale k ≤ D k := (bound k).2
    linear_combination rigid k / (dyadicScale k : ℝ) + bounded
  exact ⟨reduced, _, represents_mapUltralimit _ hζ,
    limit.sub ((tendsto_localDegree_div_scale _ hx hζ).sub pairs),
    fun k => ⟨(G.reductionAt P).hasFiniteDegreeSteps_map_subbundleHom (bound k).1,
      stage k⟩⟩

end ResiduePoint
