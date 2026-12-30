import Gln.GaussianModel.AbcAndZeta.Foundations.RankModule.Levels
import Gln.GaussianModel.AbcAndZeta.ModuloPrime.SpectralMeasure.Orbit.Splitting
later_mathlib

open Set Filter RankModule CatZeroCone EuclideanCone RealFiltration ParabolicBundle OnePoint
open ValuedModule MetricLattice
open scoped NNReal Topology

variable {K : Type} [Field K] {M : RankModule K} {p : ℕ} [Fact p.Prime] [IsPrimeFieldClosure K p]

namespace RealFiltration.Splitting

variable {n : Splitting (M.Sub Unit)} {u y : M.Filtration} {t : Kˣ} {c : ℝ} {r : ℕ} {v : M.Carrier}

theorem sum_pow_smul_mem_iSup_step {f : Fin (r + 1) → M.Carrier} (top : y.step (c - 1) = ⊤)
    (high : ∀ j : Fin _, f j ∈ (n.up.step j).toSubmodule)
    (low : ∀ j : Fin _, f j ∈ (n.below (j + 1)).toSubmodule)
    (hf : ∑ j, f j ∈ (y.step c).toSubmodule) :
    ∑ j : Fin _, (t : K) ^ (j : ℕ) • f j ∈
      (⨆ a ∈ Ioi (c - 1), (n.orbitMap t y).step a).toSubmodule := by
  set A := ⨆ a ∈ Ioi (c - 1), (n.orbitMap t y).step a
  have value (s : K) : moduleJet (s : OnePoint K) f 0 = ∑ j : Fin _, s ^ (j : ℕ) • f j := by
    simp [moduleJet, Matrix.onTuples, jetRow_apply, jetMatrix_coe_apply]
  have at_one : f ∈ parabolicSectionsAt (1 : K) y c (r + 1) := by
    refine mem_parabolicSectionsAt.2 (Nat.forall_lt_succ_left.2 ⟨?value, fun j _ => ?higher⟩)
    case value => simpa only [value, one_pow, one_smul, Nat.cast_zero, sub_zero]
    case higher => simp [eq_top_mono (y.antitone_step (by simp : c - (j + 1) ≤ c - 1)) top]
  have at_infty : f ∈ parabolicSectionsAt ∞ n.up r (r + 1) :=
    Sub.mem_comap.2 <| Sub.mem_box.2 fun j => by
      simpa [Matrix.onTuples, jetMatrix_infty_apply, Nat.cast_sub j.is_le] using high j.rev
  let Γ := parabolicSectionsAt (1 : K) y c (r + 1) ⊓ parabolicSectionsAt ∞ n.up r (r + 1)
  let D (ε : ℝ) (j : Fin (r + 1)) := n.down.step (-(j + 1) + ε)
  have bound (ε : ℝ) (pos : 0 < ε) : Sub.box (D ε) ⊓ Γ ≤ A.comap (evalMatrix (t : K) (r + 1)) := by
    let a := ![ε - 1, c, r]
    have at_zero : Sub.box (D ε) = parabolicSectionsAt (0 : K) n.down (ε - 1) (r + 1) := by
      rw [parabolicSectionsAt, jetMatrix_zero, Sub.comap_one]
      exact congrArg _ (funext fun j => congrArg n.down.step (by ring))
    have sections :
        Sub.box (D ε) ⊓ Γ = parabolicSections (zeroOneInfty K) ![n.down, y, n.up] a (r + 1) := by
      simp [at_zero, Γ, a, Sub.ext_iff, parabolicSections, RankModule.mem_iInf, Fin.forall_fin_succ,
        coe_zeroOneInfty]
    have level : c - 1 < ∑ v, a v - r := by
      linarith [show ∑ v, a v = ε - 1 + c + r from Fin.sum_univ_three a]
    rw [← Sub.map_le_iff_le_comap, sections]
    calc _ ≤ (n.orbitMap t y).step (∑ v, a v - r) :=
          map_parabolicSections_le_step_harderNarasimhanFibre ..
      _ ≤ A := le_biSup (n.orbitMap t y).step level
  let B := Sub.box fun j : Fin (r + 1) => n.below (j + 1)
  have lim (j : Fin _) : Tendsto (D · j) (𝓝[>] 0) (𝓝 (n.below (j + 1))) :=
    (n.down.tendsto_step_nhdsGT _).comp ((map_add_left_nhdsGT ..).trans (by rw [add_zero])).le
  have boxes : Tendsto (fun ε => Sub.box (D ε) ⊓ Γ) (𝓝[>] 0) (𝓝 (B ⊓ Γ)) :=
    ((continuous_box.tendsto _).comp (tendsto_pi_nhds.2 lim)).inf_nhds tendsto_const_nhds
  have le : B ⊓ Γ ≤ A.comap (evalMatrix (t : K) (r + 1)) :=
    le_of_tendsto boxes (eventually_mem_nhdsWithin.mono bound)
  exact value t ▸ Sub.mem_comap.1
    (le (Sub.mem_inf.2 ⟨Sub.mem_box.2 low, Sub.mem_inf.2 ⟨at_one, at_infty⟩⟩))

variable (orbit : n.HasOrbit y)
include orbit

theorem orbitMap_sup (hu : n.Splits u) : n.orbitMap t (y ⊔ u) = n.orbitMap t y ⊔ u := by
  have mono (s) : Monotone (n.orbitMap s) := fun _ _ le =>
    harderNarasimhanFibre_mono _ _ (by simp [Fin.forall_fin_succ, le])
  have le (s x) : n.orbitMap s x ⊔ u ≤ n.orbitMap s (x ⊔ u) := by
    simpa only [orbitMap_eq_of_splits hu] using (mono s).le_map_sup x u
  have ends : n.up.mean + n.down.mean = 0 := by rw [← mean_coneAdd, n.isOpposite, mean_zero]
  have mean_eq (s x) : (n.orbitMap s x).mean = x.mean := by
    simp [orbitMap, mean_harderNarasimhanFibre, Fin.sum_univ_three, eq_neg_of_add_eq_zero_left ends]
  have back : n.orbitMap t⁻¹ (n.orbitMap t y) = y :=
    (orbit.orbitMap_orbitMap (k := 1) (by simp) (by simp) ..).trans (by simpa)
  refine (eq_of_le_of_mean_le (le t y) ?_).symm
  simpa only [back, mean_eq] using mean_mono (le t⁻¹ (n.orbitMap t y))

theorem torus_apply_mem_step_orbitMap (above : v ∈ (n.up.step 0).toSubmodule)
    (hv : v ∈ (y.step c ⊔ n.up.step r).toSubmodule) :
    n.torus r t v ∈ ((n.orbitMap t y).step (c - 1) ⊔ n.up.step r).toSubmodule := by
  set Q := n.up.step r
  have split : n.Splits n.up := n.isOpposite.splits_left
  let a := n.level r (.last r) v
  have top : a ∈ Q.toSubmodule := level_apply_mem_step (l := .last r) fun _ => above
  rw [← sub_add_cancel v a, map_add]
  refine add_mem ?_ (le_sup_right (b := Q) (n.torus_mem_stabilizer r t _ split _ a top))
  let u := (indicator Q).translate (c - 1)
  have rest : v - a ∈ ((y ⊔ u).step c).toSubmodule := by
    simpa [u, step_sup, step_translate, step_indicator, zero_lt_one.not_ge] using
      sub_mem hv (le_sup_right (b := Q) top)
  have le : ⨆ b ∈ Ioi (c - 1), (n.orbitMap t (y ⊔ u)).step b ≤
      (n.orbitMap t y).step (c - 1) ⊔ Q := iSup₂_le fun b (lt : c - 1 < b) => by
    rw [orbitMap_sup orbit ((split.indicator_step r).translate _), step_sup]
    exact sup_le_sup (antitone_step _ lt.le) (by grind [step_translate, step_indicator, bot_le])
  have levels := n.completeOrthogonalIdempotents_level r
  rw [torus, LinearMap.sum_apply]
  refine le <| sum_pow_smul_mem_iSup_step (f := (n.level r · (v - a))) ?top ?high ?low ?value
  case top => simp [u, step_sup, step_translate, step_indicator]
  case high =>
    have nonneg : v - a ∈ (n.up.step 0).toSubmodule :=
      sub_mem above (n.up.antitone_step r.cast_nonneg top)
    exact fun _ => level_apply_mem_step fun _ => nonneg
  case low =>
    intro j
    obtain rfl | ne := eq_or_ne j (.last r)
    · simp [a, ← Module.End.mul_apply, ← Pi.zero_def, (levels.idem _).eq]
    · exact level_apply_mem_below ne
  case value => rwa [← LinearMap.sum_apply, levels.complete]

end RealFiltration.Splitting
