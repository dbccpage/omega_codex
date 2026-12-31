import Gln.GaussianModel.AbcAndZeta.Foundations.Place.Pairing
import Gln.GaussianModel.AbcAndZeta.Foundations.Sections.WeightedFlag
later_mathlib

open ParabolicBundle RankModule ValuedModule RealFiltration PlaceModule CatZeroCone EuclideanCone
open scoped NNReal

noncomputable section

variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {M : RankModule K} {s t : O}

theorem ValuedModule.Reduction.map_jetFiltration {k : Type} [CommRing k] {σ : O →+* k}
    {N : RankModule k} (r : M.Reduction σ N) (b : OnePoint O) (d : ℕ) (z : M.Filtration) :
    (jetFiltration (b.map (algebraMap O K)) d z).map (r.toMetricLatticeHom _) =
      jetFiltration (b.map σ) d (r.mapFiltration z) := by
  exact eq_of_le_of_mean_le (le_def.2 fun _ => r.app_parabolicSectionsAt_le b)
    (by simp [mean_map, mean_jetFiltration, mapFiltration])

theorem ParabolicBundle.jetFiltration_eq_of_map_step_le (d : ℕ) {N : RankModule O}
    {E : N.Filtration} (raises : ∀ a, (E.step a).map ((s - t) • 1) ≤ E.step (a + 1)) :
    jetFiltration (t : OnePoint O) d E = jetFiltration (s : OnePoint O) d E := by
  refine eq_of_le_of_mean_le (fun a v hv => ?_) (by simp [mean_jetFiltration])
  have powers (n : ℕ) {c v} (hv : v ∈ (E.step c).toSubmodule) :
      (s - t) ^ n • v ∈ (E.step (c + n)).toSubmodule := by
    induction n with
    | zero => simpa using hv
    | succ n ih =>
      simpa [pow_succ, mul_smul, add_assoc, Matrix.onTuples_smul] using!
        Sub.map_le_iff_forall_onTuples_mem.1 (raises _) _ ih
  refine Sub.mem_comap.2 (Sub.mem_box.2 fun j => ?_)
  rw [jetMatrix, substMatrix, onTuples_formRows_eq_sum (.some t)]
  refine sum_mem fun i _ => ?_
  let jet := jetAt (frame (s : OnePoint O)).1 j
  obtain ⟨c, eq⟩ : (s - t) ^ (i - j : ℕ) ∣
      jet (localParameter t ^ (i : ℕ) * localUnit t ^ (d - 1 - i)) := by
    rw [jetAt_frame, map_mul, map_pow]
    exact Polynomial.pow_sub_dvd_coeff (by simp [evalLocalParameter]) ..
  have order_le : (i : ℝ) ≤ j + (i - j : ℕ) := mod_cast le_add_tsub
  have steps : E.step (a - i + (i - j : ℕ)) ≤ E.step (a - j) := E.antitone_step (by linarith)
  rw [eq, mul_comm, mul_smul]
  exact Submodule.smul_mem _ _ (steps (powers _ (Sub.mem_box.1 (Sub.mem_comap.1 hv) i)))
