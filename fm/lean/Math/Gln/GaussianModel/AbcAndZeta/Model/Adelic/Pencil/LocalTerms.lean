import Gln.GaussianModel.AbcAndZeta.Model.Adelic.Pencil.PencilLaw

open Polynomial Finset NumberField IsDedekindDomain ParabolicBundle ValuedModule RankModule
  RealFiltration PlaceModule IntegralStructure EuclideanCone CatZeroCone Function
open scoped NNReal

noncomputable section

theorem ParabolicBundle.value_mem_step_of_jets_mem_step {O : Type} [CommRing O] {N : RankModule O}
    {Ξ : N.Filtration} {b : OnePoint O} {s Q u : O} (hu : u = evalLocalParameter b s Q) {e : ℝ≥0}
    {a : ℝ} (raises : ∀ i : ℕ, (Ξ.step a).map (u ^ i • 1) ≤ Ξ.step (a + i * e))
    (y : N.Filtration) (n : ℕ) :
    (parabolicSectionsAt b y 0 (n + 1) ⊓ (Ξ.step a).pow (Fin (n + 1))).map
      (homogeneousEvalMatrix s Q (n + 1)) ≤ (Ξ ∔ e • y).step a := by
  refine Sub.map_le_iff_forall_onTuples_mem.2 fun x hx => Sub.mem_iff_toSubmodule.2 ?_
  rw [homogeneousEvalMatrix, onTuples_formRows_eq_sum b]
  refine sum_mem fun i _ => ?_
  obtain ⟨weight, deep⟩ := Sub.mem_inf.1 hx
  have jet : (fun _ => moduleJet b x i) ∈ y.step (0 - i) ⊓ Ξ.step a :=
    Sub.mem_inf.2 ⟨Sub.mem_box.1 (Sub.mem_comap.1 weight) i,
      Sub.mem_pow.1 (Sub.mem_pow_hom_pow (jetRow b _ i) _ x deep) ()⟩
  have term : (y.step (0 - i) ⊓ Ξ.step a).map (u ^ (i : ℕ) • 1) ≤ (Ξ ∔ e • y).step a := by
    have scaled : y.step (0 - i) ≤ (e • y).step (-(i * e)) := by
      obtain rfl | ne := eq_or_ne e 0
      · simp [EuclideanCone.zero_smul, step_zero]
      · simp [step_smul ne, ne, neg_div]
    calc _ ≤ Ξ.step (a + i * e) ⊓ (e • y).step (-(i * e)) := by
          grw [Sub.map_inf_le, raises, Sub.map_smul_le, Sub.map_one, scaled, inf_comm]
      _ ≤ _ := by simpa using step_inf_step_le_step_coneAdd Ξ (e • y) (a + i * e) (-(i * e))
  rw [AlgHom.toLinearMap_apply, map_mul, map_pow, aeval_localParameter, mul_comm, mul_smul]
  refine Submodule.smul_mem _ _ ?_
  simpa [hu, Matrix.onTuples_smul] using! Sub.map_le_iff_forall_onTuples_mem.1 term _ jet

variable {K ι : Type} [Field K] [NumberField K]

theorem LocalLattices.mapsReesLattice_homogeneousEvalMatrix {G : Type} [Monoid G] {M : RankModule K}
    {action : M.Action G} {𝔭 : HeightOneSpectrum (𝓞 K)} (L : LocalLattices action 𝔭)
    {D : ParabolicStructure M ι} {v : ι} {b : OnePoint (𝓞 K)}
    (node : D.markedPoint v = b.map (algebraMap (𝓞 K) K)) {s Q u : 𝓞 K}
    (hu : u = evalLocalParameter b s Q) (c : ℝ≥0) (n : ℕ) :
    letI x := (D.weightedFlag v).translate (-D.jumpBound v)
    L.MapsReesLattice (homogeneousEvalMatrix s Q (n + 1)) (D.sections (n + 1))
      (Filtration.pow (c • x) _) ((c + 𝔭.nnord u) • x) := by
  intro m _ a
  set e := 𝔭.nnord u
  set x := (D.weightedFlag v).translate (-D.jumpBound v)
  set S := D.sections (n + 1)
  let Ξ := L.place.adicFiltration (𝓞 K) Unit m
  let y := x.map (L.reductionValuationHom m)
  have lattice (c : ℝ≥0) : L.truncatedReesLattice (c • x) m = Ξ ∔ c • y := by
    simp [Ξ, y, truncatedReesLattice, RealFiltration.map_smul]
  have at_node : S ≤ parabolicSectionsAt (b.map (algebraMap _ K)) x 0 (n + 1) :=
    node ▸ (iInf_le _ v).trans
      (parabolicSectionsAt_mono fun j => by simp [x, step_translate, neg_add_eq_sub])
  have weight : L.reductionValuationHom m S ≤ parabolicSectionsAt b y 0 (n + 1) := by
    simpa only [RingHom.coe_id, OnePoint.map_id] using!
      ((L.reductionValuationHom m).mono at_node).trans
        ((L.reduction m).app_parabolicSectionsAt_le b)
  have raises (i : ℕ) : ((Ξ ∔ c • y).step a).map (u ^ i • 1) ≤ (Ξ ∔ c • y).step (a + i * e) :=
    lattice c ▸ L.map_step_truncatedReesLattice_le
      (fun _ => by simp [e, 𝔭.coe_nnord, 𝔭.ord_pow]) (c • x) m a
  grw [step_truncatedReesLattice_pow, lattice, lattice, ← coneAdd_smul_coneAdd_smul, weight]
  exact value_mem_step_of_jets_mem_step hu raises y n

namespace AdelicModel

variable (A : AdelicModel K) {u m : 𝓞 K} {S : Finset (HeightOneSpectrum (𝓞 K))}

theorem pair_eq_of_subset (subset : primeSupport u ⊆ S) (y x : A.M.Filtration) :
    (A.pairing u).pair y x = A.lattices.pair S y (·.nnord u • x) :=
  sum_subset subset fun 𝔭 _ notMem => mul_eq_zero_of_right _ <| by
    rw [nnord_eq_zero notMem, EuclideanCone.zero_smul, BusemannPairing.zero_right]

variable (u) in
theorem pair_translate_smul_translate (r : ℝ≥0) (w z : A.M.Filtration) (ρ R : ℝ) :
    (A.pairing u).pair (w.translate ρ) (r • z.translate (-R)) = (A.pairing u).pair w (r • z) -
      meanLogAbs (u : K) * r * (R * w.mean + ρ * (R - z.mean)) := by
  simp [smul_translate, FiltrationPairing.translate_left, FiltrationPairing.translate_right,
    mean_translate, mean_smul]
  ring

variable (le : ∀ 𝔭 ∉ S, 𝔭.nnord u ≤ 𝔭.nnord m)
include le

theorem pair_le_pair_add (y x : A.M.Filtration) : A.lattices.pair S y (·.nnord u • x) ≤
    (A.pairing u).pair y x + meanLogAbs (m : K) * (‖x‖ * ‖y‖) := by
  classical
  let others := primeSupport u \ S
  have ⟨x_nonneg, y_nonneg⟩ := And.intro (EuclideanCone.norm_nonneg x) (EuclideanCone.norm_nonneg y)
  have split : (A.pairing u).pair y x =
      A.lattices.pair others y (·.nnord u • x) + A.lattices.pair S y (·.nnord u • x) :=
    (A.pair_eq_of_subset le_sdiff_sup ..).trans (sum_union sdiff_disjoint)
  have small := calc -A.lattices.pair others y (·.nnord u • x)
    _ ≤ ∑ 𝔭 ∈ others, 𝔭.normalizedLogNorm * 𝔭.nnord m * (‖x‖ * ‖y‖) := by
        rw [GlobalLattices.pair, ← sum_neg_distrib]
        gcongr with 𝔭 mem
        have pos := 𝔭.normalizedLogNorm_pos
        grw [← mul_neg, neg_le_abs, BusemannPairing.abs_pair_le, EuclideanCone.norm_smul,
          le 𝔭 (mem_sdiff.1 mem).2]
        exact le_of_eq (by ring)
    _ ≤ meanLogAbs (m : K) * (‖x‖ * ‖y‖) := by
        rw [meanLogAbs_eq_sum_of_subset (subset_union_right (s₁ := others)), sum_mul]
        exact sum_le_sum_of_subset_of_nonneg subset_union_left fun 𝔭 _ _ => by
          positivity [𝔭.normalizedLogNorm_pos]
  linarith

theorem pair_translate_le {ν h : ℝ} (m_le : meanLogAbs (m : K) ≤ h)
    (near : |meanLogAbs (u : K) - ν| ≤ h) {w z : A.M.Filtration} {ρ R : ℕ}
    (hw : w.HasIntegerJumps ρ) (hz : z.HasIntegerJumps R) :
    A.lattices.pair S (w.translate ρ) (·.nnord u • z.translate (-R)) +
      ν * (R * w.mean + ρ * (R - z.mean)) ≤ (A.pairing u).pair w z + 7 * ρ * h * R := by
  set X := R * w.mean + ρ * (R - z.mean)
  have norm_le {y : A.M.Filtration} {R : ℕ} (hy : y.HasIntegerJumps R) {t : ℝ} (ht : |t| = R) :
      ‖y.translate t‖ ≤ 2 * R := by
    grw [← coneAdd_const, norm_coneAdd_le, norm_const, hy.isBounded.norm_le R.cast_nonneg, ht]
    simp [two_mul]
  have others : meanLogAbs (m : K) * (‖z.translate (-R)‖ * ‖w.translate ρ‖) ≤
      h * (2 * R * (2 * ρ)) := by
    grw [← m_le, ← norm_le hw (Nat.abs_cast _), ← norm_le hz (t := -R) (by simp)]
    all_goals positivity [meanLogAbs_nonneg m, EuclideanCone.norm_nonneg (w.translate ρ)]
  have shift : (A.pairing u).pair (w.translate ρ) (z.translate (-R)) =
      (A.pairing u).pair w z - meanLogAbs (u : K) * X := by
    simpa using A.pair_translate_smul_translate u 1 w z ρ R
  have error : |(meanLogAbs (u : K) - ν) * X| ≤ h * (3 * ρ * R) := by
    grw [abs_mul, near, abs_add_le, abs_mul, abs_mul, abs_sub, hw.abs_mean_le A.M.val_top_unit,
      hz.abs_mean_le A.M.val_top_unit, Nat.abs_cast, Nat.abs_cast]
    · exact le_of_eq (by ring)
    all_goals exact (abs_nonneg _).trans near
  linear_combination A.pair_le_pair_add le (w.translate ρ) (z.translate (-R)) + others + shift +
    neg_le_of_abs_le error

end AdelicModel
