import Gln.ForMathlib.Topology.Ultralimit
import Gln.GaussianModel.AbcAndZeta.Model.Gaussian.Rank.Defs
import Gln.GaussianModel.AbcAndZeta.Model.Gaussian.Rank.MatrixLayout

open Filter Finset Tensor Real Matrix Topology Discrete Discrete.PartitionProfile
open Fintype (card)
open scoped NNReal

noncomputable section

namespace Gaussian

open Label Layout

variable {K O κ κ' ι ι' J : Type} [CommRing K] [ValuedDomainWithHeight K] [CommRing O] [Fintype κ]
  [Fintype κ'] [Fintype ι] [Fintype ι'] [Fintype J] {F : GeodesicFunctional K} {σ : ValuedPoint O}
  (G : Stage → F.WithRates σ) (b : κ → PartitionProfile × ℝ) (a : ι → PartitionProfile × ℝ)
  (m : Matrix κ ι O)

def arrayRank : ℝ := limUnder stageUltrafilter₂ fun S => arraySize S b a m (G S)

abbrev HasArrayRank (y : ℝ) : Prop := Tendsto (fun S => arraySize S b a m (G S)) stageUltrafilter₂ (𝓝 y)

variable {G b a m} {y y' : ℝ}

theorem exists_hasArrayRank_of_le {f} (hf : Tendsto f stageUltrafilter₂ (𝓝 y))
    (le : ∀ᶠ S in stageUltrafilter₂, arraySize S b a m (G S) ≤ f S) : ∃ z ≤ y, HasArrayRank G b a m z :=
  have bounded : ∀ᶠ S in stageUltrafilter₂, ‖arraySize S b a m (G S)‖ ≤ y + 1 := by
    filter_upwards [le, hf.eventually_le_const (lt_add_one y)] with S le near
    grw [norm_of_nonneg (arraySize_nonneg ..), le, near]
  have limit := Ultrafilter.tendsto_limUnder_of_norm_le _ bounded
  ⟨_, le_of_tendsto_of_tendsto limit hf le, limit⟩

theorem arrayRank_le : (∃ z ≤ y, HasArrayRank G b a m z) → arrayRank G b a m ≤ y
  | ⟨_, le, limit⟩ => limit.limUnder_eq.trans_le le

theorem HasArrayRank.convex [F.IsHomogeneous] {θ θ' : ℝ} {g g' b b' a a'}
    (h : HasArrayRank G (frames g b) (frames g' a) m y)
    (h' : HasArrayRank G (frames g b') (frames g' a') m y') (hθ : 0 ≤ θ) (hθ' : 0 ≤ θ')
    (add_eq : θ + θ' = 1) : ∃ z ≤ θ * y + θ' * y',
      HasArrayRank G (frames g (θ • b + θ' • b')) (frames g' (θ • a + θ' • a')) m z := by
  have weight (g a a') : ∀ᶠ S in stageUltrafilter₂, logWeight S F (frame g (θ • a + θ' • a')) =
      logWeight S F (frame g a) * θ + logWeight S F (frame g a') * θ' := by
    obtain ⟨u, C, eq⟩ := exists_eventually_logWeight_eq F
    filter_upwards [eq g a, eq g a', eq g (θ • a + θ' • a')] with S left right mean
    let ℓ (a : (Site →₀ ℝ) × ℝ) := a.2 - u S * ∑ n : S.sites, a.1 n * log n.1.1
    have linear : ℓ (θ • a + θ' • a') = θ * ℓ a + θ' * ℓ a' := by
      simp [ℓ, add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
      ring
    rw [left, right, mean]
    linear_combination linear + C S * add_eq
  refine exists_hasArrayRank_of_le ((h.const_mul θ).add (h'.const_mul θ')) ?_
  filter_upwards [eventually_meanRefines g hθ hθ' add_eq b b',
    eventually_meanRefines g' hθ hθ' add_eq a a',
    eventually_all.2 fun k => weight (g k) (b k) (b' k),
    eventually_all.2 fun i => weight (g' i) (a i) (a' i)] with S rows columns hb ha
  set b'' := θ • b + θ' • b'
  set a'' := θ • a + θ' • a'
  let Z (b a) := arraySize S (frames g b) (frames g' a) m (G S)
  suffices geometric : Z b'' a'' ≤ Z b a ^ θ * Z b' a' ^ θ' from
    geometric.trans (geom_mean_le_arith_mean2_weighted hθ hθ' (by bound) (by bound) add_eq)
  refine arraySize_le_of_blockSize_le m _ (by bound) fun n x => ?_
  let w (b a) := blockWeight F (frames g b) (frames g' a) x
  let z (b a) := (blockLayout (frames g b) (frames g' a) x).size (G S).1 (σ.hom ∘ blockCoeff x m)
  have affine : w b'' a'' = w b a ^ θ * w b' a' ^ θ' := by
    simp only [w, blockWeight, ← exp_mul, ← exp_add, sum_mul, ← sum_add_distrib]
    congr! 2 with l
    simp only [frames, b'', a'', Pi.add_apply, Pi.smul_apply, hb, ha]
    ring
  have logConvex : z b'' a'' ≤ z b a ^ θ * z b' a' ^ θ' := by
    let L (b a) := arrayLayout S (frames g b) (frames g' a)
    have mean : (L b a).MeanRefines (L b' a') (L b'' a'') θ θ' :=
      ((rows _).comap _ inf_le_left inf_le_left).commonRefinement
        ((columns _).comap _ inf_le_right inf_le_right)
    exact size_le_rpow_mul_rpow _ hθ hθ' add_eq ((mean.pow n).comap _ le_rfl le_rfl)
  have block (b a) : w b a * z b a ≤ Z b a ^ n := blockSize_le_pow ..
  calc w b'' a'' * z b'' a'' ≤ w b a ^ θ * w b' a' ^ θ' * (z b a ^ θ * z b' a' ^ θ') := by
        grw [affine, logConvex]
    _ = (w b a * z b a) ^ θ * (w b' a' * z b' a') ^ θ' := by
        rw [mul_mul_mul_comm, ← mul_rpow, ← mul_rpow] <;> bound
    _ ≤ (Z b a ^ n) ^ θ * (Z b' a' ^ n) ^ θ' := by grw [block, block] <;> bound
    _ = (Z b a ^ θ * Z b' a' ^ θ') ^ n := by rw [mul_pow, rpow_pow_comm, rpow_pow_comm] <;> bound

omit [Fintype κ] [Fintype ι] in
theorem _root_.Matrix.RespectsLabels.respectsLabelsAt (h : m.RespectsLabels a b) :
    m.RespectsLabelsAt σ b a := fun k i ne => (h k i ne).imp_right fun lower => by
  grw [mem_integers.1 (σ.mem_integers _), one_mul, lower]

variable [F.IsHomogeneous]

theorem HasArrayRank.mul_mul (h : HasArrayRank G b a m y) {b' a'} {p : Matrix κ' κ O}
    {q : Matrix ι ι' O} (hp : pᵀ.RespectsLabelsAt σ b b') (hq : q.RespectsLabelsAt σ a a') :
    ∃ z ≤ y, HasArrayRank G b' a' (p * m * q) z := by
  have free {E o} (short : Tendsto E stageUltrafilter₂ (𝓝 {o})) (d) :
      Tendsto (fun S => exp (F.ghzRateOn (E S) * d)) stageUltrafilter₂ (𝓝 1) := by
    simpa using (((F.continuous_ghzRateOn.tendsto _).comp short).mul_const d).rexp
  let cost (S : Stage) (o) (n : ℕ) := exp (F.ghzRateOn (S.side o) * log n)
  have le (S) : arraySize S b' a' (p * m * q) (G S) ≤
      arraySize S b a m (G S) * cost S S.columnStart (card ι') * cost S S.rowStart (card κ') := by
    grw [Matrix.mul_assoc, arraySize_mul_le _ _ hp, ← arraySize_transpose, transpose_mul,
      arraySize_mul_le _ _ (p := qᵀ) hq, arraySize_transpose]
  refine exists_hasArrayRank_of_le ?_ (.of_forall le)
  simpa using (h.mul (free tendsto_sides.snd_nhds _)).mul (free tendsto_sides.fst_nhds _)

variable [F.IsCurved]

variable (F) in
theorem tendsto_rpow_sum {f : J → Stage → ℝ} {y : J → ℝ}
    (h : ∀ j, Tendsto (f j) stageUltrafilter₂ (𝓝 (y j))) :
    Tendsto (fun S => (∑ j, f j S ^ (F.ghzRateOn S.sides)⁻¹) ^ F.ghzRateOn S.sides) stageUltrafilter₂
      (𝓝 (∑ j, y j)) := by
  have one := tendsto_ghzRateOn_sides F
  simpa using (tendsto_finsetSum _ fun j _ => (h j).rpow (one.inv₀ one_ne_zero) (by simp)).rpow one
    (.inr one_pos)

theorem HasArrayRank.sum {m : J → Matrix κ ι O} {y : J → ℝ}
    (h : ∀ j, HasArrayRank G b a (m j) (y j)) :
    ∃ z ≤ ∑ j, y j, HasArrayRank G b a (∑ j, m j) z := by
  refine exists_hasArrayRank_of_le (tendsto_rpow_sum F h)
    (((tendsto_ghzRateOn_sides F).eventually_const_lt one_pos).mono fun S pos => ?_)
  have coeff : arrayCoeff S F σ b a (∑ j, m j) = ∑ j, arrayCoeff S F σ b a (m j) := by
    simp [funext_iff, arrayCoeff, Matrix.sum_apply, mul_sum]
  simpa [arraySize, coeff, (G S).2] using
    size_sum_le (G S).1 (L := arrayLayout S b a) (by rwa [(G S).2]) _

theorem hasArrayRank_frame (g η ξ β α) : HasArrayRank G (fun _ : Unit => frame g (η, β))
    (fun _ : Unit => frame g (ξ, α)) 1 (laplace (ξ - η, α + β)) := by
  have squares : siteVariance (ξ - η) / 2 = ∑ n ∈ (ξ - η).support, (η n - ξ n) ^ 2 / 2 * log n.1 :=
    (sum_div ..).trans (sum_congr rfl fun _ _ => by simp; ring)
  rw [laplace, squares]
  refine .congr' ?_
    ((tendsto_finsetSum _ fun _ _ => (tendsto_netRate F ..).mul_const _).const_add _).rexp
  filter_upwards [tendsto_sites.snd.eventually_ge_atTop (ξ - η).support,
    eventually_entrySize_eq σ.Ω g η ξ, eventually_entrySize_eq K g η η,
    eventually_entrySize_eq K g ξ ξ] with S inside entry row column
  let E (η ξ : Site →₀ ℝ) :=
    S.count * ∑ n : S.sites, F.ghzRateOn (S.edgesUntil (η n) (ξ n)) * log n.1.1
  calc _ = exp (α + β + ∑ n : S.sites, S.netRate F (η n) (ξ n) * log n.1.1) := by
        rw [sum_subset inside (by simp +contextual [Stage.netRate, sub_eq_zero]),
          ← sum_coe_sort S.sites]
    _ = exp (β - E η η / 2 + (α - E ξ ξ / 2) + E η ξ) := by
        simp only [E, Stage.netRate, mul_assoc, sub_mul, div_mul_eq_mul_div, add_mul, ← mul_sum,
          sum_sub_distrib, ← sum_div, sum_add_distrib]
        ring_nf
    _ = exp (logWeight S F (frame g (η, β)) + logWeight S F (frame g (ξ, α))) *
          entrySize S (G S).1 (g • ofCoeffs η) (g • ofCoeffs ξ) := by
        simp only [E, logWeight, frame, entry, row, column, (G S).2, log_exp, exp_add]
    _ = _ := by
        rw [← σ.abv_realPower, ← size_smul, arraySize]
        exact congrArg _ (by simp [funext_iff, arrayCoeff])

theorem tendsto_arraySize : HasArrayRank G b a m (arrayRank G b a m) := by
  classical
  let one : Matrix Unit Unit O := 1
  have pair (x y) : ∃ z, HasArrayRank G (fun _ => x) (fun _ => y) one z := by
    obtain ⟨g, ⟨η, β⟩, rfl⟩ := exists_frame x
    obtain ⟨g', ⟨ξ, α⟩, rfl⟩ := exists_frame y
    have left := hasArrayRank_frame (G := G) g ((2 : ℝ) • η) 0 β α
    have right := hasArrayRank_frame (G := G) g' 0 ((2 : ℝ) • ξ) β α
    rw [frame_zero, ← frame_zero g'] at left
    rw [frame_zero, ← frame_zero g] at right
    obtain ⟨z, -, limit⟩ := left.convex (g := fun _ => g) (g' := fun _ => g') right
      one_half_pos.le one_half_pos.le (add_halves 1)
    exact ⟨z, by simpa [frames.eq_unfold, ← two_mul] using limit⟩
  have entry (k i) :
      ∃ z, HasArrayRank G b a (single k () (1 : O) * one * single () i (m k i)) z := by
    obtain ⟨_, limit⟩ := pair (b k) (a i)
    refine (limit.mul_mul ?_ ?_).imp fun _ => And.right <;>
      exact RespectsLabels.respectsLabelsAt (by simp +contextual [RespectsLabels, single_apply])
  choose y entry using entry
  obtain ⟨z, -, limit⟩ := HasArrayRank.sum fun x : κ × ι => entry x.1 x.2
  exact tendsto_nhds_limUnder
    ⟨z, by simpa [one, Fintype.sum_prod_type, ← matrix_eq_sum_single] using limit⟩

variable (G)

def profileRank : GaussianRank O where
  rank := arrayRank G
  rank_mul_mul_le _ _ _ hp hq :=
    arrayRank_le (tendsto_arraySize.mul_mul hp.respectsLabelsAt hq.respectsLabelsAt)
  rank_sum_le _ _ _ := arrayRank_le (HasArrayRank.sum fun _ => tendsto_arraySize)
  sum_le_rank b a m d d' n triangular := by
    refine le_of_tendsto_of_tendsto (tendsto_rpow_sum F fun _ => tendsto_arraySize)
      tendsto_arraySize
      (((tendsto_ghzRateOn_sides F).eventually_const_lt one_pos).mono fun S pos => ?_)
    let L := arrayLayout S b a
    have rows (p) (hp : p ∈ S.side _) : L.partitionAt p ≤ .ker (d ·.1) :=
      fun _ _ same => congrArg d (same.1 hp).1
    have columns (p) (hp : p ∈ S.side _) : L.partitionAt p ≤ .ker (d' ·.2.1) :=
      fun _ _ same => congrArg d' (same.2 hp).1
    have le := rpow_sum_le_size_of_triangular (G S).1 (μ := arrayCoeff S F σ b a m)
      (rows _ start_mem_edge) (columns _ start_mem_edge) (fun p => .imp (rows p) (columns p)) n
      (fun s ne => triangular _ _ (ne_zero_of_map (right_ne_zero_of_mul ne))) (by rwa [(G S).2])
    unfold arraySize arrayCoeff at *
    simpa [apply_ite σ.hom, (G S).2, L, Stage.sides] using le
  convexOn_prod _ _ _ := ⟨convex_univ, fun _ _ _ _ _ _ hθ hθ' add_eq =>
    arrayRank_le (tendsto_arraySize.convex tendsto_arraySize hθ hθ' add_eq)⟩
  rank_frame_one _ _ _ := (hasArrayRank_frame ..).limUnder_eq
  rank_localPerm_smul g _ _ _ := by
    refine (tendsto_arraySize.congr' ?_).limUnder_eq
    filter_upwards [tendsto_sites.snd.eventually g.eventually_mem_localPermsOn] with _ hg
    exact (arraySize_smul _ _ hg).symm

theorem hasOrderGE_profileRank (t : ℝ≥0) {a : O} {e : ℝ}
    (size : a ≠ 0 → abv σ.Ω (σ.hom a) ≤ exp (-(t * e))) :
    HasOrderGE ((profileRank G).dilationSlope t) a e := by
  let one : Matrix Unit Unit O := 1
  let v := (a • one).bordered
  let p : Unit → PartitionProfile × ℝ := fun _ => (0, -e)
  let p' : Unit ⊕ Unit → PartitionProfile × ℝ := Sum.elim 0 p
  suffices ranks : arrayRank G 0 (t • p') v = arrayRank G 0 (t • p) one by
    simp only [HasOrderGE, GaussianRank.dilationSlope]
    congr 2
  have lower : arrayRank G 0 (t • p) one ≤ arrayRank G 0 (t • p') v :=
    (profileRank G).rank_submatrix_le 0 (t • p') v id .inr (columns := by simp [p'])
  refine le_antisymm ?_ lower
  have rows : oneᵀ.RespectsLabelsAt σ 0 0 := by simp [one, RespectsLabelsAt]
  have columns : v.RespectsLabelsAt σ (t • p) (t • p') := by
    simpa [v, one, p, p', RespectsLabelsAt] using! size
  calc arrayRank G 0 (t • p') v = arrayRank G 0 (t • p') (one * one * v) := by simp [one]
    _ ≤ arrayRank G 0 (t • p) one := arrayRank_le (tendsto_arraySize.mul_mul rows columns)

end Gaussian
