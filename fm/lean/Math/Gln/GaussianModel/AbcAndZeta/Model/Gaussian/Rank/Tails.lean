import Gln.GaussianModel.AbcAndZeta.Model.Gaussian.Rank.DilationSlope
later_mathlib

open Filter Topology Real Discrete Set Matrix Gaussian.Label
open scoped NNReal

noncomputable section

namespace Gaussian.GaussianRank

variable {K κ κ' ι ι' : Type} [Field K] [Fintype κ] [Fintype κ'] [Fintype ι] [Fintype ι']
    (N : GaussianRank K)
  (b : κ → PartitionProfile × ℝ) (a : ι → PartitionProfile × ℝ)

abbrev rankOnes : ℝ := N.rank b a (.of fun _ _ => 1)

variable {b a} in
theorem rankOnes_mono {b' : κ' → _} {a' : ι' → _} (rows : ∀ k', ∃ k, b' k' ≤ b k)
    (columns : ∀ i', ∃ i, a' i' ≤ a i) : N.rankOnes b' a' ≤ N.rankOnes b a := by
  choose e rows using rows
  choose f columns using columns
  exact N.rank_submatrix_le b a (.of fun _ _ => 1) e f rows columns

local notation "o" => (0 : Unit → PartitionProfile × ℝ)

theorem mul_sub_le_rankOnes_smul_sub {δ : ℝ≥0} (le_one : δ ≤ 1) :
    δ * (N.rankOnes b (Sum.elim o a) - N.rankOnes b a) ≤
      N.rankOnes b (Sum.elim o (δ • a)) - N.rankOnes b (δ • a) := by
  have triangle : N.rankOnes b (δ • a) + N.rankOnes b (Sum.elim o a) ≤
      N.rankOnes b (Sum.elim o (δ • a)) + N.rankOnes b (Sum.elim a (δ • a)) := by
    convert N.add_rank_fromCols_le b o a (.of 1) (δ • a) (.of 1) _ <;> simp [← Matrix.ext_iff]
  have convex := calc N.rankOnes b (Sum.elim a (δ • a))
    _ ≤ (1 - δ) * N.rankOnes b (Sum.elim a 0) + δ * N.rankOnes b (Sum.elim a a) :=
        N.rank_smul_le le_one ..
    _ ≤ (1 - δ) * N.rankOnes b (Sum.elim o a) + δ * N.rankOnes b a := by
        gcongr
        · simpa
        all_goals exact N.rankOnes_mono (⟨·, le_rfl⟩) (by simp; grind)
  linarith

variable (g : LocalPerm)

local notation "⟦" p "⟧" => fun _ : Unit => frame g p

theorem add_le_rankOnes_add (r y) :
    let E (p q : (Site →₀ ℝ) × ℝ) := laplace (q.1 - p.1, q.2 + p.2)
    E 0 y + 2 * E ((1 / 2 : ℝ) • r) ((1 / 2 : ℝ) • y) ≤
      N.rankOnes o (Sum.elim ⟦y⟧ o) + 2 * E ((1 / 2 : ℝ) • r) y + E r y := by
  intro E
  have entry (p q) : N.rankOnes ⟦p⟧ ⟦q⟧ = E p q :=
    (congrArg _ (Matrix.ext (by simp))).trans (N.rank_frame_one g p q)
  let R (s : ℝ) := N.rankOnes (Sum.elim ⟦0⟧ ⟦s • r⟧) (Sum.elim ⟦y⟧ ⟦s • y⟧)
  have convex : R (1 / 2) ≤ 1 / 2 * R 0 + 1 / 2 * R 1 := by
    let z (s : ℝ) : (Unit ⊕ Unit → _) × (Unit ⊕ Unit → _) :=
      (Sum.elim 0 fun _ => s • r, Sum.elim (fun _ => y) fun _ => s • y)
    have eq (s) : R s = N.rankOnes (frame g ∘ (z s).1) (frame g ∘ (z s).2) := by
      simp [R, z, Sum.comp_elim, Function.comp_def (α := Unit)]
    have mean : z (1 / 2) = (1 / 2 : ℝ) • z 0 + (1 / 2 : ℝ) • z 1 := by
      norm_num [z, funext_iff, ← add_smul]
    rw [eq, eq, eq, mean]
    exact (N.convexOn_prod (fun _ => g) (fun _ => g) _).2 trivial trivial one_half_pos.le
      one_half_pos.le (add_halves 1)
  have start : R 0 ≤ N.rankOnes o (Sum.elim ⟦y⟧ o) := N.rankOnes_mono (by simp) (by simp)
  have middle (s) : E 0 y + E (s • r) (s • y) ≤ R s + E (s • r) y := by
    rw [← entry, ← entry, ← entry]
    convert N.add_le_rank_fromBlocks_add _ _ _ _ _ _ (.of 1) _
    simp [← Matrix.ext_iff]
  have last := calc R 1
    _ ≤ N.rankOnes (Sum.elim ⟦0⟧ ⟦r⟧) ⟦y⟧ := N.rankOnes_mono (by simp) (by simp)
    _ ≤ E 0 y + E r y := by
        simpa [E, Sum.comp_elim, Function.comp_def (α := Unit)] using!
          N.rank_const_le g (Sum.elim (0 : Unit → _) fun _ : Unit => r) y _
  linarith [middle (1 / 2)]

theorem le_pairDegree_sub {ξ} (variance : siteVariance ξ = 4) {δ : ℝ≥0} (hδ : δ ∈ Ioc 0 1) :
    let M (h) := pairDegree (N.dilationSlope δ) (frame g (ξ, 1)) (0, h)
    exp (-7) ≤ M 0 - M (-7) := by
  intro M
  let A (h : ℝ) := frame g ∘ Sum.elim (fun _ : Unit => (ξ, 1)) fun _ : Unit => (0, h)
  let E (s d t h : ℝ) := laplace (t • ξ - s • ξ, h + d)
  have entry (s d t h) : E s d t h = exp (h + d + 2 * (t - s) ^ 2) := by
    simp [E, laplace, ← sub_smul, variance]
    ring
  have high := calc exp 3 + 2 * exp (-5)
    _ = E 0 0 1 1 + 2 * E (3 / 2) (-15 / 2) (1 / 2) (1 / 2) := by norm_num [entry]
    _ ≤ N.rankOnes o (A 0) + 2 * E (3 / 2) (-15 / 2) 1 1 + E 3 (-15) 1 1 := by
        have labels : A 0 = Sum.elim ⟦(ξ, 1)⟧ o := by simp [A, funext_iff]
        simpa [E, labels, smul_smul, div_eq_inv_mul] using
          N.add_le_rankOnes_add g ((3 : ℝ) • ξ, -15) (ξ, 1)
    _ = N.rankOnes o (A 0) + 2 * exp (-6) + exp (-6) := by norm_num [entry]
  have low := calc N.rankOnes o (A (-7))
    _ ≤ laplace (ξ, 1) + laplace (0, -7) := (N.rank_zero_le _ (fun _ => g) _).trans_eq (by simp)
    _ = exp 3 + exp (-7) := by norm_num [laplace.eq_def (ξ, 1), variance]
  have slope (h) : M h = (N.rankOnes o (δ • A h) - 1) / δ := by
    have row : (1 : Matrix Unit Unit K).bordered = .of fun _ _ => 1 := by simp [← Matrix.ext_iff]
    have labels : A h = Sum.elim ⟦(ξ, 1)⟧ fun _ => (0, h) := by simp [A, funext_iff]
    simp only [M, pairDegree, dilationSlope, row, labels, Fintype.card_unique, Nat.cast_one]
  calc exp (-7) ≤ 2 * exp (-5) - 3 * exp (-6) - exp (-7) := by
        have double {s t : ℝ} (eq : t = 1 + s) : 2 * exp s ≤ exp t := by
          grw [eq, exp_add, ← exp_one_gt_two]
        have first : 2 * exp (-6) ≤ exp (-5) := double (by norm_num)
        have second : 2 * exp (-7) ≤ exp (-6) := double (by norm_num)
        linarith
    _ ≤ N.rankOnes o (A 0) - N.rankOnes o (A (-7)) := by linarith
    _ ≤ N.rankOnes o (Sum.elim o (A (-7))) - N.rankOnes o (A (-7)) := by
        gcongr
        exact N.rankOnes_mono (by simp) (by simp [A, Label.le_iff])
    _ ≤ (N.rankOnes o (Sum.elim o (δ • A (-7))) - N.rankOnes o (δ • A (-7))) / δ :=
        (le_div_iff₀' (mod_cast hδ.1)).2 (N.mul_sub_le_rankOnes_smul_sub _ _ hδ.2)
    _ ≤ (N.rankOnes o (δ • A 0) - N.rankOnes o (δ • A (-7))) / δ := by
        gcongr
        exact N.rankOnes_mono (by simp) (by simp [A, Label.le_iff, NNReal.smul_def])
    _ = M 0 - M (-7) := by rw [slope, slope, ← sub_div, sub_sub_sub_cancel_right]

theorem isGaussianDegree_meanDilationSlope {I : Type*} {l : Filter I} {μ}
    (hμ : l.IsGeneralizedLimit μ) {t} {N : I → GaussianRank K}
    (small : Tendsto (fun i => (N i, t i)) l (.curry ⊤ (𝓝[>] 0)))
    (convex : IsConvexDegree (meanDilationSlope μ t N)) :
    IsGaussianDegree (meanDilationSlope μ t N) := by
  have ht : Tendsto t l (𝓝[>] 0) := (tendsto_snd.mono_left curry_le_prod).comp small
  have inside : ∀ᶠ i in l, t i ∈ Ioc 0 1 := ht.eventually (Ioc_mem_nhdsGT one_pos)
  let slope (p q i) := pairDegree ((N i).dilationSlope (t i)) p q
  have bounded (p q) : l.BoundedAtFilter (slope p q) :=
    boundedAtFilter_dilationSlope ht N (bordered_mulVec_surjective 1) _
  refine { convex with
    homogeneous hv c pos p := ?homogeneous
    pairDegree_zero_le g a := ?upper
    le_pairDegree_sub g ξ variance := ?lower }
  case homogeneous =>
    refine (hμ.apply_eq_of_tendsto_sub_zero ?_).trans (map_smul μ (c : ℝ) _)
    exact (Tendsto.curry (.of_forall (·.tendsto_dilationSlope_smul_sub p hv pos))).comp small
  case upper =>
    let c : Unit ⊕ Unit → _ := Sum.elim (fun _ => a) fun _ => (0, 0)
    have onto := bordered_mulVec_surjective (1 : Matrix Unit Unit K)
    calc _ = meanDilationSlope μ t N _ (frames (fun _ => g) c) :=
          congrArg _ (by simp [c, funext_iff, Prod.zero_eq_mk])
      _ ≤ ∑ k, laplace (c k) - Fintype.card Unit :=
          (hμ.mem_Icc (inside.mono fun i => (N i).dilationSlope_mem_Icc _ c onto)).2
      _ = laplace a := by simp [c]
  case lower =>
    calc _ = μ fun _ => exp (-7) := (hμ.map_const _).symm
      _ ≤ μ (slope (frame g (ξ, 1)) (0, 0) - slope (frame g (ξ, 1)) (0, -7)) :=
          hμ.mono (((bounded ..).sub (bounded ..)).sub (const_boundedAtFilter ..))
            (inside.mono fun i hi => (N i).le_pairDegree_sub g variance hi)
      _ = _ := map_sub ..

end Gaussian.GaussianRank
