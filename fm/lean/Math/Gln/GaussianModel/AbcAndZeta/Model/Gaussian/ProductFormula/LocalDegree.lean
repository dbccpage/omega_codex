import Gln.GaussianModel.AbcAndZeta.Model.Gaussian.ProductFormula.Rank
import Gln.GaussianModel.AbcAndZeta.Model.Gaussian.Rank.Tails

open Finset Real Filter Topology NumberField IsDedekindDomain Discrete

noncomputable section

namespace Gaussian

theorem exists_sum_exp_lt {ρ κ : Type} [Fintype ρ] [Fintype κ] {a : ρ → κ → ℝ} {h : ρ → ℝ}
    (ha : ∀ j i, 0 ≤ a j i) (rows : ∀ j, ∑ i, a j i ≤ exp (h j)) {η : ℝ} (hη : 0 < η) :
    ∃ c : κ → ℝ, (∀ i, ∑ j, a j i / exp (h j) ≤ exp (c i)) ∧
      ∑ i, exp (c i) < Fintype.card ρ + η := by
  let σ (i) := ∑ j, a j i / exp (h j)
  have total : ∑ i, σ i ≤ Fintype.card ρ := by
    simpa [σ, sum_comm (γ := κ), ← sum_div] using
      sum_le_sum (s := univ) fun j _ => (div_le_one (exp_pos _)).2 (rows j)
  obtain ⟨ε, hε, small⟩ := exists_pos_mul_lt hη (Fintype.card κ)
  have pos (i) : 0 < σ i + ε := add_pos_of_nonneg_of_pos (sum_nonneg fun j _ => by bound) hε
  refine ⟨(log <| σ · + ε), fun i => by simp [exp_log, pos, σ, hε.le], ?_⟩
  simpa [exp_log, pos, sum_add_distrib] using add_lt_add_of_le_of_lt total small

theorem eventually_sum_exp_mul_lt {ρ : Type} [Fintype ρ] {h : ρ → ℝ} {B : ℝ} (lt : ∑ j, h j < B) :
    ∀ᶠ δ in 𝓝[>] 0, ∑ j, exp (δ * h j) < Fintype.card ρ + δ * B := by
  have deriv : HasDerivAt (fun δ => ∑ j, exp (δ * h j)) (∑ j, h j) 0 := by
    simpa using HasDerivAt.fun_sum (u := univ) fun j _ => (hasDerivAt_mul_const (x := 0) (h j)).exp
  filter_upwards [deriv.tendsto_slope_zero_right.eventually_lt_const lt, self_mem_nhdsWithin]
    with δ slope (pos : 0 < δ)
  simpa [inv_mul_lt_iff₀ pos, sub_lt_iff_lt_add'] using slope

open GaussianRank Label

variable {K ρ κ : Type} [Field K] [NumberField K] [Fintype ρ] [Fintype κ]
  (𝔭 : HeightOneSpectrum (𝓞 K)) (P : Finset (HeightOneSpectrum (𝓞 K))) (v : Matrix ρ κ (𝓞 K))
  (p : κ → PartitionProfile × ℝ)

namespace RankFamily

variable (K) in
def smallScaleFilter : Filter (RankFamily K) :=
  (Filter.curry ⊤ (𝓝[>] 0)).comap fun i => (i.rank, i.scale)

theorem tendsto_scale : Tendsto scale (smallScaleFilter K) (𝓝[>] 0) :=
  (tendsto_snd.mono_left curry_le_prod).comp tendsto_comap

theorem tendsto_rotate (a) : Tendsto (rotate a) (smallScaleFilter K) (smallScaleFilter K) :=
  have pairs : Tendsto (Prod.map (GaussianRank.rotate · a) id) (.curry ⊤ (𝓝[>] 0))
      (.curry ⊤ (𝓝[>] (0 : NNReal))) := fun _ mem _ => mem _
  tendsto_comap_iff.2 (pairs.comp tendsto_comap)

def defect : RankFamily K → ℝ :=
  (fun i => i.rank.dilationSlope i.scale (v.mapAlgebraMap K) p) - fun i =>
    (i.rankAt 𝔭).dilationSlope i.scale (v.mapAlgebraMap _) p

def hadamardSlack : RankFamily K → ℝ :=
  (fun _ => ∑ j, log (v.rowNorm j)) - ∑ 𝔭 ∈ P, 𝔭.normalizedLogNorm • defect 𝔭 v p

theorem hadamardSlack_comp_rotate (a) :
    hadamardSlack P v p ∘ rotate a = hadamardSlack P v (Prod.map (.rotate a) id ∘ p) := by
  ext i
  simp [hadamardSlack, defect, rotate, dilationSlope_rotate]

theorem hadamardSlack_fromBlocks {ρ' κ' : Type} [Fintype ρ'] [Fintype κ'] (v' : Matrix ρ' κ' (𝓞 K))
    (p') :
    hadamardSlack P (.fromBlocks v 0 0 v')
    (Sum.elim p p') = hadamardSlack P v p + hadamardSlack P v' p' := by
  ext i
  simp [hadamardSlack, defect, Matrix.fromBlocks_map, dilationSlope_fromBlocks,
    Matrix.rowNorm, house, mul_sub, mul_add, sum_add_distrib]
  ring

variable {P v}

theorem hadamardSlack_le {Q} (subset : P ⊆ Q) :
    hadamardSlack Q v p ≤ hadamardSlack P v p := fun i => by
  simpa [hadamardSlack, sub_add] using! sum_le_sum_of_subset_of_nonneg subset fun 𝔭 _ _ =>
    mul_nonneg 𝔭.normalizedLogNorm_pos.le (sub_nonneg.2 (i.dilationSlope_le 𝔭 v p))

theorem hadamardSlack_one_le : hadamardSlack P (1 : Matrix Unit Unit _) 0 ≤ 0 := by
  simpa [hadamardSlack.eq_def ∅] using!
    hadamardSlack_le (v := (1 : Matrix Unit Unit _)) 0 (empty_subset P)

theorem boundedAtFilter_defect (hv : v.mulVec.Surjective) :
    (smallScaleFilter K).BoundedAtFilter (defect 𝔭 v p) :=
  (boundedAtFilter_dilationSlope tendsto_scale _ (v.mulVec_surjective_map _ hv) p).sub
    (boundedAtFilter_dilationSlope tendsto_scale _ (v.mulVec_surjective_map _ hv) p)

variable {p}

theorem frequently_lt_hadamardSlack [Nonempty ρ] (hv : v.mulVec.Surjective) (hP : P.Nonempty) :
    ∃ᶠ i in smallScaleFilter K, -1 < hadamardSlack P v p i := by
  let h (j) := log (v.rowNorm j)
  let B := ∑ j, h j + 4⁻¹
  have rows (j) : v.rowNorm j ≤ exp (h j) := le_exp_log _
  obtain ⟨c, columns, columns_lt⟩ : ∃ c : κ → ℝ,
      (∀ i, ∑ j, house (v j i : K) / exp (h j) ≤ exp (c i)) ∧
        ∑ i, exp (c i) < Fintype.card ρ + 4⁻¹ :=
    exists_sum_exp_lt (fun j i => house_nonneg (v j i : K)) rows (by simp)
  obtain ⟨δ, rows_lt, hδ⟩ : ∃ δ : ℝ, ∑ j, exp (δ * h j) < Fintype.card ρ + δ * B ∧ 0 < δ :=
    ((eventually_sum_exp_mul_lt (by simp [B])).and self_mem_nhdsWithin).exists
  obtain ⟨ε, hε, small⟩ : ∃ ε : ℝ, 0 < ε ∧ (∑ 𝔭 ∈ P, 𝔭.normalizedLogNorm) * ε < 4⁻¹ :=
    exists_pos_mul_lt (by simp) _
  obtain ⟨N, product⟩ := exists_gaussianRank_sum_loss_le K
  let m := v.mapAlgebraMap K
  let Z (d : ρ → ℝ) (e : κ → ℝ) (t : NNReal) :=
    N.rank (0, d ·) (fun i => ((t • p i).1, (t • p i).2 + e i)) m
  let z (t) := Z 0 0 t - ε * t
  have start : z 0 = Fintype.card ρ := by
    simpa [z, Z] using! N.rank_zero_zero (v.mulVec_surjective_map _ hv)
  have continuous (d e) : Continuous (Z d e) := N.continuous_rank_smul_add ..
  have near {f g : NNReal → ℝ} (lt : f 0 < g 0) (hf : Continuous f := by fun_prop)
      (hg : Continuous g := by fun_prop) : ∀ᶠ t in 𝓝[>] 0, f t < g t :=
    nhdsWithin_le_nhds (hf.continuousAt.eventually_lt hg.continuousAt lt)
  have z_pos : ∀ᶠ t in 𝓝[>] 0, 0 < z t := near (by simp [start, Fintype.card_pos])
  have rows_raised : ∀ᶠ t in 𝓝[>] 0, Z (δ • h) 0 t < z t + δ * B := near <| calc
    Z (δ • h) 0 0 ≤ ∑ j, exp (δ * h j) := by
      simpa [Z, Function.comp_def] using! N.rank_const_le 1 (0, δ * h ·) 0 m
    _ < z 0 + δ * B := by rwa [start]
  have columns_raised : ∀ᶠ t in 𝓝[>] 0, Z 0 c t < z t + 4⁻¹ := near <| calc
    Z 0 c 0 ≤ ∑ i, exp (c i) := by simpa [Z, frames.eq_unfold] using! N.rank_zero_le m 1 (0, c ·)
    _ < z 0 + 4⁻¹ := by rwa [start]
  suffices ∀ᶠ t in 𝓝[>] 0, ∃ i : RankFamily K, (i.rank, i.scale) = (N, t) ∧
      -1 < hadamardSlack P v p i from
    frequently_comap.2 ((frequently_curry_iff _).2 (frequently_top.2 ⟨N, this.frequently⟩))
  filter_upwards [self_mem_nhdsWithin, z_pos, rows_raised, columns_raised]
    with t (ht : 0 < t) z_pos rows_raised columns_raised
  have z_lt : z t < Z 0 0 t := sub_lt_self _ (by positivity)
  obtain ⟨i, eq, loss⟩ : ∃ i : RankFamily K, (i.rank, i.scale) = (N, t) ∧
      ∑ 𝔭 ∈ P, 𝔭.normalizedLogNorm * (z t - (i.rankAt 𝔭).rank 0 (t • p) (v.mapAlgebraMap _)) ≤
        t * (B + 2 * 4⁻¹) :=
    product hP ht hδ (by simp) rows columns ⟨z_pos, z_lt⟩ rows_raised columns_raised
  refine ⟨i, eq, ?_⟩
  obtain ⟨rank_eq, scale_eq⟩ := Prod.mk.inj eq
  have loss_eq (𝔭) : z t - (i.rankAt 𝔭).rank 0 (t • p) (v.mapAlgebraMap _) =
      t * (defect 𝔭 v p i - ε) := by
    have rank : Z 0 0 t = N.rank 0 (t • p) m :=
      congrArg (N.rank 0 · m) (funext fun _ => Prod.ext rfl (add_zero _))
    simp only [z, rank, defect, dilationSlope, Pi.sub_apply, rank_eq, scale_eq, m]
    field
  have defects : ∑ 𝔭 ∈ P, 𝔭.normalizedLogNorm * (defect 𝔭 v p i - ε) ≤ B + 2 * 4⁻¹ := by
    refine le_of_mul_le_mul_left ?_ (mod_cast ht : (0 : ℝ) < t)
    simpa only [loss_eq, mul_sum, mul_left_comm] using loss
  have slack : hadamardSlack P v p i =
      ∑ j, h j - ∑ 𝔭 ∈ P, 𝔭.normalizedLogNorm * defect 𝔭 v p i := by
    simp [hadamardSlack, h]
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, B] at defects
  linarith

variable (K) in
theorem exists_isGeneralizedLimit_hadamardSlack_nonneg :
    ∃ μ, (smallScaleFilter K).IsGeneralizedLimit μ ∧
    (∀ a f, (smallScaleFilter K).BoundedAtFilter f → μ (f ∘ rotate a) = μ f) ∧
    ∀ P ⦃ρ κ : Type⦄ [Fintype ρ] [Fintype κ] ⦃v : Matrix ρ κ (𝓞 K)⦄, v.mulVec.Surjective → ∀ p,
      0 ≤ μ (hadamardSlack P v p) := by
  classical
  have one : (1 : Matrix Unit Unit (𝓞 K)).mulVec.Surjective := (⟨·, Matrix.one_mulVec _⟩)
  let C : AddSubmonoid (RankFamily K → ℝ) :=
    { carrier := {c | ∃ (P : _) (ρ κ : Type) (_ : Fintype ρ) (_ : Fintype κ) (v : Matrix ρ κ (𝓞 K)) (p : _),
        v.mulVec.Surjective ∧ hadamardSlack P v p ≤ c}
      zero_mem' := ⟨∅, _, _, _, _, _, _, one, hadamardSlack_one_le⟩
      add_mem' := by
        rintro c c' ⟨P, _, _, _, _, v, p, hv, le⟩ ⟨Q, _, _, _, _, v', p', hv', le'⟩
        exact ⟨P ∪ Q, _, _, _, _, _, _, Matrix.mulVec_surjective_fromBlocks_zero₂₁ hv hv',
          (hadamardSlack_fromBlocks ..).trans_le <|
          add_le_add ((hadamardSlack_le p subset_union_left).trans le)
            ((hadamardSlack_le p' subset_union_right).trans le')⟩ }
  have frequently : ∀ c ∈ C, ∃ᶠ i in smallScaleFilter K, -1 < c i := by
    rintro c ⟨P, _, _, _, _, v, p, hv, le⟩
    let Q := insert (Classical.arbitrary _) P
    have more : hadamardSlack Q (.fromBlocks v 0 0 (1 : Matrix Unit Unit _))
        (Sum.elim p 0) ≤ c := by
      grw [hadamardSlack_fromBlocks, hadamardSlack_one_le, add_zero,
        hadamardSlack_le p (subset_insert ..), le]
    exact (frequently_lt_hadamardSlack (Matrix.mulVec_surjective_fromBlocks_zero₂₁ hv one)
      (insert_nonempty ..)).mono fun i lt => lt.trans_le (more i)
  have kept (a) : ∀ c ∈ C, c ∘ rotate a ∈ C := fun c ⟨P, _, _, _, _, v, p, hv, le⟩ =>
    ⟨P, _, _, _, _, v, _, hv, (hadamardSlack_comp_rotate P v p a).ge.trans fun _ => le _⟩
  obtain ⟨μ, hμ, nonneg, invariant⟩ :=
    Filter.exists_isGeneralizedLimit_nonneg_invariant rotate_comm tendsto_rotate C kept frequently
  refine ⟨μ, hμ, invariant, fun P _ _ _ _ v hv p => ?_⟩
  have bounded : (smallScaleFilter K).BoundedAtFilter (hadamardSlack P v p) :=
    (const_boundedAtFilter ..).sub <| ((smallScaleFilter K).boundedFilterSubmodule ℝ).sum_mem
      fun 𝔭 _ => Submodule.smul_mem _ _ (boundedAtFilter_defect 𝔭 p hv)
  exact nonneg _ ⟨P, _, _, _, _, v, p, hv, le_rfl⟩ bounded

end RankFamily

end Gaussian
