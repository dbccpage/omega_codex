import Gln.GaussianModel.Ramanujan.Pigeonhole.DistributionAmongFactors
import Gln.GaussianModel.MaassForms.HardSubspace.OrthogonalCopies.NearestFlag

noncomputable section
namespace Grand.Code
open GaussianFoundations GaussianFoundations.Flag Finset MeasureTheory Filter Topology
open RamanujanBound.Pigeon (moves)

variable {α σ : Type} [Lattice α] [BoundedOrder α] [RankLattice α] [Fintype σ] {x y z y' z' t : GaussianFoundations.Flag α} {P : α → Prop}

theorem d2_sq_le_of_excess_le {C : ℝ} (h : ∀ s t, t < s → exc (y' s) (z' t) + exc (z' s) (y' t) ≤ C * (exc (y s) (z t) + exc (z s) (y t))) :
    d2 y' z' ^ 2 ≤ C * d2 y z ^ 2 := by
  have (y z : GaussianFoundations.Flag α) : ∃ g : ℝ → ℝ, IntegrableOn g (.Ioi 0) ∧ d2 y z ^ 2 = 2 * (∫ a in .Ioi 0, g a) ∧
      ∀ a, Integrates (fun t => exc (y (t + a)) (z t) + exc (z (t + a)) (y t)) (g a) :=
    have k := integral_sq_eq (by fun_prop) (memLp_sub y z)
    ⟨_, k.1, (d2_sq_eq_integral y z).trans k.2, fun a =>
      ((integrates_excess_shift y z a).add (integrates_excess_shift z y a)).congr (fun _ => rfl) (by simp [integral_swap y z])⟩
  obtain ⟨⟨g, i, e, k⟩, g', i', e', k'⟩ := And.intro (this y z) (this y' z')
  rw [e, e', mul_left_comm, ← integral_const_mul C]
  exact mul_le_mul_of_nonneg_left (setIntegral_mono_on i' (i.const_mul C) measurableSet_Ioi fun a p =>
    (k' a).le ((k a).mul C) fun t => h _ _ (by simpa using p)) zero_le_two

theorem d2_le_of_le (l : x ≤ y) (l' : y ≤ z) : d2 x y ≤ d2 x z :=
  le_of_sq_le_sq ((d2_sq_le_of_excess_le (C := 1) fun s t h => by
    rw [excess_eq_zero₂.2 ((x.antitone h.le).trans (l t)), one_mul]; gcongr; exacts [exc_nonneg .., l' s]).trans_eq (one_mul _)) (by simp)

theorem continuous_moves (f : Map α α) : Continuous fun z : Sq α => moves f z.1 := by
  obtain ⟨C, h⟩ := f.bound
  have k (a b) : exc (f a) (f b) ≤ C * exc a b := (sub_le_sub_right (rk_mono (f.le_sup a b)) _).trans (h _ _ le_sup_right)
  refine continuous_id.dist (g := fun z : Sq α => ⟨z.1.map f⟩) (LipschitzWith.of_dist_le' (K := √C) fun y z => ?_).continuous
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt C.coe_nonneg]; exact d2_sq_le_of_excess_le fun _ _ _ => mul_add (C : ℝ) .. ▸ add_le_add (k ..) (k ..)

theorem moves_smul (f : Map α α) {c : ℝ} (h : 0 ≤ c) : moves f (c • y) = c * moves f y := by rw [moves, Flag.map_smul, d2_smul _ _ h, moves]

structure Enlarges (f : Map α α) : Prop where
  le (X) : X ≤ f X
  sup (X Y) : f (X ⊔ Y) = f X ⊔ f Y

def cost (f : σ → Map α α) (y z : GaussianFoundations.Flag α) : ℝ := d2 y z ^ 2 + 64 * ∑ i, moves (f i) z ^ 2

structure IsProximalFlag (P : α → Prop) (f : σ → Map α α) (y z : GaussianFoundations.Flag α) : Prop where
  mem : z.In P
  le {x : GaussianFoundations.Flag α} : x.In P → cost f y z + d2 z x ^ 2 ≤ cost f y x

variable {f : σ → Map α α}

theorem IsProximalFlag.d2_le (h : IsProximalFlag P f y z) (k : IsProximalFlag P f y' z') : d2 z z' ≤ d2 y y' := by
  have a := h.le k.mem
  have b := k.le h.mem
  have c := quadrilateral y y' z' z
  simp only [cost, d2_comm z' z, d2_comm z y] at a b c
  exact le_of_sq_le_sq (by linarith) (by simp)

theorem IsProximalFlag.le_of_still (h : IsProximalFlag P f y z) (m : x.In P) (s : ∀ i, moves (f i) x = 0) : 64 * ∑ i, moves (f i) z ^ 2 + d2 z x ^ 2 ≤ d2 y x ^ 2 := by
  have := h.le m
  simp [cost, s] at this; linarith [sq_nonneg (d2 y z)]

theorem IsProximalFlag.fixed (h : IsProximalFlag P f y z) (big : ∀ i, Enlarges (f i)) {m : Map α α} (e : m.IsEmb) (p : ∀ X, P X → P (m X))
    (c : ∀ i X, f i (m X) ≤ m (f i X)) (fix : y.map m = y) : z.map m = z := by
  have : cost f y (z.map m) ≤ cost f y z := by
    unfold cost moves; gcongr with i <;> try exact d2_nonneg ..
    · rw [← e.d2 y z, fix]
    · exact (d2_le_of_le (z := (z.map (f i)).map m) (fun t => (big i).le _) fun t => c ..).trans_eq (e.d2 ..)
  exact (d2_eq_zero.1 ((sq_nonpos_iff _).1 (by linarith [h.le (x := z.map m) fun t => p _ (h.mem t)]))).symm

variable [CompleteSpace α]

theorem Enlarges.moves_add {f : Map α α} (h : Enlarges f) (y z) : moves f (y + z) ≤ moves f y + moves f z :=
  (d2_le_of_le (fun _ => h.le _) (map_add_le fun _ _ => h.sup ..)).trans <| (d2_triangle _ (y.map f + z) _).trans <|
    add_le_add (d2_add_le ..) (by simpa only [add_comm (y.map f), moves] using d2_add_le z (z.map f) (y.map f))

variable (big : ∀ i, Enlarges (f i)) (lat : IsLat P) (cl : IsClosed {X | P X})
include big lat cl

theorem exists_isProximalFlag (y) : ∃ z, IsProximalFlag P f y z :=
  let ⟨z, m, l⟩ := Motives.Curved.Strong.exists_min (F := fun x : Sq α => cost f y x.1) (C := {x | x.1.In P})
    (fun ⟨a⟩ ⟨b⟩ => show cost f y (mid a b) ≤ cost f y a / 2 + cost f y b / 2 - d2 a b ^ 2 / 4 by
      have : ∑ i, moves (f i) (mid a b) ^ 2 ≤ ∑ i, (moves (f i) a ^ 2 + moves (f i) b ^ 2) / 2 := sum_le_sum fun i _ => by
        have := (big i).moves_add a b
        rw [← two_smul_mid, moves_smul _ zero_le_two] at this
        linarith [pow_le_pow_left₀ (mul_nonneg zero_le_two (show 0 ≤ moves _ _ from d2_nonneg ..)) this 2, sq_nonneg (moves (f i) a - moves (f i) b)]
      rw [← sum_div, sum_add_distrib] at this
      have k : d2 y (mid a b) ^ 2 ≤ _ := d2_mid_sq_le ..
      unfold cost; linarith)
    (((continuous_const (y := Sq.mk y)).dist continuous_id).pow 2 |>.add ((continuous_finsetSum _ fun _ _ => (continuous_moves _).pow 2).const_mul 64))
    (fun _ => by unfold cost; positivity) (fun _ x _ y => In.mid x y lat cl) ((isClosed_in cl).preimage Sq.continuous_val) ⟨⟨0⟩, lat.zero⟩
  ⟨z.1, m, l ⟨_⟩⟩

theorem IsProximalFlag.pair_le (h : IsProximalFlag P f y z) (m : t.In P) : pair y t - pair z t ≤ 64 * ∑ i, moves (f i) z * moves (f i) t := by
  refine ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) (f := fun ε => 64 * ∑ i, moves (f i) z * moves (f i) t + 32 * ε * ∑ i, moves (f i) t ^ 2)
    (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))) (eventually_nhdsWithin_of_forall fun ε (p : 0 < ε) => ?_)
  have a := h.le (h.mem.add (m.smul lat ε) lat cl)
  have b : ∑ i, moves (f i) (z + ε • t) ^ 2 ≤ ∑ i, (moves (f i) z ^ 2 + 2 * ε * (moves (f i) z * moves (f i) t) + ε ^ 2 * moves (f i) t ^ 2) :=
    sum_le_sum fun i _ => (pow_le_pow_left₀ (d2_nonneg ..) ((big i).moves_add ..) 2).trans_eq (by rw [moves_smul _ p.le]; ring)
  have c := le_pair_add_right y z (ε • t)
  simp only [sum_add_distrib, ← mul_sum] at b
  rw [d2_comm, d2_add_self] at a
  simp only [cost, d2_sq, Flag.norm_add_sq, pair_smul_right _ _ p.le] at a c
  exact le_of_mul_le_mul_left (by linarith) p

end Grand.Code
