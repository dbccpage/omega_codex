import Gln.ForMathlib.Topology.Ultralimit
import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Pieces.Translates
import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Pieces.ConvexSums
import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Pieces.Limit

open Gaussian Discrete Discrete.PartitionProfile Matrix ValuedModule MetricLattice PlaceModule
  RankModule Products Filter Topology
open Fintype (card)
open scoped Kronecker NNReal

noncomputable section

namespace ExactProducts

variable {O ι κ ρ μ : Type} [CommRing O] [Fintype ι] [Fintype κ] [Fintype ρ] [Fintype μ]
  {f : LabelledMatrixFun O ProfileWithHeight} (hf : IsConvexDegree f) (S : hf.place.genericFibre.Sub ι)

theorem centre_eq_mul {F : ProfileWithHeight → ℝ} {θ N : ℝ} (convex : ConvexOn ℝ .univ fun a => F (frame 1 a))
    (invariant : ∀ (g : Symmetry) (p : ProfileWithHeight), F (g • p.1, p.2) = F p)
    (int : ∀ k : ℤ, F (0, (k : ℝ)) = θ * k)
    (opp : ∀ ξ c, F (frame 1 (ξ, c)) + F (frame 1 (-ξ, c)) ≤ F (0, 2 * c) + N * laplace (ξ, -c))
    (p : ProfileWithHeight) : F p = θ * p.2 := by
  have height (β : ℝ) : F (0, β) ≤ θ * β := by
    have key := convex.2 (Set.mem_univ ((0 : Site →₀ ℝ), (⌊β⌋ : ℝ)))
      (Set.mem_univ ((0 : Site →₀ ℝ), ((⌊β⌋ + 1 : ℤ) : ℝ)))
      (sub_nonneg.2 (Int.fract_lt_one β).le) (Int.fract_nonneg β) (sub_add_cancel ..)
    have mean : (1 - Int.fract β) * ⌊β⌋ + Int.fract β * (⌊β⌋ + 1 : ℤ) = β := by
      push_cast
      linarith [Int.floor_add_fract β]
    simp only [Prod.smul_mk, Prod.mk_add_mk, _root_.smul_zero, add_zero, frame_zero, int,
      smul_eq_mul, mean] at key
    refine key.trans_eq ?_
    linear_combination θ * mean
  let G (ξ : Site →₀ ℝ) : ℝ := F (frame 1 (ξ, 0))
  have raise (ξ : Site →₀ ℝ) (c : ℝ) : F (frame 1 (ξ, c)) = G ξ + θ * c := by
    have key := convex.apply_add_eq_of_le_on_line (v := ((0 : Site →₀ ℝ), c)) (M := 0)
      (c := θ * c) (fun t => by
        simp only [Prod.smul_mk, _root_.smul_zero, frame_zero, smul_eq_mul]
        linarith [height (t * c)]) (ξ, 0)
    simpa only [Prod.mk_add_mk, add_zero, zero_add] using key
  have zero : G 0 = 0 := by simpa [G] using int 0
  have jensen (ξ η : Site →₀ ℝ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
      G (a • ξ + b • η) ≤ a * G ξ + b * G η := by
    have key := convex.2 (Set.mem_univ (ξ, (0 : ℝ))) (Set.mem_univ (η, (0 : ℝ))) ha hb hab
    simpa only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, add_zero] using key
  have lower (ξ : Site →₀ ℝ) : 0 ≤ G ξ + G (-ξ) := by
    have key := jensen ξ (-ξ) (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    rw [smul_neg, add_neg_cancel, zero] at key
    linarith
  have upper (ξ : Site →₀ ℝ) : G ξ + G (-ξ) ≤ 0 := by
    have limit : Tendsto (fun c : ℝ => N * laplace (ξ, -c)) atTop (𝓝 (N * 0)) :=
      (Real.tendsto_exp_atBot.comp
        (tendsto_atBot_add_const_right _ (siteVariance ξ / 2) tendsto_neg_atTop_atBot)).const_mul N
    rw [mul_zero] at limit
    refine ge_of_tendsto' limit fun c => ?_
    have key := opp ξ c
    rw [raise, raise] at key
    linarith [height (2 * c)]
  let L (a : Fin 2) : (Site →₀ ℝ) →ₗ[ℝ] (Site →₀ ℝ) := Finsupp.lmapDomain ℝ ℝ (siteCopy a)
  have turn (a b : ℝ≥0) (unit : a ^ 2 + b ^ 2 = 1) (ξ : Site →₀ ℝ) :
      G ((a : ℝ) • L 0 ξ + (b : ℝ) • L 1 ξ) = G ξ := by
    have form : (a : ℝ) • L 0 ξ + (b : ℝ) • L 1 ξ = rotateCoeffs ![a, b] ξ := by
      simp [rotateCoeffs, L, NNReal.smul_def]
    simp only [G, frame, one_smul, form, ← rotate_ofCoeffs]
    exact invariant (.rotation (c := ![a, b]) unit) (ofCoeffs ξ, 0)
  have nonpos (ξ : Site →₀ ℝ) : G ξ ≤ 0 := by
    have left : G (L 0 (-ξ)) = G (-ξ) := by simpa using turn 1 0 (by simp) (-ξ)
    have right : G (L 1 (-ξ)) = G (-ξ) := by simpa using turn 0 1 (by simp) (-ξ)
    have both : G ((3 / 5 : ℝ) • L 0 ξ + (4 / 5 : ℝ) • L 1 ξ) = G ξ :=
      turn (3 / 5) (4 / 5) (by rw [← NNReal.coe_inj]; push_cast; norm_num) ξ
    have first := jensen (L 0 (-ξ)) (L 1 (-ξ)) (3 / 7) (4 / 7) (by norm_num) (by norm_num)
      (by norm_num)
    have second := jensen ((3 / 5 : ℝ) • L 0 ξ + (4 / 5 : ℝ) • L 1 ξ)
      ((3 / 7 : ℝ) • L 0 (-ξ) + (4 / 7 : ℝ) • L 1 (-ξ)) (5 / 12) (7 / 12) (by norm_num)
      (by norm_num) (by norm_num)
    have cancel : (5 / 12 : ℝ) • ((3 / 5 : ℝ) • L 0 ξ + (4 / 5 : ℝ) • L 1 ξ) +
        (7 / 12 : ℝ) • ((3 / 7 : ℝ) • L 0 (-ξ) + (4 / 7 : ℝ) • L 1 (-ξ)) = 0 := by
      rw [map_neg, map_neg]
      module
    rw [cancel, zero, both] at second
    rw [left, right] at first
    linarith [upper ξ]
  obtain ⟨g, ⟨ξ, β⟩, rfl⟩ := exists_frame p
  have moved : F (frame g (ξ, β)) = F (frame 1 (ξ, β)) := by
    simp only [frame, one_smul]
    exact invariant (.ofLocalPerm g) (ofCoeffs ξ, β)
  rw [moved, raise]
  change G ξ + θ * β = θ * β
  linarith [nonpos ξ, nonpos (-ξ), lower ξ]

theorem tendsto_val_side_true (tail : Tail 1 f) (p : ProfileWithHeight) :
    Tendsto (fun m => val (side hf true (evenSiteLattice hf S m) p) - val (side hf true (evenSiteLattice hf S m) 0))
      (hyperfilter ℕ) (𝓝 (mass S true * p.2)) := by
  let u (m : ℕ) (q : ProfileWithHeight) : ℝ :=
    val (side hf true (evenSiteLattice hf S m) q) - val (side hf true (evenSiteLattice hf S m) 0)
  let F (q : ProfileWithHeight) : ℝ := limUnder (hyperfilter ℕ : Filter ℕ) fun m => u m q
  have limit (q : ProfileWithHeight) : Tendsto (fun m => u m q) (hyperfilter ℕ) (𝓝 (F q)) :=
    (hyperfilter ℕ).tendsto_limUnder_of_norm_le (.of_forall fun m =>
      (abs_val_sub_val_le ..).trans (dist_side_le hf true _ q 0))
  rw [← centre_eq_mul (F := F) (N := 2 * card ι) ⟨convex_univ, ?_⟩ ?_ ?_ ?_ p]
  · exact limit p
  · intro x hx y hy a b ha hb hab
    refine le_of_tendsto_of_tendsto' (limit _)
      (((limit (frame 1 x)).const_mul a).add ((limit (frame 1 y)).const_mul b)) fun m => ?_
    have key := (convexOn_val_side hf (twist (-(m : ℝ)) (S.1 (2 * m))) 1).2 hx hy ha hb hab
    simp only [← rayLattice_eq_copy_twist, smul_eq_mul] at key
    have split : val (side hf true (evenSiteLattice hf S m) 0) =
        a * val (side hf true (evenSiteLattice hf S m) 0) + b * val (side hf true (evenSiteLattice hf S m) 0) := by
      rw [← add_mul, hab, one_mul]
    simp only [u]
    linarith
  · intro g q
    refine tendsto_nhds_unique (limit _) ((limit q).congr fun m => ?_)
    simp only [u, rayLattice_eq_copy_twist, val_side_smul hf tail]
  · intro k
    refine tendsto_nhds_unique (limit _) (tendsto_const_nhds.congr' ?_)
    filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop k.natAbs)] with m hm
    refine (val_side_int hf S k ?_).symm
    rw [← Int.natCast_natAbs]
    exact_mod_cast hm
  · intro ξ c
    refine le_of_tendsto_of_tendsto' ((limit _).add (limit _)) ((limit _).add_const _) fun m => ?_
    have key := val_side_add_val_side_neg_le hf tail (twist (-(m : ℝ)) (S.1 (2 * m))) 1 ξ c
    simp only [← rayLattice_eq_copy_twist] at key
    simp only [u]
    linarith

theorem tendsto_val_side (tail : Tail 1 f) (s : Bool) (p : ProfileWithHeight) :
    Tendsto (fun m => val (side hf s (evenSiteLattice hf S m) p) - val (side hf s (evenSiteLattice hf S m) 0))
      (hyperfilter ℕ) (𝓝 (mass S s * p.2)) := by
  cases s
  · have value : mass S false * p.2 = card ι * p.2 - mass S true * p.2 := by
      rw [← mass_add_mass hf S]
      ring
    rw [value]
    refine ((tendsto_val_side_true hf S tail p).const_sub _).congr fun m => ?_
    have origin := val_side_add hf (evenSiteLattice hf S m) 0
    rw [Prod.snd_zero, mul_zero] at origin
    linarith [val_side_add hf (evenSiteLattice hf S m) p]
  · exact tendsto_val_side_true hf S tail p

end ExactProducts
