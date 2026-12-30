import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Rigidity.DominantValuation
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.CanonicalMatrices.Blocks

namespace ArtinSoluble.L.GaugeRigidity
open Matrix Charts G G.Can Finset

set_option linter.unusedSectionVars false
variable {K K' Q H H' ι σ : Type} [Field K] [Field K'] [Fintype Q] [DecidableEq Q] [Fintype ι] [DecidableEq ι] [Fintype H] [DecidableEq H]
  [Group H] [Fintype H'] [DecidableEq H'] [Group H'] [Fintype σ] {φ : H' →* H}

theorem connected_of_rigid {M : Matrix ι ι K} (h : Rigid M) : Connected (pminor M) := fun X hX x hx y => by_contra fun hy => by
  obtain ⟨N, z, e⟩ : ∃ N : Matrix ι ι K, (∀ a ∈ X, ∀ b ∉ X, N a b = 0) ∧ ∀ a b, a ∉ X ∨ b ∈ X → N a b = M a b :=
    ⟨of fun a b => if a ∉ X ∨ b ∈ X then M a b else 0, by simp +contextual, fun _ _ k => if_pos k⟩
  suffices pminor N = pminor M by
    obtain ⟨a, ha, b, hb, n⟩ := (h.of_spec (G := N) (this ▸ .refl _)).irred X ⟨x, hx⟩ ⟨y, hy⟩
    exact n (z a ha b hb)
  ext J
  have e1 : pminor N (J ∩ X) = pminor M (J ∩ X) := congrArg det (Matrix.ext fun _ b => e _ _ (.inr (mem_inter.1 b.2).2))
  have e2 : pminor N (J \ X) = pminor M (J \ X) := congrArg det (Matrix.ext fun a _ => e _ _ (.inl (mem_sdiff.1 a.2).2))
  rw [hX, ← e1, ← e2]
  simp only [pminor]
  rw [← det_piecewise_one_eq_submatrix_det, ← det_piecewise_one_eq_submatrix_det, ← det_piecewise_one_eq_submatrix_det, ← det_mul]
  refine congrArg det (Matrix.ext fun a b => ?_)
  by_cases h1 : a ∈ J
  · by_cases h2 : a ∈ X
    · refine Eq.trans (b := ∑ c, N a c * (1 : Matrix ι ι K) c b) (by simp [h1, Matrix.one_apply]) (sum_congr rfl fun c _ => ?_)
      by_cases h3 : c ∈ X
      · simp [h1, h2, h3]
      · simp [h1, h2, z a h2 c h3]
    · simp [Matrix.mul_apply, h1, h2, Matrix.one_apply]
  · simp [Matrix.mul_apply, h1, Matrix.one_apply]

theorem IsNotDiagonallySymmetrizable.transpose {M : Matrix ι ι K} (h : IsNotDiagonallySymmetrizable M) (irr : Irred M) : IsNotDiagonallySymmetrizable Mᵀ := fun d hd a => by_contra fun n => by
  have d0 (b) : d b ≠ 0 := Gauge.irred_ind irr (d · ≠ 0) (fun a b i j => right_ne_zero_of_mul ((hd a b).trans_ne (mul_ne_zero j i))) a b n
  refine inv_ne_zero n (h (fun a => (d a)⁻¹) (fun a b => ?_) a)
  have : M b a * d b = d a * M a b := hd a b
  field_simp [d0]; linear_combination -this

theorem IsNotDiagonallySymmetrizable.map {M : Matrix ι ι K} (h : IsNotDiagonallySymmetrizable M) (j : K →+* K') : IsNotDiagonallySymmetrizable (M.map j) := fun d hd a => by
  let := j.toAlgebra
  refine (Module.forall_dual_apply_eq_zero_iff K _).1 fun l => h (l ∘ d) (fun a b => ?_) a
  have : M a b • d b = M b a • d a := (hd a b).trans (mul_comm _ _)
  simpa [mul_comm] using congrArg l this

def Flips (ρ : ι → ι) (M : Matrix ι ι K) : Prop := ∃ (d : ι → K) (i : ι), d i ≠ 0 ∧ ∀ a b, M (ρ a) (ρ b) * d b = d a * M b a

theorem Flips.of_gauge {ρ} {M : Matrix ι ι K} {c : ι → K} (c0 : ∀ i, c i ≠ 0) : Flips ρ (ArtinSoluble.G.gauge c M) → Flips ρ M := fun ⟨d, i, n, h⟩ =>
  ⟨fun a => d a / c (ρ a) / c a, i, by simp [n, c0], fun a b => by
    have := h a b
    simp only [ArtinSoluble.G.gauge, of_apply] at this
    field_simp [c0] at this ⊢; linear_combination this⟩

variable [IsAlgClosed K]

theorem not_flips {ρ} {M : Matrix ι ι K} {U : Matrix ι ι K'} (r : Rigid U) (as : IsNotDiagonallySymmetrizable U) (inv : ∀ a b, U (ρ a) (ρ b) = U a b)
    (sp : Spec (pminor M) (pminor U)) : ¬ Flips ρ M := fun fl => by
  obtain ⟨S, hS⟩ := TwistRankBound.Sp.of_spec sp
  obtain ⟨V, Ω, _, j, f, d, c, t, N, -, d0, c0, e, e'⟩ := exists_red r hS
  rw [Gauge.gauge_inv d0 e] at fl
  obtain ⟨u, i, n, h⟩ := fl.of_gauge (by simpa)
  have := Nonempty.intro i
  obtain ⟨m, hm⟩ := Finite.exists_max fun a => V.valuation (u a)
  have m0 : u m ≠ 0 := fun z => n (by simpa [z] using hm i)
  let w (a) : V := ⟨u a / u m, (V.valuation_le_one_iff _).1 (by rw [map_div₀]; exact div_le_one_of_le₀ (hm a) zero_le)⟩
  have : Flips ρ (N.map f) := ⟨fun a => f (w a), m, by simp [show w m = 1 from Subtype.ext (div_self m0)], fun a b => by
    have k : N (ρ a) (ρ b) * u b = u a * N b a := h a b
    simp only [map_apply, ← _root_.map_mul]
    exact congrArg f (Subtype.ext (by simp only [MulMemClass.coe_mul, w]; linear_combination k / u m))⟩
  rw [e'] at this
  obtain ⟨u, i, n, h⟩ := this.of_gauge c0
  cases t
  exacts [n (as.map j u (by simpa [inv] using h) i), n ((as.transpose r.irred).map j u (by simpa [inv] using h) i)]

variable (φ) in
def IsInv (M : Matrix (Q × H') (Q × H') K) : Prop := ∀ (δ : φ.ker) q q' x y, M (q, δ * x) (q', δ * y) = M (q, x) (q', y)

variable {M : Matrix (Q × H') (Q × H') K} (surj : Function.Surjective φ) (prime : (Nat.card φ.ker).Prime)
include surj prime

theorem IsInv.of_spec {U : Matrix _ _ K'} (hU : IsInv φ U) (r : Rigid U) (as : IsNotDiagonallySymmetrizable U) (sp : Spec (pminor M) (pminor U))
    (inv : ∀ h : H', part (Prod.map id (h * ·)) (pminor M) = pminor M) : ∃ N, pminor N = pminor M ∧ IsInv φ N := by
  have := Fact.mk prime
  have : IsCyclic φ.ker := isCyclic_of_prime_card rfl
  obtain ⟨δ, gen⟩ := IsCyclic.exists_monoid_generator (α := φ.ker)
  obtain ⟨o⟩ : Nonempty (Q × H') := (Nat.card_pos_iff.1 (by have := r.four; omega)).1
  have rM := r.of_spec sp
  obtain ⟨d, d0, e | e⟩ := ArtinSoluble.G.hartfiel_loewy rM ((part_pminor_eq_pminor_submatrix (Function.injective_id.prodMap (mul_right_injective _)) M).symm.trans (inv δ))
  swap
  · exact (not_flips (ρ := Prod.map id (δ.1 * ·)) r as (fun _ _ => hU ..) sp ⟨d, o, d0 o, fun a b => (eq_div_iff (d0 b)).1 (congrFun₂ e a b)⟩).elim
  replace e (q q' x y) : M (q, δ * x) (q', δ * y) = d (q, x) * M (q, x) (q', y) / d (q', y) := congrFun₂ e (q, x) (q', y)
  let D (n : ℕ) (a : Q × H') : K := ∏ i ∈ range n, d (a.1, δ.1 ^ i * a.2)
  have D0 (n a) : D n a ≠ 0 := prod_ne_zero_iff.2 fun _ _ => d0 _
  have it (n) (a b : Q × H') : M (a.1, δ.1 ^ n * a.2) (b.1, δ.1 ^ n * b.2) = D n a * M a b / D n b := by
    induction n with
    | zero => simp [D]
    | succ n ih => simp only [pow_succ', mul_assoc δ.1, e, ih, D, prod_range_succ]; ring
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_pow_nat_eq (D (orderOf δ.1) o) (orderOf_pos δ.1)
  have l0 : l ≠ 0 := ne_zero_pow (orderOf_pos _).ne' (hl.trans_ne (D0 _ _))
  have cst (a) : D (orderOf δ.1) a = l ^ orderOf δ.1 := by
    refine Gauge.irred_ind rM.irred (D (orderOf δ.1) · = _) (fun a b n k => ?_) o a hl.symm
    have := it (orderOf δ.1) a b
    rw [pow_orderOf_eq_one, one_mul, one_mul, eq_div_iff (D0 _ _), mul_comm, k] at this
    exact mul_right_cancel₀ n this
  have per (a) : Function.Periodic (fun n => D n a / l ^ n) (orderOf δ.1) := fun n => by
    have : D (n + orderOf δ.1) a = D (orderOf δ.1) a * D n a := by
      simp only [D, add_comm n, prod_range_add, pow_add, pow_orderOf_eq_one, one_mul]
    simp only [this, cst, pow_add]; field_simp
  choose s hs using surj
  have (x : H') : ∃ n : ℕ, δ.1 ^ n * x = s (φ x) := by
    obtain ⟨γ, k⟩ := exists_ker (hs (φ x)).symm
    obtain ⟨n, rfl⟩ := gen γ
    exact ⟨n, k⟩
  choose n hn using this
  obtain ⟨c, c0, hc⟩ : ∃ c : Q × H' → K, (∀ a, c a ≠ 0) ∧ ∀ q x, c (q, δ * x) = l * c (q, x) / d (q, x) := by
    refine ⟨fun a => D (n a.2) a / l ^ n a.2, by simp [D0, l0], fun q x => ?_⟩
    have : n x % _ = (n (δ * x) + 1) % _ := (pow_inj_mod (x := δ.1)).1 (mul_right_cancel (b := x) (by
      rw [pow_succ, mul_assoc, hn, hn, _root_.map_mul, φ.mem_ker.1 δ.2, one_mul]))
    dsimp only
    rw [← (per (q, x)).map_mod_nat, this, (per (q, x)).map_mod_nat]
    simp only [D, prod_range_succ', pow_succ, mul_assoc _ δ.1, pow_zero, one_mul]; field_simp [d0]
  refine ⟨_, pminor_gauge c0 M, fun γ q q' x y => ?_⟩
  obtain ⟨k, rfl⟩ := gen γ
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← ih]
    simp only [pow_succ', Subgroup.coe_mul, mul_assoc δ.1, ArtinSoluble.G.gauge, of_apply, hc, e]; field_simp [d0, c0]

theorem IsInv.cover (h : IsInv φ M) {s : H → H'} (hs : ∀ x, φ (s x) = x) : Cover (blk M s (1 : φ.ker →* K)) M φ := by
  refine ⟨surj, prime, h, fun q q' x y => ?_⟩
  obtain ⟨γ, hγ⟩ := exists_ker (hs (φ x)).symm
  obtain ⟨ε, hε⟩ := exists_ker (hs (φ y))
  exact Fintype.sum_equiv ((Equiv.mulRight ε).trans (.mulLeft γ)) _ _ fun δ => by rw [← h γ]; simp [mul_assoc, hγ, hε]

theorem IsInv.exists_cover [CharZero K] (h : IsInv φ M) {G : Matrix (Q × H) (Q × H) K} (r : Rigid G) {a : σ → Finset (Q × H) → K}
    (one : ∀ i, a i ∅ = 1) (artin : ∀ t, ev (pminor M) (t ∘ Prod.map id φ) = ∏ i, ev (a i) t) {i} (e : pminor G = a i) :
    ∃ G', pminor G' = pminor M ∧ Cover G G' φ := by
  choose s hs using id surj
  obtain ⟨η, ⟨inj, -⟩, -⟩ := exists_chars K prime
  have : Nontrivial (Q × H) := Finite.one_lt_card_iff_nontrivial.1 (by have := r.four; omega)
  obtain ⟨k, hk⟩ := Connected.factor (b := fun i => pminor (blk M s (η i))) one (fun _ => det_isEmpty)
    (fun t => (((h.cover surj prime hs).prod_blk hs inj t).trans (artin t)).symm) (e ▸ connected_of_rigid r)
  generalize η k = θ at hk
  have θ0 (δ) : θ δ ≠ 0 := ((Group.isUnit δ).map θ).ne_zero
  obtain ⟨c, c0, c1, hc⟩ : ∃ c : Q × H' → K, (∀ a, c a ≠ 0) ∧ (∀ q x, c (q, s x) = 1) ∧ ∀ q x (δ : φ.ker), c (q, δ * x) = (θ δ)⁻¹ * c (q, x) := by
    refine ⟨fun a => (θ ⟨a.2 * (s (φ a.2))⁻¹, by simp [hs]⟩)⁻¹, by simp [θ0], fun q x => ?_, fun q x δ => ?_⟩
    · rw [inv_eq_one, ← θ.map_one]; congr; simp [hs]
    · dsimp only; rw [← mul_inv, ← θ.map_mul]; congr 2; ext; simp [φ.mem_ker.1 δ.2, mul_assoc]
  have cov := IsInv.cover (M := ArtinSoluble.G.gauge c M) surj prime (fun δ q q' x y => by
    simp only [ArtinSoluble.G.gauge, of_apply, hc, h δ]; field_simp [θ0]) hs
  rw [show blk (ArtinSoluble.G.gauge c M) s (1 : φ.ker →* K) = blk M s θ by ext; simp [blk, ArtinSoluble.G.gauge, hc, c1]] at cov
  obtain ⟨t, d, d0, rfl⟩ : ∃ t d, (∀ i, d i ≠ 0) ∧ G = act t d (blk M s θ) := by
    obtain ⟨d, d0, k | k⟩ := ArtinSoluble.G.hartfiel_loewy (G := G) (r.of_spec (G := blk M s θ) (by rw [hk, e]; exact .refl _)) (e.trans hk.symm)
    exacts [⟨false, d, d0, k⟩, ⟨true, d, d0, k⟩]
  exact ⟨_, (pminor_act (fun _ => d0 _) _ _).trans (pminor_gauge c0 M), cov.act t d⟩

end ArtinSoluble.L.GaugeRigidity
