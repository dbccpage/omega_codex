import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Boundary.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.StrictBoundaryNorms
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.PrincipalUnits
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.Blk.BlockBoundary
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {g u v : Kˣ} {A : Fam K}

section
variable {R : Type} [NormedCommRing R] {x y : R} {r : ℝ}

theorem isScale_of [Nontrivial R] (e : x * y = 1) (r1 : r < 1) (a : ‖x‖ ≤ r) (b : ‖y‖ ≤ r⁻¹) : IsScale x ∧ ‖x‖ = r := by
  have k : ∀ z, r * ‖z‖ ≤ ‖x * z‖ := fun z => by
    grw [← le_inv_mul_iff₀ ((norm_pos_iff.2 (left_ne_zero_of_mul_eq_one e)).trans_le a), ← b, ← norm_mul_le, ← mul_assoc, mul_comm y, e, one_mul]
  obtain rfl := a.antisymm (le_of_mul_le_mul_right ((k 1).trans (norm_mul_le ..)) (by simp))
  exact ⟨⟨.of_mul_eq_one _ e, r1, fun z => (norm_mul_le ..).antisymm (k z)⟩, rfl⟩

variable [IsUltrametricDist R]
theorem add_le (h : ‖x‖ ≤ r) (k : ‖y‖ ≤ r) : ‖x + y‖ ≤ r := Pow.add_le h k rfl
theorem sub_le (h : ‖x‖ ≤ r) (k : ‖y‖ ≤ r) : ‖x - y‖ ≤ r := Pow.sub_le h k rfl
theorem mul_le (h : ‖x‖ ≤ r) (k : ‖y‖ ≤ 1) : ‖x * y‖ ≤ r := (norm_mul_le_of_le h k).trans_eq (mul_one r)
end

theorem Fam.one (A : Fam K) : ‖(1 : A.R)‖ ≤ 1 := by simpa using A.coef.norm_le 1

def Fam.O (A : Fam K) : Subring A.R where
  carrier := {x | ‖x‖ ≤ 1}
  one_mem' := A.one
  zero_mem' := by simp
  neg_mem' := by simp
  add_mem' := add_le
  mul_mem' := mul_le

theorem Fam.pow_le {x : A.R} {r} (h : ‖x‖ ≤ r) : ∀ n : ℕ, ‖x ^ n‖ ≤ r ^ n
  | 0 => by simpa using A.one
  | n + 1 => by simpa only [pow_succ] using norm_mul_le_of_le (pow_le h n) h

theorem Fam.exists_inv {x : A.R} (h : IsScale x) (pos : 0 < ‖x‖) : ∃ y, x * y = 1 ∧ ‖y‖ ≤ ‖x‖⁻¹ :=
  h.unit.exists_right_inv.imp fun y e => ⟨e, by rw [← one_div, le_div_iff₀' pos, ← h.mul, e]; exact A.one⟩

theorem Fam.cancel {x y : A.R} {r : ℝ} {c : ℕ} (h : ‖y‖ ≤ r⁻¹) (k : ‖x‖ ≤ r ^ c) : ‖y ^ c * x‖ ≤ 1 :=
  (norm_mul_le_of_le (pow_le h c) k).trans (by rw [inv_pow]; exact inv_mul_le_one)

structure Cyc (g : Kˣ) : Prop where
  mem : g ∈ StrictBoundaryNorm.principalUnits₄ K
  pos : 0 < size g

variable (K) in
theorem cyc_gen : Cyc (StrictBoundaryNorm.gen K) := ⟨StrictBoundaryNorm.gen_lt, norm_sub_pos_iff.2 (by rw [StrictBoundaryNorm.norm_gen]; apply StrictBoundaryNorm.pow_ne; exact Module.finrank_pos.ne')⟩

def nm : Kˣ →ₜ* ℚ_[p] := ⟨(Algebra.norm ℚ_[p]).comp (Units.coeHom K), let b := Module.finBasis ℚ_[p] K
  ((Algebra.leftMulMatrix b).toLinearMap.continuous_of_finiteDimensional.matrix_det.congr
    fun x => (Algebra.norm_eq_matrix_det b x).symm).comp Units.continuous_val⟩

theorem size_lt (h : u ∈ StrictBoundaryNorm.principalUnits₄ K) : ‖nm u - 1‖ < 1 := by
  obtain ⟨k, h⟩ := ((((map_continuous nm).tendsto' 1 1 (map_one _)).comp (StrictBoundaryNorm.mem_principalUnits_iff_tendsto.1 h)).eventually (eventually_norm_sub_lt _ one_pos)).exists
  exact Pow.lt_of_pow p (k := k) (by simpa using h)

theorem Cyc.exists_size (h : Cyc g) : ∃ i : ℕ, size g = ‖((p ^ i : ℕ) : ℚ_[p])‖ := by
  let x : ℤ_[p] := ⟨_, (size_lt h.mem).le⟩
  exact ⟨x.valuation, (PadicInt.norm_eq_zpow_neg_valuation ((norm_pos_iff (a := x)).1 h.pos)).trans (by simp)⟩

theorem rpow_centre {l a b : ℝ} (l0 : 0 < l) (a0 : 0 < a) (a1 : a < 1) (b0 : 0 < b) (b1 : b < 1) :
    a ^ (p : ℝ) ^ (centre p l b - centre p l a) = b := by
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have p0 := one_pos.trans p1
  have l := mul_pos l0 (div_pos (sub_pos.2 p1) p0)
  have e := fun {a : ℝ} (a0 : 0 < a) a1 => Real.rpow_logb p0 p1.ne' (mul_pos l (neg_pos.2 (Real.logb_neg p1 a0 a1)))
  simp only [Real.rpow_sub p0, centre]
  rw [e a0 a1, e b0 b1, mul_div_mul_left _ _ l.ne', neg_div_neg_eq, Real.logb, Real.logb, div_div_div_cancel_right₀ (Real.log_pos p1).ne']
  exact Real.rpow_logb a0 a1.ne b0

variable (hp : p ≠ 2)
include hp

theorem size_eq (h : ‖nm u - 1‖ < 1) : size u = ‖P.padicLogarithm (nm u)‖ := (StrictBoundaryNorm.norm_padicLog hp h).symm

theorem size_pow (h : ‖nm u - 1‖ < 1) (n : ℕ) : size (u ^ n) = ‖(n : ℚ_[p])‖ * size u := by
  rw [size_eq hp h, size_eq hp, map_pow, (HasLog.of_lt p h).padicLog_pow, norm_mul]
  rw [map_pow]; exact (Pow.pow_sub_one_le h.le le_rfl n).trans_lt h

theorem Cyc.approx (hv : Cyc v) (hu : u ∈ StrictBoundaryNorm.principalUnits₄ K) (le : size u ≤ size v) (δ : Kˣ →ₜ* A.Rˣ) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ (n : ℕ) (d : Kˣ), Ker d ∧ ‖(δ u - δ d * δ v ^ n : A.R)‖ ≤ ε := by
  have sub : closure (.range fun n : ℕ => v ^ n) ⊆ (StrictBoundaryNorm.principalUnits₄ K : Set Kˣ) :=
    closure_minimal (Set.range_subset_iff.2 (pow_mem hv.mem)) StrictBoundaryNorm.isCompact_prin_of_finiteDimensional.isClosed
  have cl := ((StrictBoundaryNorm.isCompact_prin_of_finiteDimensional.of_isClosed_subset isClosed_closure sub).image (f := fun x => ‖nm (u / x) - 1‖) (by fun_prop)).isClosed
  have pos := hv.pos
  simp only [size_eq hp (size_lt hu), size_eq hp (size_lt hv.mem)] at le pos
  have lg := fun {u : Kˣ} h => HasLog.of_lt p (size_lt (u := u) h)
  obtain ⟨x, hx, e⟩ := isClosed_property (PadicInt.denseRange_natCast (p := p))
    (cl.preimage (f := fun a : ℤ_[p] => ‖P.padicLogarithm (nm u) - a * P.padicLogarithm (nm v)‖) (continuous_const.sub (continuous_subtype_val.mul continuous_const)).norm)
    (fun n => have m := div_mem hu (pow_mem hv.mem n); ⟨v ^ n, subset_closure ⟨n, rfl⟩, (size_eq hp (size_lt m)).trans (congrArg _ (by
      rw [eq_sub_iff_add_eq, PadicInt.coe_natCast, ← (lg hv.mem).padicLog_pow, ← map_pow, ← (lg m).padicLog_mul (lg (pow_mem hv.mem n)), ← map_mul, div_mul_cancel]))⟩)
    ⟨P.padicLogarithm (nm u) / P.padicLogarithm (nm v), by rwa [norm_div, div_le_one pos]⟩
  simp only [div_mul_cancel₀ _ (norm_pos_iff.1 pos), sub_self, norm_zero, norm_sub_eq_zero_iff] at e
  obtain ⟨_, l, n, rfl⟩ := mem_closure_iff.1 hx {y | ‖(δ u - δ (u / x * y) : A.R)‖ < ε} (isOpen_lt (by fun_prop) continuous_const)
    (by rwa [Set.mem_setOf, div_mul_cancel, sub_self, norm_zero])
  exact ⟨n, u / x, ⟨div_mem hu (sub hx), e⟩, le_of_lt (by simpa using l)⟩

theorem Cyc.le (hv : Cyc v) (hu : u ∈ StrictBoundaryNorm.principalUnits₄ K) (le : size u ≤ size v) (δ : Kˣ →ₜ* A.Rˣ) {r : ℝ} (r0 : 0 < r) (r1 : r ≤ 1)
    (a : ‖(δ v : A.R) - 1‖ ≤ r) (b : ∀ d, Ker d → ‖(δ d : A.R) - 1‖ ≤ r) : ‖(δ u : A.R) - 1‖ ≤ r :=
  let ⟨n, d, k, l⟩ := hv.approx hp hu le δ r0
  Pow.add_le l (Pow.mul_sub_one_le r1 (b d k) (Pow.pow_sub_one_le r1 a n)) (by ring)

theorem Cyc.exists_pow (hg : Cyc g) : ∃ i : ℕ, ∀ u ∈ StrictBoundaryNorm.principalUnits₄ K, size (u ^ p ^ i) ≤ size g := hg.exists_size.imp fun i e u h => by
  rw [size_pow hp (size_lt h), e]; exact mul_le_of_le_one_right (norm_nonneg _) (size_lt h).le

theorem Good.small (hg : Cyc g) (n : ℕ) : ∀ᶠ u in 𝓝 1, ∀ A, Good g 1 A → ‖A.t u‖ ≤ ‖A.t g‖ ^ n := by
  obtain ⟨i, le⟩ := hg.exists_pow hp
  filter_upwards [(Units.continuous_val.tendsto (1 : Kˣ)).eventually (Vec.CoefficientExtension₂.eventually_root p K (NeZero.ne (p ^ i * p ^ n)))] with u ⟨y, l, e⟩ A h
  obtain ⟨⟨v, _⟩, rfl⟩ := Vec.CoefficientExtension₂.lift l
  obtain rfl : v ^ (p ^ i * p ^ n) = u := Units.ext e
  have r1 := h.scale.lt.le
  have := hg.le hp ((StrictBoundaryNorm.principalUnits₄ K).pow_mem l _) (le v l) A.δ h.pos r1 le_rfl fun d k => (h.ker d k).trans_eq (pow_one _)
  rw [Fam.t, pow_mul, map_pow, Units.val_pow_eq_pow_val]
  refine (pow_le_pow_of_le_one h.pos.le r1 (n.le_add_right 1)).trans' ?_
  clear e
  induction n with
  | zero => simpa only [pow_zero, zero_add, pow_one]
  | succ n ih =>
    refine Pow.add_le ((Pow.pow_sub_linear (ih.trans (pow_le_one₀ h.pos.le r1)) p).trans ?_)
      ((norm_mul_le_of_le ih h.prime).trans (pow_add ..).ge) (by ring)
    grw [ih, ← pow_mul]; exact pow_le_pow_of_le_one h.pos.le r1 (by omega)

end ArtinSoluble.L.Blk.BlockBoundary
