import Gln.GaussianModel.AllRanks.Growth.LatticeShape
import Gln.GaussianModel.AllRanks.ShtukaField.LatticeReductionTheory
import Gln.GaussianModel.AllRanks.MirrorAutomorphism.Crossing

noncomputable section

namespace Grand.Growth

open Filter Topology 𝔸 Matrix Finset
open Far hiding res
open Mirror (res)

variable {n N : ℕ} {p : Nat.Primes} {G G' g : GL (Fin n) 𝔸} {α : Fin n → ℤ} {π : Fin n → ZMod p} {ψ : ContinuousProfile n} {X K R R' l : ℝ}

local instance instFactPrimeValNat_gaussianModel (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

def frac (N : ℕ) (z : Fin n → ℤ) (i : Fin n) : ℚ := (N : ℚ)⁻¹ * z i

structure HasLevel (N : ℕ) (ψ : ContinuousProfile n) : Prop where
  finite_mem {u} : ψ u ≠ 0 → finite u ∈ lattice _ (N : ℚ)⁻¹
  add_eq (u) {y} : y ∈ lattice _ N → ψ (u + 𝔸.vec 0 y) = ψ u

theorem HasLevel.shift (h : HasLevel N ψ) {v} (m : finite v ∈ lattice _ (N : ℚ)⁻¹) : HasLevel N (ψ.shift v) :=
  ⟨fun ne => (add_mem_cancel_right m).1 (map_add finite _ v ▸ h.finite_mem ne), fun u _ k => by simpa [add_right_comm] using h.add_eq (u + v) k⟩

def order (N : ℕ) (G : GL (Fin n) 𝔸) (ψ : ContinuousProfile n) (x : Fin n → ZMod p) : ℝ :=
  ∑ᶠ z ∈ {z : Fin n → ℤ | (fun i => (z i : ZMod p)) = (N : ZMod p) • x}, max (ψ (address G (frac N z))) 0

theorem order_nonneg (N G ψ) (x : Fin n → ZMod p) : 0 ≤ order N G ψ x := finsum_nonneg fun _ => finsum_nonneg fun _ => le_max_right ..

theorem order_add (ne : N ≠ 0) (x : Fin n → ZMod p) (z : Fin n → ℤ) : order N G ψ (x + fun i => (z i : ZMod p)) = order N G (ψ.shift (address G (z ·))) x := by
  refine (finsum_mem_eq_of_bijOn _ ((Equiv.addRight ((N : ℤ) • z)).bijOn fun y => by simp [funext_iff, mul_add]) fun y _ => ?_).symm
  rw [ContinuousProfile.shift_apply, ← map_add]; congr 3; ext; simp [frac, mul_add, ne]

def Crosses (N : ℕ) (G g : GL (Fin n) 𝔸) (α : Fin n → ℤ) (π : Fin n → ZMod p) : Prop := ∃ A B, Refines (N * N) A g G ∧ Dual A B (α ·) π

namespace Crosses

theorem density_eq : Crosses N G g α π → density g = density G * (p : ℕ) / (p : ℕ) ^ n
  | ⟨_, _, r, d⟩ => by rw [r.density_eq, mul_right_comm, ← Nat.cast_mul, d.det_mul]; have := p.2.pos; push_cast; field_simp

theorem order_eq (c : Crosses N G g α π) (h : HasLevel N ψ) (unit : (N : ZMod p) ≠ 0) {S} (sub : vectors g ψ ⊆ S) (j : ZMod p) :
    order N G ψ (j • π) = ∑ t ∈ S with res p α t = j, max (ψ (address g t)) 0 := by
  obtain ⟨A, B, r, d⟩ := c
  have ne : N ≠ 0 := fun z => unit (by simp [z])
  rw [order, smul_smul, ← finsum_mem_eq_of_bijOn (f := fun t => max (ψ (address g (frac N t))) 0) _ (d.bijOn _),
    ← finsum_mem_image (f := fun t => max (ψ (address g t)) 0) fun _ _ _ _ e => by simpa [funext_iff, frac, ne] using e]
  · refine finsum_cond_eq_sum_of_cond_iff _ fun {t} pos => ?_
    replace pos : ψ (address g t) ≠ 0 := fun z => pos (by simp [z])
    have key (z) : (α · : _ → ZMod p) ⬝ᵥ (z ·) = N * j ↔ res p α (frac N z) = j := by
      rw [Mirror.cast_dot, ← (Mirror.hasResidue_of_eq α (t := frac N z) (by ext; simp [frac, ne]) unit).2, mul_right_inj' unit]
    obtain ⟨z, e⟩ := ratToFinite_mem_lattice_inv_iff_exists.1 ((integralGL_mem_iff r.integral).1 (finite_address_eq g t ▸ h.finite_mem pos))
    rw [mem_filter, and_iff_right (sub (mem_vectors.2 pos))]
    exact ⟨fun ⟨z, m, e⟩ => e ▸ (key z).1 m, fun m => ⟨z, (key z).2 (by rwa [← e] at m), e⟩⟩
  · intro t _
    obtain ⟨y, m, e⟩ := r.address_eq (ratToFinite_mem_lattice_inv_iff_exists.2 ⟨t, (rfl : frac N t = _)⟩)
    rw [← h.add_eq _ (y := y) (by simpa [ne] using m), ← e]; congr 3; ext; simp [frac, mulVec, dotProduct, mul_sum, mul_left_comm]

theorem exists_shift (c : Crosses N G g α π) {U : Set (Fin n → 𝔸)} (dense : ∀ v, ∃ t, address g t - v ∈ U ∩ finite ⁻¹' (lattice (Fin n) 1 : Set (Fin n → 𝔸f))) (ne : N ≠ 0) (x) :
    ∃ b, ∃ v ∈ U, ∀ ψ, HasLevel N ψ → HasLevel N (ψ.shift v) ∧ ∀ j : ZMod p, order N G ψ ((j + b) • π + x) = order N G (ψ.shift v) (j • π) := by
  obtain ⟨A, B, r, d⟩ := c
  let z (i) : ℤ := (x i).val
  have int (z : Fin n → ℤ) : ratToFinite (z ·) ∈ lattice _ 1 := ratToFinite_mem_lattice.2 fun i => ⟨z i, one_mul _⟩
  obtain ⟨t, small, m⟩ := dense (-address G (z ·))
  rw [sub_neg_eq_add] at small m
  obtain ⟨t, rfl⟩ := (ratToFinite_mem_lattice_inv_iff_exists (N := 1) (t := t)).1 <| by
    rw [Set.mem_preimage, map_add, finite_address_eq, finite_address_eq] at m
    simpa using (integralGL_mem_iff r.integral).1 ((add_mem_cancel_right ((integralGL_mem_iff r.integral').2 (int z))).1 m)
  simp only [Nat.cast_one, inv_one, one_mul] at small m
  obtain ⟨y, mem, e⟩ := r.address_eq (int t)
  refine ⟨(α ·) ⬝ᵥ (t ·), _, small, fun ψ h => ⟨h.shift (one_le_lattice ne m), fun j => ?_⟩⟩
  rw [show (j + (fun i => (α i : ZMod p)) ⬝ᵥ fun i => (t i : ZMod p)) • π + x = j • π + fun i => ((A *ᵥ t + z) i : ZMod p) by
    rw [add_smul, ← (d.bijOn _).mapsTo (x := t) rfl]; ext; simp [z, add_assoc], order_add ne]
  congr 1; ext u
  rw [ContinuousProfile.shift_apply, ContinuousProfile.shift_apply, ← h.add_eq (u + (_ + _)) (lattice_le N (by simp) mem), add_assoc, add_right_comm _ _ (𝔸.vec 0 y), ← e, ← map_add]
  congr 3; ext; simp [mulVec, dotProduct]

end Crosses

structure Coarse (p : Nat.Primes) (R R' : ℝ) (G : GL (Fin n) 𝔸) : Prop where
  integral : finiteGL G ∈ integralGL _
  le (i j) : |(realGL G).1 i j| ≤ R / (p : ℕ)
  inv_le (i j) : |(realGL G).1⁻¹ i j| ≤ (p : ℕ) * R'

theorem Coarse.abs_le (h : Coarse p R R' G) {t : Fin n → ℝ} (l : ∀ i, |((realGL G).1 *ᵥ t) i| ≤ K) (i) : |t i| ≤ n * ((p : ℕ) * R' * K) := by
  have : |((realGL G).1⁻¹ *ᵥ (realGL G).1 *ᵥ t) i| ≤ _ := abs_dotProduct_le (h.inv_le i) l
  rwa [mulVec_mulVec, nonsing_inv_mul _ (realGL G).det_ne_zero.isUnit, one_mulVec] at this

theorem Coarse.order_le [HasField n] (h : Coarse p R R' G) {w} (box : Boxed N K w ψ) (ne : N ≠ 0) (R0 : 0 ≤ R') (x : Fin n → ZMod p) : order N G ψ x ≤ (3 * (N * n * R' * K + 1)) ^ n * K := by
  classical
  have ⟨K0, p0⟩ := And.intro ((abs_nonneg _).trans (box.abs_le 0)) p.2.pos
  rw [order, finsum_cond_eq_sum_of_cond_iff (t := {z ∈ (vectors G ψ).preimage (frac N) fun _ _ _ _ e => by simpa [funext_iff, frac, ne] using e |
    (fun i => (z i : ZMod p)) = (N : ZMod p) • x}) _ fun pos => by
      rw [mem_filter]; exact (and_iff_right (Finset.mem_preimage.2 (mem_vectors.2 fun z => pos (by rw [z, max_self])))).symm]
  grw [sum_le_sum (g := fun _ => K) fun _ _ => max_le (le_of_abs_le (box.abs_le _)) K0, sum_const, nsmul_eq_mul, ← (card_cube (le_add_of_nonneg_left (by positivity))).2]
  gcongr ?_ * _
  refine Nat.cast_le.2 (card_le_card_of_injOn (fun z i => z i / (p : ℕ)) (fun z m => mem_cube.2 fun i => ?_) fun y a z b e => funext fun i => ?_)
  · have := h.abs_le (real_address G _ ▸ box.real_le (mem_vectors.1 (mem_preimage.1 (mem_filter.1 m).1))) i
    simp only [frac, Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast, Rat.cast_intCast, abs_mul, abs_inv, Nat.abs_cast] at this
    rw [inv_mul_le_iff₀ (by positivity)] at this
    replace : |(z i / (p : ℕ) : ℝ)| ≤ N * n * R' * K := by rw [abs_div, Nat.abs_cast, div_le_iff₀ (by positivity)]; linarith
    rw [show (fun z i => z i / (p : ℕ) : (Fin n → ℤ) → Fin n → ℤ) z i = ⌊(z i / (p : ℕ) : ℝ)⌋ by rw [Int.floor_div_natCast, Int.floor_intCast], _root_.abs_le]
    constructor <;> linarith [_root_.abs_le.1 this, Int.floor_le (z i / (p : ℕ) : ℝ), Int.lt_floor_add_one (z i / (p : ℕ) : ℝ)]
  · have := (ZMod.intCast_eq_intCast_iff' ..).1 (congrFun ((mem_filter.1 a).2.trans (mem_filter.1 b).2.symm) i)
    rw [← Int.emod_add_mul_ediv (y i) (p : ℕ), this, show y i / _ = _ from congrFun e i, Int.emod_add_mul_ediv]

def Separates (l : ℝ) (π : Fin n → ZMod p) : Prop := ∀ t ∈ cube n l, π ⬝ᵥ (t ·) = 0 → t = 0

theorem Separates.ne_zero (h : Separates l π) (o : 1 ≤ l) (i) : π i ≠ 0 := fun z => by
  simpa using h (Pi.single i 1) (mem_cube.2 fun j => by by_cases e : j = i <;> simp [e] <;> linarith) (by simpa [dotProduct, Pi.single_apply])

section
open NumberField
variable [HasField n] {σ : 𝓞 (Fld n) →+* ZMod p} {Θ : Matrix (Fin n) (Fin n) ℤ}

variable (σ g α) in
def Lifts : Prop := ∃ β, intDir β ∈ linearAt g ∧ ∀ i, σ (β i) = α i

theorem exists_crosses (int : finiteGL G ∈ integralGL _) (unit : (N : ZMod p) ≠ 0) (ne : π ≠ 0) (act : HasAction G Θ) (simple : IsSimple σ)
    (eigen : cast _ Θ *ᵥ π = σ (gen n) • π) : ∃ g α, Crosses N G g α π ∧ IsStable g ∧ Lifts g α σ := by
  obtain ⟨A, _, α, d, -⟩ := exists_dual (G := 1) (by simp) one_pos ne fun t h _ =>
    funext fun i => Int.abs_lt_one_iff.1 (by have := h i; rw [one_mulVec] at this; exact mod_cast this)
  rw [← vecMul_transpose, ← cast_transpose] at eigen
  have zero : Polynomial.aeval Θᵀ (genPoly n) = 0 := by rw [aeval_transpose, act.aeval_eq, transpose_zero]
  obtain ⟨Θ', a, b, c⟩ := d.exists_action eigen
  obtain ⟨m, -, comm, r⟩ := (Similar.transpose (d.exists_intertwiner eigen c a b zero (d.aeval_eq_zero a zero) simple)).exists_refines (M := Aᵀ) (N := N * N) p.2
    (by rw [← transpose_mul, ← a, transpose_mul]) ⟨_, d.transpose.det_mul.symm⟩ (by simpa [← ZMod.natCast_eq_zero_iff])
  have act' := act.mul comm
  exact ⟨_, fun i => (α i).val, ⟨_, _, r G int, by simpa using d.transpose⟩, act'.isStable,
    (act'.exists_lift simple ((vecMul_transpose ..).trans c)).imp fun _ h => ⟨h.1, by simp [h.2]⟩⟩

end

theorem eventually_crosses {P : GL (Fin n) 𝔸 → Prop} (h : ∀ᶠ g in recedingFilter n, P g) (R : ℝ) : ∀ᶠ l in atTop, ∀ {N : ℕ} {p R' G g α} {π : Fin n → ZMod (p : Nat.Primes)},
    Coarse p R R' G → Separates l π → Crosses N G g α π → P g := by
  obtain ⟨S, c, h⟩ := hasBasis_recedingFilter_dual.eventually_iff.1 h
  obtain ⟨K, k⟩ := (exists_bound_of_isCompact c).exists
  obtain ⟨M, f, ne⟩ := ((eventually_subset_lattice (c.image continuous_finite)).and divisible_ne_zero).exists
  filter_upwards [eventually_ge_atTop (M * (n * (K * R)))] with l big N p R' G g α π coarse sep ⟨A, B, r, d⟩
  have p0 := p.2.pos
  refine h fun t m => ?_
  set u := rat t ᵥ* g⁻¹.1
  have e : rat t = g.1ᵀ *ᵥ u := by rw [mulVec_transpose, vecMul_vecMul, g.inv_mul, vecMul_one]
  obtain ⟨z, rfl⟩ := (ratToFinite_mem_lattice_inv_iff_exists (N := M) (t := t)).1 (by
    rw [← finite_rat, e, finite_mulVec]; exact mulVec_mem_of_integral (fun i j => (mem_integralGL.1 r.integral).1 j i) (f _ ⟨u, m, rfl⟩))
  replace e : (fun i => (z i : ℝ)) = (M : ℝ) • ((real u).ofLp ᵥ* ((realGL G).1 * cast ℝ A)) := funext fun i => by
    have a := congr(real $e i)
    rw [real_mulVec, real_rat, realMap_apply] at a
    rw [show (realGL G).1 * cast ℝ A = _ from r.real_eq, ← mulVec_transpose]
    exact (inv_mul_eq_iff_eq_mul₀ (mod_cast ne)).1 (Eq.trans (by simp) a)
  suffices Bᵀ *ᵥ z = 0 by simp [eq_zero_of_mulVec_eq_zero (Int.natAbs_ne_zero.1 (d.transpose.det_eq.trans_ne p0.ne')) this, funext_iff]
  refine sep _ (mem_cube.2 fun i => ?_) (by rw [← cast_mulVec, dotProduct_mulVec, d.transpose.vecMul_eq, zero_dotProduct])
  have : ((Bᵀ *ᵥ z) i : ℝ) = M * (p : ℕ) * ((real u).ofLp ᵥ* (realGL G).1) i := by
    rw [← congrFun (cast_mulVec (A := ℝ) Bᵀ z) i, show cast ℝ Bᵀ = (cast ℝ B)ᵀ from rfl, mulVec_transpose, e, smul_vecMul, vecMul_vecMul, mul_assoc, ← map_mul, d.mul_eq,
      map_zsmul, _root_.map_one, mul_smul_one, vecMul_smul]; simp [mul_assoc]
  grw [this, abs_mul, vecMul, abs_dotProduct_le (k u m) (coarse.le · i), ← big, abs_of_nonneg (by positivity)]; exact le_of_eq (by field_simp)

theorem eventually_separates (n : ℕ) [HasField n] (l R' : ℝ) : ∀ᶠ X in atTop, ∀ {N p R G g α} {π : Fin n → ZMod (p : Nat.Primes)}, Shaped X g → Coarse p R R' G → Crosses N G g α π →
    Separates l π := by
  have lim := ((((tendsto_const_nhds (x := (n - 1).factorial * shape n ^ (n - 1))).div_atTop (g := fun X : ℝ => X) tendsto_id).const_mul (n * (n * R') * l)))
  filter_upwards [lim.eventually_lt_const (u := 1) (by simp)] with X small N p R G g α π s c ⟨A, B, r, d⟩ t m z
  refine (d.transpose.bijOn 0).injOn z (by simp [dotProduct]) (funext fun i => ?_)
  simp only [mulVec_zero]
  refine Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (by simpa using congrFun ((d.transpose.bijOn 0).mapsTo z) i)) ((Int.cast_lt (R := ℝ)).1 ?_)
  have e : cast ℝ A = (realGL G).1⁻¹ * (realGL g).1 := by rw [← r.real_eq, nonsing_inv_mul_cancel_left _ _ (realGL G).det_ne_zero.isUnit]; rfl
  rw [Int.cast_abs, ← congrFun (cast_mulVec (A := ℝ) Aᵀ t) i, Int.cast_natCast]
  refine (abs_dotProduct_le (a := (cast ℝ A · i)) (fun j => congr(|$e j i|).trans_le (abs_dotProduct_le (c.inv_le j) (s.abs_le · i))) (mem_cube.1 m)).trans_lt ?_
  linear_combination mul_lt_mul_of_pos_left small (mod_cast p.2.pos : (0 : ℝ) < (p : ℕ))

theorem exists_coarse (n : ℕ) [HasField n] [NeZero n] : ∃ C ≥ (0 : ℝ), ∃ C' ≥ (0 : ℝ), ∀ {N : ℕ} {p : Nat.Primes} {X E S g} {α : Fin n → ℤ}, Shaped X g → 1 ≤ E → 1 ≤ S → (N : ZMod p) ≠ 0 →
    ((p : ℕ) : ℝ) ∈ Set.Icc (S * (E * X) ^ n) (3 * (S * (E * X) ^ n)) → Separates (E * X) (α · : _ → ZMod p) →
      ∀ {σ : _ →+* ZMod p}, IsSimple σ → Lifts g α σ → ∃ G, ∃ π : Fin n → ZMod p, Crosses N G g α π ∧ (∃ Θ, HasAction G Θ ∧ cast _ Θ *ᵥ π = σ (gen n) • π) ∧
        Coarse p (C * S * E) (C' * S ^ (n - 1) / E) G := by
  have ⟨n0, s1⟩ := And.intro (NeZero.pos n) (one_le_shape n)
  obtain ⟨C, C0, eC⟩ : ∃ C : ℝ, 0 ≤ C ∧ C = 6 * n ^ n * (n * shape n) ^ (n - 1) := ⟨_, by positivity, rfl⟩
  refine ⟨C, C0, 2 * (n - 1).factorial * C ^ (n - 1), by positivity, fun {N p X E S g α} s E1 S1 unit ⟨lo, hi⟩ sep σ simple ⟨β, lin, res⟩ => ?_⟩
  have ⟨X0, p0⟩ := And.intro s.pos p.2.pos
  obtain ⟨A, B, π, d, le⟩ := exists_dual (l := E / (n * shape n)) (α := (α · : _ → ZMod p)) (realGL g).det_ne_zero (by positivity)
    (fun z => sep.ne_zero (one_le_mul_of_one_le_of_one_le E1 s.one_le) 0 (congrFun z 0))
    fun t h => sep t (mem_cube.2 fun i => (s.abs_vector_le (fun i => (h i).le) i).trans_eq (by field_simp))
  obtain ⟨Θ, act⟩ := exists_hasAction s.stable s.integral
  have eigen := act.vecMul_res lin σ
  rw [show σ ∘ β = _ from funext res] at eigen
  obtain ⟨Θ', a, b, eigen'⟩ := d.exists_action eigen
  obtain ⟨m, i, comm, r⟩ := Similar.exists_refines (N := N * N) (d.exists_intertwiner eigen eigen' a b act.aeval_eq (d.aeval_eq_zero a act.aeval_eq) simple) p.2 a
    ⟨_, d.det_mul.symm⟩ (by simpa [← ZMod.natCast_eq_zero_iff])
  replace act := act.mul_inv comm
  replace r := r (g * m⁻¹) (by simpa using mul_mem s.integral (inv_mem i))
  rw [inv_mul_cancel_right] at r
  generalize g * m⁻¹ = G at r act
  have c : Crosses N G g α π := ⟨A, B, r, d⟩
  replace le (i j) : |(realGL G).1 i j| ≤ C * S * E / (p : ℕ) := by
    have := le i j
    rw [← inv_inv |(realGL g).1.det|, ← density_of_integral s.integral, ← show (realGL G).1 * cast ℝ A = _ from r.real_eq, mul_assoc, ← map_mul, d.mul_eq, map_zsmul,
      _root_.map_one, mul_smul_one, Matrix.smul_apply, zsmul_eq_mul, Int.cast_natCast, abs_mul, Nat.abs_cast] at this
    grw [le_div_iff₀' (by positivity), this, ← s.le_density, hi, eC, div_pow, mul_pow E, ← mul_pow_sub_one n0.ne' E]; exact le_of_eq (by field_simp; ring)
  refine ⟨G, π, c, ⟨Θ', act, eigen'⟩, r.integral', le, fun i j => (abs_inv_le le i j).trans ?_⟩
  have dense : density G ≤ (p : ℕ) ^ n * 2 / E ^ n := by
    have := c.density_eq ▸ s.density_le
    grw [div_le_iff₀ (by positivity), ← le_div_iff₀ (by positivity)] at this
    refine this.trans ((div_le_div_of_nonneg_left (by positivity) (by positivity) ((le_mul_of_one_le_left (by positivity) S1).trans lo)).trans_eq ?_)
    rw [mul_pow]; field_simp
  grw [div_eq_mul_inv _ |_|, ← density_of_integral r.integral', dense, ← mul_pow_sub_one n0.ne' E, ← mul_pow_sub_one n0.ne' ((p : ℕ) : ℝ)]
  simp only [div_pow, mul_pow]; exact le_of_eq (by field_simp)

theorem Crosses.move (c : Crosses N G g α π) (int : finiteGL G' ∈ integralGL _) (level : ∀ i j, (finiteGL G').1 i j - (finiteGL G).1 i j ∈ multiples (N * N : ℕ)) :
    ∃ g', Crosses N G' g' α π ∧ ∀ t, finite (address g' t) = finite (address g t) ∧
      ∃ z, (real (address g' t)).ofLp = (realGL G').1 *ᵥ z ∧ (real (address g t)).ofLp = (realGL G).1 *ᵥ z := by
  obtain ⟨A, B, r, d⟩ := c
  have r' : Refines (N * N) A (joinGL (realGL G' * ((realGL G)⁻¹ * realGL g)) (finiteGL g)) G' := ⟨by simpa using r.integral, int,
    by rw [realGL_joinGL, Units.val_mul, Units.val_mul, ← r.real_eq, Units.inv_mul_cancel_left], fun i j => by
      convert add_mem (r.congr i j) (sum_mem (t := univ) fun k _ => zsmul_mem (level i k) (A k j)) using 1
      simp only [finiteGL_joinGL, Matrix.sub_apply, Matrix.mul_apply, map_apply, zsmul_eq_mul', sub_mul, sum_sub_distrib]; abel⟩
  exact ⟨_, ⟨A, B, r', d⟩, fun t => ⟨by simp [finite_address_eq], A.map (↑) *ᵥ (t ·), by simp only [real_address, mulVec_mulVec, r.real_eq, r'.real_eq, and_self]⟩⟩

end Grand.Growth
