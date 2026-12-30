import Gln.GaussianModel.AllRanks.MirrorAutomorphism.PoleIdele
import Gln.GaussianModel.AllRanks.ShtukaField.LatticeReductionTheory
import Gln.GaussianModel.AllRanks.TestFunctions.Fourier
import Gln.GaussianModel.AllRanks.Line.AdelicCoordinates

namespace Grand
open Filter Topology 𝔸 Matrix Far Mirror
open scoped Pointwise
noncomputable section

variable {n N : ℕ} {p : Nat.Primes} {α π : Fin n → ℤ} {g : GL (Fin n) 𝔸} {K : Set (Fin n → 𝔸)} {B : ℝ}

local instance Mirror.factPrime (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

namespace Mirror
variable {R : Type} [CommRing R] (d : α ⬝ᵥ π = 1)

theorem cast_dot (α π : Fin n → ℤ) : (α · : _ → R) ⬝ᵥ (π ·) = (α ⬝ᵥ π : ℤ) := by simp [dotProduct]

def dilation : R →* Matrix (Fin n) (Fin n) R where
  toFun u := 1 + (u - 1) • vecMulVec (π · : _ → R) (α ·)
  map_one' := by simp
  map_mul' u v := by
    simp only [mul_add, add_mul, smul_mul_smul, vecMulVec_mul_vecMulVec, cast_dot, d, Int.cast_one, one_smul, one_mul, mul_one]
    module

theorem dilation_apply (u : R) : dilation d u = 1 + (u - 1) • vecMulVec (π · : _ → R) (α ·) := rfl

theorem dilation_mulVec (u : R) (x) : dilation d u *ᵥ x = x + ((u - 1) * ((α · : _ → R) ⬝ᵥ x)) • (π · : _ → R) := by
  simp [dilation_apply, add_mulVec, smul_mulVec, vecMulVec_mulVec, mul_smul]

theorem det_dilation (u : R) : (dilation d u).det = u := by
  rw [dilation_apply, ← smul_vecMulVec, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow]
  simp [cast_dot, d]

theorem dualGL_dilation (u : 𝔸ˣ) : dualGL (Units.map (dilation d) u) = (Units.map (dilation ((dotProduct_comm ..).trans d)) u)⁻¹ :=
  Units.ext (show (dilation d u⁻¹.1)ᵀ = dilation _ u⁻¹.1 by simp [dilation_apply])

theorem integral_dilation : finiteGL (Units.map (dilation d) (pole p)) ∈ integralGL _ := by
  have {u : 𝔸} (m : u.2 ∈ Zhat) i j : dilation d u i j ∈ Zhat.comap (RingHom.snd ℝ 𝔸f) :=
    add_mem (by rw [one_apply]; split <;> simp) (mul_mem (sub_mem m (one_mem _)) (mul_mem (intCast_mem ..) (intCast_mem ..)))
  exact mem_integralGL.2 ⟨this pole_mem, this pole_inv_mem⟩

theorem integral_dual (m : finiteGL g ∈ integralGL _) : finiteGL (dualGL g) ∈ integralGL _ :=
  mem_integralGL.2 ⟨fun i j => (mem_integralGL.1 m).2 j i, fun i j => (mem_integralGL.1 m).1 j i⟩

def res (p : Nat.Primes) (α : Fin n → ℤ) (t : Fin n → ℚ) : ZMod p := ((α ·) ⬝ᵥ t : ℚ)

theorem exists_integer (c : IsCompact K) : ∃ N : ℕ, N ≠ 0 ∧ ∃ B, ∀ g, finiteGL g ∈ integralGL _ → ∀ t, address g t ∈ K →
    ∃ z : Fin n → ℤ, (N : ℚ) • t = (z · : _ → ℚ) ∧ ‖real (address g (z ·))‖ ≤ B := by
  obtain ⟨N, z, h⟩ := (divisible_ne_zero.and (eventually_subset_lattice (c.image continuous_finite))).exists
  obtain ⟨B, b⟩ := c.exists_bound_of_continuousOn (f := fun u => real ((N : ℚ) • u)) (by fun_prop)
  refine ⟨N, z, B, fun g i t m => ?_⟩
  have := h _ ⟨_, m, rfl⟩
  rw [address_apply, finite_mulVec] at this
  choose a e using ratToFinite_mem_lattice.1 ((integralGL_mem_iff i).1 this)
  have e : (N : ℚ) • t = (a · : _ → ℚ) := by ext i; simp [← e, z]
  exact ⟨a, e, by rw [← e, map_smul]; exact b _ m⟩

theorem hasResidue_of_eq (α : Fin n → ℤ) {t : Fin n → ℚ} {z : Fin n → ℤ} (e : (N : ℚ) • t = (z · : _ → ℚ)) (u : (N : ZMod p) ≠ 0) :
    HasResidue N ((α ·) ⬝ᵥ t) (res p α t) ∧ N * res p α t = (α ⬝ᵥ z : ℤ) := by
  have : HasResidue N ((α ·) ⬝ᵥ t) ((α ⬝ᵥ z : ℤ) / N : ZMod p) := ⟨α ⬝ᵥ z, by rw [← cast_dot, ← e]; simp, mul_div_cancel₀ _ u⟩
  rw [res, this.cast_eq u]
  exact ⟨this, mul_div_cancel₀ _ u⟩

theorem natCast_ne_zero (z : N ≠ 0) (l : (N : ℝ) < p) : (N : ZMod p) ≠ 0 :=
  mt (ZMod.natCast_eq_zero_iff ..).1 (Nat.not_dvd_of_pos_of_lt z.bot_lt (Nat.cast_lt.1 l))

theorem eventually_hasResidue (c : IsCompact K) : ∃ N ≠ 0, ∀ᶠ B : ℝ in atTop, ∀ p : Nat.Primes, B ≤ p → ((N : ℕ) : ZMod p) ≠ 0 ∧
    ∀ g, finiteGL g ∈ integralGL _ → ∀ α t, address g t ∈ K → HasResidue N ((α · : _ → ℚ) ⬝ᵥ t) (res p α t) :=
  let ⟨N, z, _, h⟩ := exists_integer c
  ⟨N, z, (eventually_gt_atTop (N : ℝ)).mono fun _ b _ l => have u := natCast_ne_zero z (b.trans_le l)
    ⟨u, fun g i α t m => (h g i t m).elim fun _ e => (hasResidue_of_eq α e.1 u).1⟩⟩

theorem eventually_res_add (c : IsCompact K) : ∀ᶠ B : ℝ in atTop, ∀ p : Nat.Primes, B ≤ p → ∀ g, finiteGL g ∈ integralGL _ →
    ∀ α s t, address g s ∈ K → address g t ∈ K → res p α (s + t) = res p α s + res p α t :=
  let ⟨_, _, h⟩ := eventually_hasResidue c
  h.mono fun _ h p l g i α s t a b => by rw [res, dotProduct_add, (((h p l).2 g i α s a).add ((h p l).2 g i α t b)).cast_eq (h p l).1]

def angle (k : ZMod p) : 𝕋 := phase ((k.val : ℚ) • (pole p).1)

end Mirror

structure Crossing (n : ℕ) (p : Nat.Primes) where
  (g h : GL (Fin n) 𝔸)
  (α π : Fin n → ℤ)
  dot : α ⬝ᵥ π = 1
  integral_h : finiteGL h ∈ integralGL _
  g_eq : g = dualGL h * Units.map (dilation dot) (pole p)

namespace Crossing
variable (c : Crossing n p)

theorem integral_g : finiteGL c.g ∈ integralGL _ := by rw [c.g_eq, map_mul]; exact mul_mem (integral_dual c.integral_h) (integral_dilation _)

@[simps] def swap : Crossing n p := ⟨c.h, c.g, c.π, c.α, (dotProduct_comm ..).trans c.dot, c.integral_g, by
  conv_rhs => rw [c.g_eq, map_mul, dualGL_dilation, inv_mul_cancel_right]
  rfl⟩

@[simp] theorem swap_swap : c.swap.swap = c := rfl

theorem density_mul : density c.g * density c.h = p := by
  have a : absDet (Units.map (dilation c.dot) (pole p)) = (p : ℝ)⁻¹ :=
    (congrArg inorm (Units.ext (det_dilation c.dot _))).trans (by simp [inorm_of_unit pole_mem pole_inv_mem])
  have b : absDet (dualGL c.h) = absDet c.h⁻¹ := congrArg inorm (Units.ext (det_transpose _))
  rw [c.g_eq]; simp [density, a, b, (absDet_pos c.h).ne']

theorem address_eq (t) : address c.g t = (dualGL c.h).1 *ᵥ (rat t + ((c.α ·) ⬝ᵥ t : ℚ) • ((pole p).1 - 1) • rat (c.π ·)) := by
  rw [c.g_eq, address_mul, address_apply, Units.coe_map, dilation_mulVec, ← smul_assoc, Algebra.smul_def (A := 𝔸), mul_comm]
  congr <;> simp only [dotProduct, funext_iff, map_sum, map_mul, map_intCast, rat_apply, implies_true]

theorem address_dot (l t) : address c.h l ⬝ᵥ address c.g t = algebraMap ℚ 𝔸 (l ⬝ᵥ t) + ((c.π · : _ → ℚ) ⬝ᵥ l * (c.α · : _ → ℚ) ⬝ᵥ t) • ((pole p).1 - 1) := by
  have r (s t : Fin n → ℚ) : rat s ⬝ᵥ rat t = algebraMap ℚ 𝔸 (s ⬝ᵥ t) := by simp [dotProduct]
  have : address c.h l ᵥ* (dualGL c.h).1 = rat l := (vecMul_transpose ..).trans (by rw [address_apply, mulVec_mulVec, c.h.inv_mul, one_mulVec])
  rw [c.address_eq, dotProduct_mulVec, this, dotProduct_add, dotProduct_smul, dotProduct_smul, r, r, dotProduct_comm l (c.π ·)]
  simp only [Algebra.smul_def, map_mul, Algebra.algebraMap_self, RingHom.id_apply]; ring

structure Apart (B : ℝ) : Prop where
  le : B ≤ p
  out (z : Fin n → ℤ) : ‖real (address (dualGL c.h) (z ·))‖ ≤ B → z = 0

theorem real_dual (z : Fin n → ℤ) : real (address c.g ((dilation c.dot (p : ℤ) *ᵥ z) ·)) = real (address (dualGL c.h) (z ·)) := by
  rw [eq_mul_inv_of_mul_eq c.g_eq.symm, address_mul, address_apply, real_mulVec, real_mulVec, ← map_inv, address_apply, Units.coe_map]
  congr 1; ext i
  simp [dilation_mulVec, dotProduct, Prod.fst_sum]

theorem apart_iff : c.Apart B ↔ B ≤ p ∧ ∀ z : Fin n → ℤ, ‖real (address c.g (z ·))‖ ≤ B → (p : ℤ) ∣ c.α ⬝ᵥ z → z = 0 := by
  refine ⟨fun a => ⟨a.le, fun z b ⟨k, e⟩ => ?_⟩, fun a => ⟨a.1, fun z b => ?_⟩⟩
  · have : dilation c.dot (p : ℤ) *ᵥ (z + ((1 - p) * k) • c.π) = z := by
      simp only [dilation_mulVec, Int.cast_id, dotProduct_add, dotProduct_smul, e, c.dot]; ext; simp; ring
    rw [← this, a.out (z + _) (by rwa [← real_dual, this]), mulVec_zero]
  have e := a.2 _ ((congrArg _ (c.real_dual z)).trans_le b)
  have d : c.α ⬝ᵥ dilation c.dot (p : ℤ) *ᵥ z = p * c.α ⬝ᵥ z := by
    simp only [dilation_mulVec, Int.cast_id, dotProduct_add, dotProduct_smul, c.dot, smul_eq_mul]; ring
  have e := e ⟨_, d⟩
  have d : c.α ⬝ᵥ z = 0 := by simpa [e, p.2.ne_zero] using d.symm
  simpa [dilation_mulVec, d] using e

theorem eventually_recedingFilter {S : Set (GL (Fin n) 𝔸)} (m : S ∈ recedingFilter n) : ∀ᶠ B in atTop, ∀ p (c : Crossing n p), c.Apart B → c.h ∈ S := by
  obtain ⟨K, k, l⟩ := hasBasis_recedingFilter_dual.mem_iff.1 m
  obtain ⟨N, z, B, h⟩ := exists_integer k
  filter_upwards [eventually_ge_atTop B] with B' b p c a
  refine l fun t m => ?_
  obtain ⟨y, e, r⟩ := h _ (integral_dual c.integral_h) t (by rw [← mulVec_transpose] at m; exact m)
  simpa [a.out y (r.trans b), funext_iff, z] using e

theorem eventually_injOn (k : IsCompact K) : ∀ᶠ B in atTop, ∀ p (c : Crossing n p), c.Apart B → Set.InjOn (res p c.α) (address c.g ⁻¹' K) := by
  obtain ⟨N, z, B, h⟩ := exists_integer (k.add k.neg)
  filter_upwards [eventually_ge_atTop B, eventually_gt_atTop (N : ℝ), eventually_res_add ((k.add k.neg).union k)] with B' b l add p c a s ms t mt e
  have m : address c.g (s - t) ∈ K + -K := by rw [map_sub, sub_eq_add_neg]; exact Set.add_mem_add ms (Set.neg_mem_neg.2 mt)
  obtain ⟨y, o, r⟩ := h _ c.integral_g (s - t) m
  have u := add p a.le _ c.integral_g c.α (s - t) t (.inl m) (.inr mt)
  rw [sub_add_cancel, e, right_eq_add] at u
  have := (c.apart_iff.1 a).2 y (r.trans b) (by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← (hasResidue_of_eq c.α o (natCast_ne_zero z (l.trans_le a.le))).2, u, mul_zero])
  simpa [this, funext_iff, z, sub_eq_zero] using o

theorem eventually_angle (k : IsCompact K) {U : Set 𝕋} (m : U ∈ 𝓝 0) : ∀ᶠ B : ℝ in atTop, ∀ (p : Nat.Primes) (c : Crossing n p), B ≤ p →
    ∀ l t k, address c.h l ∈ K → address c.g t ∈ K → angle k + phase (address c.h l ⬝ᵥ address c.g t) - angle (k + res p c.π l * res p c.α t) ∈ U := by
  obtain ⟨N, z, h⟩ := eventually_hasResidue k
  filter_upwards [h, eventually_pole ((continuous_phase.tendsto' 0 0 (map_zero _)) m) (mul_ne_zero z z)] with B h s p c b l t k ml mt
  obtain ⟨r, e⟩ := s p b _ _ ((HasResidue.val _ k).add (((h p b).2 _ c.integral_h c.π l ml).mul ((h p b).2 _ c.integral_g c.α t mt)))
  have o q : phase (algebraMap ℚ 𝔸 q) = 0 := phase_eq_zero.2 ⟨q, rfl⟩
  have one : phase 1 = 0 := by simpa only [map_one] using o 1
  simpa only [Set.mem_preimage, angle, address_dot, map_sub, map_add, map_smul, o, one, sub_zero, zero_add, sub_smul, add_smul] using e

end Crossing
end
end Grand
