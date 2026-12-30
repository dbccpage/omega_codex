import Gln.GaussianModel.AllRanks.MirrorAutomorphism.Crossing

namespace Grand
open Filter Topology 𝔸 Matrix Far Mirror
noncomputable section
attribute [local instance] Mirror.factPrime

variable {n N : ℕ} {p : Nat.Primes} {g : GL (Fin n) 𝔸} {K U : Set (Fin n → 𝔸)} {B : ℝ} {q q' : ℚ} {j j' : ZMod p} {t : Fin n → ℚ}

namespace Mirror

theorem HasResidue.sub : HasResidue N q j → HasResidue N q' j' → HasResidue N (q - q') (j - j')
  | ⟨a, h⟩, ⟨b, k⟩ => ⟨a - b, by simp [mul_sub, h, k]⟩

theorem HasResidue.exists_eq (z : N ≠ 0) : HasResidue N q j → ∃ k : ℤ, (q - j.val) / p = k / N
  | ⟨a, e, e'⟩ => by
    obtain ⟨k, d⟩ : ((p : ℕ) : ℤ) ∣ a - N * j.val := by simp [← ZMod.intCast_zmod_eq_zero_iff_dvd, e']
    have := congr(($d : ℚ))
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ← e] at this
    exact ⟨k, by rw [div_eq_div_iff (by simp [p.2.ne_zero]) (by simpa)]; linear_combination this⟩

theorem address_mem_lattice (i : finiteGL g ∈ integralGL _) : finite (address g t) ∈ lattice _ q ↔ ratToFinite t ∈ lattice _ q := by
  rw [address_apply, finite_mulVec]; exact integralGL_mem_iff i

theorem hasResidue_of_lattice (α : Fin n → ℤ) (u : (N : ZMod p) ≠ 0) (m : ratToFinite t ∈ lattice _ (N : ℚ)⁻¹) : HasResidue N ((α ·) ⬝ᵥ t) (res p α t) := by
  choose a e using ratToFinite_mem_lattice.1 m
  exact (hasResidue_of_eq α (z := a) (by ext i; simp [← e, show N ≠ 0 from fun e => u (by simp [e])]) u).1

end Mirror

namespace Crossing
variable (c : Crossing n p) {e : Fin n → ℤ} (d : c.α ⬝ᵥ e = 0) (a : ZMod p)

@[simps h α π] def shear : Crossing n p :=
  ⟨_, c.h, c.α, c.π + (a.val : ℤ) • e, by rw [dotProduct_add, dotProduct_smul, d, c.dot]; simp, c.integral_h, rfl⟩

@[simp] theorem shear_zero : c.shear d 0 = c := by obtain ⟨_, _, _, _, _, _, rfl⟩ := c; simp [shear]

theorem density_shear : density (c.shear d a).g = density c.g :=
  mul_right_cancel₀ (density_pos c.h).ne' ((c.shear d a).density_mul.trans c.density_mul.symm)

theorem Apart.shear {c : Crossing n p} (h : c.Apart B) (d : c.α ⬝ᵥ e = 0) (a) : (c.shear d a).Apart B := ⟨h.le, h.out⟩

variable (e) in
def row (q : ℚ) (t : Fin n → ℚ) : Fin n → 𝔸 := address c.g t + q • ((pole p).1 - 1) • address c.g (e ·)

theorem address_shear (t) : address (c.shear d a).g t = c.row e (a.val * (c.α · : _ → ℚ) ⬝ᵥ t) t := by
  have : ((c.π + (a.val : ℤ) • e) · : _ → ℚ) = (c.π · : _ → ℚ) + (a.val : ℚ) • (e · : _ → ℚ) := by ext; simp [-ZMod.natCast_val]
  simp only [row, address_eq, shear_h, shear_α, shear_π, this, cast_dot, d, Int.cast_zero, zero_smul, add_zero, map_add, map_smul, ← mulVec_smul, ← mulVec_add]
  refine congrArg _ ?_
  rw [smul_add, smul_comm _ (a.val : ℚ), smul_add, smul_smul, mul_comm, add_assoc]

theorem row_mem_lattice (z : N ≠ 0) (k : ℕ) : finite (c.row e k t) ∈ lattice _ (N : ℚ)⁻¹ ↔ ratToFinite t ∈ lattice _ (N : ℚ)⁻¹ := by
  rw [row, map_add, Nat.cast_smul_eq_nsmul, map_nsmul, add_mem_cancel_right (nsmul_mem (one_le_lattice z (mem_lattice_one.2 fun i => ?_)) k),
    address_mem_lattice c.integral_g]
  exact mul_mem (sub_mem pole_mem (one_mem _)) (mem_lattice_one.1 ((address_mem_lattice c.integral_g).2 (ratToFinite_mem_lattice.2 (by simp))) i)

theorem eventually_shear (k : IsCompact K) (u : U ∈ 𝓝 0) : ∀ᶠ B in atTop, ∀ p (c : Crossing n p) e (d : c.α ⬝ᵥ e = 0) a, (c.shear d a).swap.Apart B →
    ∀ k : ZMod p, ∃ (σ : Equiv.Perm _) (b : _), ∀ t, address (c.shear d a).g t ∈ K ∨ c.row e (k + a * res p c.α (σ t)).val (σ t) ∈ K →
      res p c.α (σ t) = res p c.α t + b ∧ c.row e (k + a * res p c.α (σ t)).val (σ t) - address (c.shear d a).g t ∈ U := by
  obtain ⟨V, v, sub⟩ := exists_nhds_half_neg u
  obtain ⟨N, z, low⟩ := (divisible_ne_zero.and (eventually_subset_lattice (k.image continuous_finite))).exists
  obtain ⟨M, z', small⟩ := (divisible_ne_zero.and (eventually_lattice_subset ((continuous_vec continuous_const continuous_id).tendsto' 0 0 vec_zero v))).exists
  filter_upwards [eventually_gt_atTop (N : ℝ), eventually_gt_atTop ((N * M : ℕ) : ℝ), eventually_recedingFilter (eventually_dense (inter_mem v
    (continuous_finite.tendsto 0 ((isOpen_lattice (q := (N : ℚ)⁻¹) (by simpa)).mem_nhds (zero_mem _)))))] with B b b' dense p c e d a apart k
  have unit := natCast_ne_zero z (b.trans_le apart.le)
  obtain ⟨s, near, int⟩ := dense _ _ apart (-c.row e k.val 0)
  rw [swap_h, sub_neg_eq_add] at near int
  rw [Set.mem_preimage, map_add, SetLike.mem_coe, add_mem_cancel_right ((c.row_mem_lattice z _).2 (by simp)), address_mem_lattice (integral_g _)] at int
  let m (x : ℚ) : ℚ := (k.val + a.val * x - (k + a * x).val) / p
  have site (t : Fin n → ℚ) (x : ℚ) : (c.α · : _ → ℚ) ⬝ᵥ (t + x • (e · : _ → ℚ)) = (c.α · : _ → ℚ) ⬝ᵥ t := by simp [cast_dot, d]
  let f (x : ℚ) (t : Fin n → ℚ) := t + (x * m ((c.α · : _ → ℚ) ⬝ᵥ t)) • (e · : _ → ℚ)
  refine ⟨(Equiv.addRight s).trans ⟨f (1 - p), f (p - 1), fun _ => by simp only [f, site]; module, fun _ => by simp only [f, site]; module⟩, res p c.α s, fun t h => ?_⟩
  have r : res p c.α (f (1 - p) (t + s)) = res p c.α (t + s) := congrArg Rat.cast (site ..)
  simp only [Equiv.trans_apply, Equiv.coe_addRight, Equiv.coe_fn_mk, r] at h ⊢
  have has : HasResidue N ((c.α ·) ⬝ᵥ (t + s)) (res p c.α (t + s)) := h.elim
    (fun h => hasResidue_of_lattice _ unit (by rw [map_add]; exact add_mem ((address_mem_lattice (integral_g _)).1 (low _ ⟨_, h, rfl⟩)) int))
    fun h => by simpa only [r, f, site] using hasResidue_of_lattice c.α unit ((c.row_mem_lattice z _).1 (low _ ⟨_, h, rfl⟩))
  refine ⟨eq_add_of_sub_eq (by rw [← (has.sub (hasResidue_of_lattice _ unit int)).cast_eq unit, dotProduct_add, add_sub_cancel_right]; rfl), ?_⟩
  obtain ⟨y, q⟩ := ((HasResidue.val N k).add (one_mul N ▸ (HasResidue.val 1 a).mul has)).exists_eq z
  have tiny : m ((c.α ·) ⬝ᵥ (t + s)) • ((p : ℚ) • (pole p).1 • address c.g (e ·) - address c.g (e ·)) ∈ V := by
    rw [show m _ = _ from q]
    convert Set.mem_preimage.1 (small _ (mem_lattice.2 fun i => multiples_le (q := M) y (by push_cast; field_simp) (smul_mem_multiples (y / N) (mul_mem_multiples
      (pole_mem_multiples (Nat.not_dvd_of_pos_of_lt (by positivity) (Nat.cast_lt.1 (b'.trans_le apart.le))))
      (mem_lattice.1 ((address_mem_lattice (t := (e ·)) (q := 1) c.integral_g).2 (ratToFinite_mem_lattice.2 (by simp))) i))))) using 1
    ext <;> simp [Nat.cast_smul_eq_nsmul, p.2.ne_zero, sub_mul, mul_assoc, mul_left_comm]
  convert sub _ near _ tiny using 1
  have : ((k + a * res p c.α (t + s)).val : ℚ) = k.val + a.val * ((c.α · : _ → ℚ) ⬝ᵥ t + (c.α · : _ → ℚ) ⬝ᵥ s) - p * m ((c.α ·) ⬝ᵥ (t + s)) := by
    rw [mul_div_cancel₀ _ (by simp [p.2.ne_zero]), ← dotProduct_add, sub_sub_cancel]; rfl
  simp only [address_shear, row, this, f, map_add, map_smul, map_zero, sub_smul _ (1 : 𝔸), one_smul]
  generalize (pole p).1 • address c.g (e ·) = w
  module

end Crossing
end
end Grand
