import Gln.GaussianModel.AllRanks.ShtukaField.Refinements.Defs
import Mathlib.Topology.Algebra.Semigroup

noncomputable section
namespace Grand.Far
open Filter Topology 𝔸 Matrix Function

variable {n N : ℕ} {g g' : GL (Fin n) 𝔸} {M : Matrix (Fin n) (Fin n) ℤ} {A A' : GL (Fin n) ℝ} {k k' : GL (Fin n) Zhat}

abbrev Res (N : ℕ) := Zhat ⧸ Ideal.span {(N : Zhat)}

def res (N : ℕ) : Matrix (Fin n) (Fin n) Zhat →+* Matrix (Fin n) (Fin n) (Res N) := (Ideal.Quotient.mk _).mapMatrix

@[simp] theorem res_int : res N (M.map (↑)) = M.map (↑) := by ext; simp [res]

@[simp] theorem natCast_res : (N : Res N) = 0 := by rw [← map_natCast (Ideal.Quotient.mk _)]; exact Ideal.Quotient.mk_singleton_self _

theorem mk_eq_zero {x : Zhat} : (Ideal.Quotient.mk _ x : Res N) = 0 ↔ x.1 ∈ multiples N := by
  rw [Ideal.Quotient.eq_zero_iff_dvd, mem_multiples]; simp [Dvd.dvd, Subtype.ext_iff, Nat.cast_smul_eq_nsmul, eq_comm]

theorem intCast_res_eq_zero {m : ℤ} : (m : Res N) = 0 ↔ (N : ℤ) ∣ m := by
  rw [← map_intCast (Ideal.Quotient.mk (.span {(N : Zhat)})), mk_eq_zero, Subring.coe_intCast, ← map_intCast (algebraMap ℚ 𝔸f), algebraMap_mem_multiples]
  exact exists_congr fun _ => by rw [eq_comm]; norm_cast

theorem intCast_res_surjective (z : N ≠ 0) : Surjective (Int.cast : ℤ → Res N) := Ideal.Quotient.mk_surjective.forall.2 fun x =>
  (exists_int_sub_mem (mem_multiples_one.2 x.2) z).imp fun m h => by
    rw [eq_comm, ← sub_eq_zero, ← map_intCast (Ideal.Quotient.mk (.span {(N : Zhat)})), ← map_sub, mk_eq_zero]; simpa using h

theorem exists_res_eq {U : Matrix (Fin n) (Fin n) (Res N)} (u : IsUnit U) : ∃ k : GL (Fin n) Zhat, res N k.1 = U := by
  obtain ⟨M, rfl⟩ : ∃ M, res N M = U := ⟨U.map (surjInv Ideal.Quotient.mk_surjective), by ext; exact surjInv_eq Ideal.Quotient.mk_surjective _⟩
  rw [isUnit_iff_isUnit_det, res, ← RingHom.map_det, isUnit_iff_exists_inv, Ideal.Quotient.mk_surjective.exists] at u
  have : CompactSpace Zhat := isCompact_iff_compactSpace.1 isCompact_Zhat
  have c (d : Zhat) : IsClosed {x | d ∣ x} := by simpa [Set.range, Dvd.dvd, eq_comm] using (isCompact_range (continuous_const_mul d)).isClosed
  obtain ⟨e, ⟨⟨f, d⟩, one⟩, idem⟩ := exists_idempotent_in_compact_subsemigroup continuous_mul_const {e : Zhat | M.det ∣ e ∧ (Ideal.Quotient.mk _ e : Res N) = 1}
    (u.elim fun x h => ⟨_, dvd_mul_right _ x, h⟩)
    ((c _).inter (s₂ := {e : Zhat | (Ideal.Quotient.mk _ e : Res N) = 1})
      (by simpa [← Ideal.Quotient.eq_zero_iff_dvd, sub_eq_zero] using (c N).preimage (continuous_sub_right 1))).isCompact
    fun a x b y => ⟨x.1.mul_right _, by rw [map_mul, x.2, y.2, mul_one]⟩
  refine ⟨.mkOfMulEqOne (e • M + (1 - e) • 1) ((e * f) • M.adjugate + (1 - e) • 1) ?_, by ext; simp [res, one, Units.mkOfMulEqOne]⟩
  simp only [add_mul, mul_add, smul_mul_smul_comm, mul_adjugate, mul_one, one_mul]
  match_scalars
  · linear_combination (e + 2) * idem - e * e * d
  · linear_combination -f * idem
  · linear_combination -idem

def lat (A : GL (Fin n) ℝ) (k : GL (Fin n) Zhat) : GL (Fin n) 𝔸 := joinGL A (k.map Zhat.subtype)

@[simp] theorem realGL_lat : realGL (lat A k) = A := realGL_joinGL ..
@[simp] theorem lat_integral : finiteGL (lat A k) ∈ integralGL _ := ⟨k, (finiteGL_joinGL ..).symm⟩
theorem lat_mul : lat A k * lat A' k' = lat (A * A') (k * k') := by simp [lat, joinGL_mul]
theorem exists_lat (h : finiteGL g ∈ integralGL _) : ∃ A k, lat A k = g := let ⟨k, e⟩ := h; ⟨realGL g, k, by rw [lat, e, joinGL_parts]⟩
theorem shrink_lat (X : ℝ) : shrink n X * lat A k = lat (realGL (shrink n X) * A) k := eq_of_realGL_eq_of_finiteGL_eq (by simp) (by simp [lat])

theorem continuous_lat (k : GL (Fin n) Zhat) : Continuous (lat · k) :=
  continuous_joinGL (g := fun A => A) (k := fun _ => k.map Zhat.subtype) continuous_id' continuous_const

theorem lat_int (γ : GL (Fin n) ℤ) : lat (γ.map (Int.castRingHom _)) (γ.map (Int.castRingHom _)) = ratGL (γ.map (Int.castRingHom _)) := by
  ext <;> simp [lat, joinGL, ratGL]

theorem refines_lat (a : A'.1 * M.map (↑) = A.1) (b : res N k'.1 * M.map (↑) = res N k.1) : Refines N M (lat A k) (lat A' k') :=
  ⟨by simp, by simp, by simpa, fun i j => by
    rw [← res_int, ← map_mul, ← sub_eq_zero, ← map_sub] at b
    simpa [lat, mul_apply] using (mk_eq_zero (x := (k'.1 * M.map (Int.cast : ℤ → Zhat) - k.1) i j)).1 (congrFun₂ b i j)⟩

theorem exists_real_eq (h : M.det ≠ 0) : ∃ B : GL (Fin n) ℝ, B.1 = M.map (↑) :=
  (isUnit_iff_isUnit_det _).2 (by rw [← Int.cast_det]; exact Ne.isUnit (Int.cast_ne_zero.2 h))

theorem isUnit_res (h : IsCoprime M.det N) : IsUnit (M.map (↑) : Matrix (Fin n) (Fin n) (Res N)) := by
  rw [isUnit_iff_isUnit_det, ← Int.cast_det]; simpa [isCoprime_zero_right] using h.intCast (R := Res N)

theorem exists_refines (z : M.det ≠ 0) (h : IsCoprime M.det N) : ∃ m : GL (Fin n) 𝔸, finiteGL m ∈ integralGL _ ∧
    ∀ g', finiteGL g' ∈ integralGL _ → Refines N M (g' * m) g' := by
  obtain ⟨B, b⟩ := exists_real_eq z
  obtain ⟨k, e⟩ := exists_res_eq (isUnit_res h)
  refine ⟨lat B k, by simp, fun _ m => ?_⟩
  obtain ⟨A, k', rfl⟩ := exists_lat m
  rw [lat_mul]; exact refines_lat (by simp [b]) (by simp [e])

namespace Refines
variable (r : Refines N M g g')
include r

theorem mul_left {h : GL (Fin n) 𝔸} (m : finiteGL h ∈ integralGL _) : Refines N M (h * g) (h * g') := by
  constructor <;> simp only [map_mul, Units.val_mul, mul_assoc, ← mul_sub, r.real_eq]
  exacts [mul_mem m r.1, mul_mem m r.2, fun i j => mulVec_mem_of_integral (mem_integralGL.1 m).1 (mem_lattice.2 (r.congr · j)) i trivial]

theorem mul_rat {γ : GL (Fin n) ℚ} (m : finiteGL (g * ratGL γ) ∈ integralGL _) : ∃ M' : Matrix (Fin n) (Fin n) ℤ,
    M'.det.natAbs = M.det.natAbs ∧ Refines N M' (g * ratGL γ) g' := by
  have int := (mem_integralGL.1 ((mul_mem_cancel_left r.1).1 (map_mul finiteGL g _ ▸ m))).1
  choose D d using fun i j => (algebraMap_mem_Zhat (q := γ.1 i j)).1 (int i j)
  have a : (realGL (ratGL γ)).1 = (of D).map (↑) := by ext; simp [realGL, ratGL, ← d]
  have b : (finiteGL (ratGL γ)).1 = (of D).map (↑) := by ext; simp [finiteGL, ratGL, ← d]
  have mul (R : Type) [CommRing R] : ((M * of D).map (↑) : Matrix _ _ R) = M.map (↑) * (of D).map (↑) := Matrix.map_mul (f := Int.castRingHom R)
  have : Refines N (M * of D) (g * ratGL γ) g' := ⟨m, r.2, by rw [mul, ← mul_assoc, r.real_eq, map_mul, Units.val_mul, a], fun i j => by
    rw [mul, ← b, ← mul_assoc, map_mul, Units.val_mul, ← sub_mul, mul_apply]
    exact sum_mem fun l _ => by simpa only [mul_one] using mul_mem_multiples (r.congr i l) (mem_multiples_one.2 (int l j))⟩
  refine ⟨_, Nat.cast_injective (mul_right_cancel₀ (density_pos g).ne' ?_), this⟩
  rw [← r.density_eq, this.density_eq]; simp [density]

end Refines

theorem exists_adjugate_unit {p : ℕ} (h : p.Prime) (e : M.det.natAbs = p) : ∃ i j, ¬(p : ℤ) ∣ M.adjugate i j := by
  by_contra! d
  simp only [← e, Int.natAbs_dvd] at d
  choose B b using d
  have : M.det • (M * of B) = M.det • 1 := by rw [← mul_adjugate, ← Matrix.mul_smul]; congr 1; ext; simp [b]
  exact h.ne_one (e ▸ Int.isUnit_iff_natAbs_eq.1 (isUnit_det_of_right_inverse (smul_right_injective _ (Int.natAbs_pos.1 (e ▸ h.pos)) this)))

end Grand.Far
