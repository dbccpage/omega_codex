import Gln.GaussianModel.ArthurParameters.ChevalleyGroup.RationalLattice
import Mathlib.RingTheory.LaurentSeries

set_option backward.isDefEq.respectTransparency false
attribute [-simp] zsmul_eq_mul nsmul_eq_mul
noncomputable section
namespace ArthurParameters.Chevalley
open Matrix Cartan
open scoped MatrixGroups
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] {C : Cartan ι} (G : Chevalley C n)

section
variable {Δ L : Type} [CommRing Δ] [CommRing L] [Algebra Δ L] (D : Disc Δ L) (s : C.Node)

theorem coord_x (α) (c : R) : G.coord α (G.x α c).1 = c := by
  have z {k : ℕ} (ne : k ≠ 1) : G.coord α (intMap R (dpow (G.E α) k)) = 0 := G.coord_eq_zero α fun a b e => by
    rw [intMap_apply, ((G.homog_E α).dpow _).eq_zero, Int.cast_zero]
    intro f
    have := congr($(e.symm.trans f) ⬝ᵥ α.co)
    rw [smul_dotProduct, Root.wt_co, nsmul_eq_mul] at this; omega
  simpa [coord_E, z, show G.coord α (1 : Matrix n n R) = 0 by simpa using z zero_ne_one] using congr(G.coord α $(G.x_sub_one α c))

theorem affineRootSL2_mem_proUnipotentIwahori {m} : G.affineRootSL2 D s.aff m ∈ G.ProUnipotentIwahori D ↔ D.t ∣ m 1 0 ∧ D.t ∣ m 0 0 - 1 := by
  refine (and_iff_right_of_imp fun h => (G.affineRootSL2_mem_iwahori_iff D s).1 (G.proUnipotentIwahori_le D h)).symm.trans (and_congr_right fun ⟨c, e⟩ => ?_)
  obtain ⟨z, f⟩ := isUnit_of_mul_isUnit_left (x := m 0 0) (y := m 1 1) (by convert D.isUnit (m 0 1 * c); linear_combination SL2.det_eq m + m 0 1 * e)
  have l : G.affineRootSL2 D s.aff (SL2.lower (m 1 0 * z⁻¹)) ∈ G.ProUnipotentIwahori D := by
    have := (G.affineRootSL2_mem_iwahori_iff D s (m := SL2.lower (m 1 0 * z⁻¹))).2 (by simp [e])
    rw [affineRootSL2_lower, affineRootSL2_upper] at this ⊢
    exact (G.x_mem_group _).2 (D.pow_anti (by have := C.isRegular_reg (-s.aff).root; dsimp only; omega) ((G.x_mem_group _).1 this))
  conv_lhs => rw [SL2.gauss z f.symm]
  rw [map_mul, map_mul, mul_mem_cancel_right (G.upper_mem_proUnipotentIwahori D s.pos _), mul_mem_cancel_left l, affineRootSL2_diag, affTorus_mem_proUnipotentIwahori, ← f]
  have (z : Δˣ) : D.t ∣ z - 1 ↔ Units.map D.res.toMonoidHom z = 1 := by simp [Units.ext_iff, ← D.res_eq_zero, sub_eq_zero]
  simp only [this, map_zpow]
  obtain ⟨w, i, e⟩ := s.aff.root.exists_simple
  exact ⟨fun h => by simpa [← e] using congr(char (w.wt (Pi.single i 1)) $(show _ = (1 : ι → _) from funext h)), by simp +contextual⟩
end

open scoped LaurentSeries PowerSeries

variable (R) in
def loop : Disc R⟦X⟧ R⸨X⸩ where
  t := .X
  τ := .mkOfMulEqOne (.single 1 1) (.single (-1) 1) (by simp)
  map_t := by simp
  injective := HahnSeries.ofPowerSeries_injective
  isUnit c := by simp [PowerSeries.isUnit_iff_constantCoeff]

instance {K : Type} [Field K] : (loop K).IsField := by
  convert (inferInstance : (Disc.ofIrreducible K⸨X⸩ (PowerSeries.X_irreducible (R := K))).IsField)
  simp [loop, Disc.ofIrreducible, Units.ext_iff]

namespace Loop
variable (f : R →+* S) (ρ : Rˣ) {x : R⸨X⸩} (k : ℤ)

theorem t_dvd {c : R⟦X⟧} : (loop R).t ∣ c ↔ c.constantCoeff = 0 := PowerSeries.X_dvd_iff

theorem τ_zpow : ((loop R).τ ^ k).1 = .single k 1 := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [_root_.zpow_add_one, Units.val_mul, ih]; simp [loop]
  | pred k ih => rw [_root_.zpow_sub_one, Units.val_mul, ih, Units.mul_inv_eq_iff_eq_mul]; simp [loop]

theorem coeff_τ_mul (j) : (((loop R).τ ^ k).1 * x).coeff j = x.coeff (j - k) := by simp [τ_zpow, HahnSeries.coeff_single_mul]

variable {k} in
theorem mem_pow : x ∈ (loop R).pow k ↔ ∀ j < k, x.coeff j = 0 := by
  refine (Disc.mem_pow _).trans ⟨fun ⟨c, e⟩ j l => by simp [← e, coeff_τ_mul, PowerSeries.coeff_coe, l], fun h => ⟨.mk fun j => x.coeff (k + j), ?_⟩⟩
  ext j
  obtain l | l := lt_or_ge j k
  · simp [coeff_τ_mul, PowerSeries.coeff_coe, l, h]
  · simp [coeff_τ_mul, PowerSeries.coeff_coe, l.not_gt, abs_of_nonneg (sub_nonneg.2 l)]

def map : R⸨X⸩ →+* S⸨X⸩ where
  toFun x := HahnSeries.map x f
  map_one' := HahnSeries.map_one f.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul f.toNonUnitalRingHom
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

def rotate : R⸨X⸩ →+* R⸨X⸩ where
  toFun x := ⟨fun k => (ρ ^ k).1 * x.coeff k, x.isPWO_support.mono fun _ => right_ne_zero_of_mul⟩
  map_one' := by ext k; by_cases e : k = 0 <;> simp [e]
  map_mul' x y := by
    ext k
    simp only [HahnSeries.coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr (by ext; simp) fun p m => ?_
    obtain rfl : p.1 + p.2 = k := by simp at m; exact m.2.2
    simp [_root_.zpow_add]; ring
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp [mul_add]

@[simp] theorem coeff_map : (map f x).coeff k = f (x.coeff k) := rfl
@[simp] theorem coeff_rotate : (rotate ρ x).coeff k = (ρ ^ k).1 * x.coeff k := rfl
@[simp] theorem map_single (c) : map f (.single k c) = .single k (f c) := by ext j; by_cases e : j = k <;> simp [e]
@[simp] theorem rotate_single (c) : rotate ρ (.single k c) = .single k ((ρ ^ k).1 * c) := by ext j; by_cases e : j = k <;> simp [e]

theorem maps : (loop R).Maps (loop S) (map f) :=
  ⟨by ext1; simp [loop], fun c => ⟨c.map f, by ext; simp [PowerSeries.coeff_coe, apply_ite f]⟩⟩
end Loop

variable (a : C.AffRoot) (s : C.Node) (f : R →+* S) {u : GL n R⸨X⸩}

def loopSL : SL(2, R) →* GL n R⸨X⸩ := (G.affineRootSL2 (loop R) a).comp (Matrix.SpecialLinearGroup.map PowerSeries.C)
def loopTorus : (ι → Rˣ) →* GL n R⸨X⸩ := (G.affTorus (loop R)).comp ((Units.map PowerSeries.C.toMonoidHom).compLeft ι)
def loopCoord (g : GL n R⸨X⸩) : R := (G.coord a.root g.1).coeff a.level

theorem loopTorus_eq (z : ι → Rˣ) : G.loopTorus z = .map HahnSeries.C (G.torus z) := by
  simp only [loopTorus, MonoidHom.comp_apply, affTorus_eq, map_torus]; congr 1; ext i : 2; simp

theorem loopTorus_mem (z : ι → Rˣ) : G.loopTorus z ∈ G.I (loop R) := G.affTorus_mem _ _

theorem map_loopSL (m) : GeneralLinearGroup.map (Loop.map f) (G.loopSL a m) = G.loopSL a (m.map f) := by
  simp only [loopSL, affineRootSL2, MonoidHom.comp_apply, map_sl]; congr 1
  apply SL2.ext <;> simp [← _root_.zpow_neg, Loop.τ_zpow]

theorem rotate_loopSL (ρ : Rˣ) (m) : GeneralLinearGroup.map (Loop.rotate ρ) (G.loopSL a m) = G.loopSL a (SL2.twist (ρ ^ a.level) m) := by
  simp only [loopSL, affineRootSL2, MonoidHom.comp_apply, map_sl]; congr 1
  apply SL2.ext <;> simp [← _root_.zpow_neg, Loop.τ_zpow]

theorem loopSL_diag (z : Rˣ) : G.loopSL a (SL2.diag z) = G.loopTorus fun i => z ^ a.root.co i := by
  simp only [loopSL, loopTorus, MonoidHom.comp_apply, SL2.map_diag, affineRootSL2_diag]; congr 1; ext1; simp

theorem loopTorus_mul (z : ι → Rˣ) (m) : G.loopTorus z * G.loopSL a m = G.loopSL a (SL2.twist (char a.root.wt z) m) * G.loopTorus z := by
  simp only [loopSL, loopTorus, MonoidHom.comp_apply, affTorus_mul_affineRootSL2, SL2.map_twist, map_char]; rfl

theorem loopCoord_eq (g : GL n R⸨X⸩) : G.loopCoord a g = G.coord a.root (g.1.map (·.coeff a.level)) := by
  simp [loopCoord, coord_apply, trace, mul_apply, part_apply, ← zsmul_eq_mul', apply_ite (HahnSeries.coeff · a.level)]

theorem loopCoord_radical (h : u ∈ G.radical (loop R) s) (c) : G.loopCoord s.aff (u * G.affineRootSL2 (loop R) s.aff (SL2.upper c)) = c.constantCoeff := by
  have := Loop.mem_pow.1 ((((G.affineRootSL2_mem_parahoric _ s (SL2.upper c)).2.order (Disc.ge_acts _ _)).right Gauge.order_acts h.2).coord s.aff.root)
    s.aff.level (by simp [← sub_eq_zero.1 s.eval_point])
  rw [sub_mul, one_mul, map_sub, HahnSeries.coeff_sub, sub_eq_zero] at this
  exact this.trans (by simp [affineRootSL2_upper, coord_x, Loop.coeff_τ_mul, PowerSeries.coeff_coe])

theorem loopCoord_mul {v} (p : u ∈ G.ProUnipotentIwahori (loop R)) (q : v ∈ G.ProUnipotentIwahori (loop R)) : G.loopCoord s.aff (u * v) = G.loopCoord s.aff u + G.loopCoord s.aff v := by
  obtain ⟨⟨u, p', c, rfl⟩, v, q', d, rfl⟩ := And.intro (G.exists_radical _ s p) (G.exists_radical _ s q)
  rw [G.loopCoord_radical s p', G.loopCoord_radical s q', ← map_add,
    ← G.loopCoord_radical s ((G.radical _ s).mul_mem p' (G.conj_mem_group (Disc.ge_acts _ _) (G.affineRootSL2_mem_parahoric _ s (SL2.upper c)) q'))]
  simp [SL2.upper_add, mul_assoc]

theorem step_mem (p : u ∈ G.ProUnipotentIwahori (loop R)) (m m' : SL(2, R)) : letI h := m⁻¹ * SL2.upper (G.loopCoord s.aff u) * m'
    ((G.loopSL s.aff m)⁻¹ * u * G.loopSL s.aff m' ∈ G.I (loop R) ↔ h 1 0 = 0) ∧
      ((G.loopSL s.aff m)⁻¹ * u * G.loopSL s.aff m' ∈ G.ProUnipotentIwahori (loop R) ↔ h 1 0 = 0 ∧ h 0 0 = 1) := by
  obtain ⟨u, q, c, rfl⟩ := G.exists_radical _ s p
  obtain ⟨v, r, h, e, f⟩ : ∃ v ∈ G.ProUnipotentIwahori (loop R), ∃ h, (G.loopSL s.aff m)⁻¹ * (u * G.affineRootSL2 (loop R) s.aff (SL2.upper c)) * G.loopSL s.aff m' =
      v * G.affineRootSL2 (loop R) s.aff h ∧ m⁻¹ * SL2.upper c.constantCoeff * m' = h.map PowerSeries.constantCoeff :=
    have e (m : SL(2, R)) : (m.map PowerSeries.C).map PowerSeries.constantCoeff = m := by ext; simp
    ⟨_, G.radical_le _ s (G.conj_mem_group (Disc.ge_acts _ _) (G.affineRootSL2_mem_parahoric _ s (m.map PowerSeries.C)⁻¹) q),
      (m.map PowerSeries.C)⁻¹ * SL2.upper c * m'.map PowerSeries.C, by simp [loopSL, mul_assoc], by simp [e]⟩
  rw [G.loopCoord_radical s q, e, f, mul_mem_cancel_left r, mul_mem_cancel_left (G.proUnipotentIwahori_le _ r), affineRootSL2_mem_iwahori_iff, affineRootSL2_mem_proUnipotentIwahori]
  simp [Loop.t_dvd, sub_eq_zero]

end ArthurParameters.Chevalley
