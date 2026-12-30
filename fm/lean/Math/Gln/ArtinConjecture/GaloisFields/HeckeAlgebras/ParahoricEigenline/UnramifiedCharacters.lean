import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.LocalLemmas.JacquetModules
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.f43
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule
variable {x : LocalCorrespondence.LF} {n : ℕ}

def valuationOrder (z : x.K) : ℤ := -WithZero.log (Valued.v z)

theorem order_mul_of_ne_zero₂ {y z : x.K} (hy : y ≠ 0) (hz : z ≠ 0) : valuationOrder (y * z) = valuationOrder y + valuationOrder z := by
  simp only [valuationOrder]
  rw [map_mul, WithZero.log_mul (by simpa using hy) (by simpa using hz)]
  ring

theorem order_uniformizer {ϖ : x.Kˣ} (hu : RamanujanSelberg.Unif x.v ϖ) : valuationOrder (ϖ : x.K) = 1 := by
  rw [valuationOrder, show Valued.v (ϖ : x.K) = WithZero.exp (-1 : ℤ) from hu, WithZero.log_exp, neg_neg]

theorem ordv_eq_zero_of_valuation_eq_one {u : x.K} (h : Valued.v u = 1) : valuationOrder u = 0 := by
  rw [valuationOrder, h, WithZero.log_one, neg_zero]

def unr (α : ℂˣ) : x.K →*₀ ℂ where
  toFun z := if z = 0 then 0 else (α : ℂ) ^ valuationOrder z
  map_zero' := if_pos rfl
  map_one' := by rw [if_neg one_ne_zero, ordv_eq_zero_of_valuation_eq_one (map_one _), zpow_zero]
  map_mul' y z := by
    by_cases hy : y = 0
    · simp [hy]
    by_cases hz : z = 0
    · simp [hz]
    rw [if_neg (mul_ne_zero hy hz), if_neg hy, if_neg hz, order_mul_of_ne_zero₂ hy hz, zpow_add₀ α.ne_zero]

def ram (χ : x.K →*₀ ℂ) (α : ℂˣ) : x.K →*₀ ℂ where
  toFun z := χ z * unr α z
  map_zero' := by simp
  map_one' := by simp
  map_mul' y z := by simp only [map_mul]; ring

theorem unr_apply (α : ℂˣ) {z : x.K} (hz : z ≠ 0) : unr α z = (α : ℂ) ^ valuationOrder z := if_neg hz

theorem unr_unit (α : ℂˣ) {u : x.K} (h : Valued.v u = 1) : unr α u = 1 := by
  rw [unr_apply α (fun e => by simp [e] at h), ordv_eq_zero_of_valuation_eq_one h, zpow_zero]

theorem unr_unif (α : ℂˣ) {ϖ : x.Kˣ} (hu : RamanujanSelberg.Unif x.v ϖ) : unr α (ϖ : x.K) = α := by
  rw [unr_apply α ϖ.ne_zero, order_uniformizer hu, zpow_one]

theorem ram_unit (χ : x.K →*₀ ℂ) (α : ℂˣ) {u : x.K} (h : Valued.v u = 1) : ram χ α u = χ u :=
  show χ u * unr α u = χ u by rw [unr_unit α h, mul_one]

theorem ram_unif {χ : x.K →*₀ ℂ} (α : ℂˣ) {ϖ : x.Kˣ} (hu : RamanujanSelberg.Unif x.v ϖ) (hχ : χ ϖ = 1) : ram χ α (ϖ : x.K) = α :=
  show χ (ϖ : x.K) * unr α (ϖ : x.K) = α by rw [unr_unif α hu, hχ, one_mul]

theorem one_lt_q (x : LocalCorrespondence.LF) : 1 < x.q := by
  have h0 : x.q ≠ 0 := Ideal.absNorm_ne_zero_of_nonZeroDivisors ⟨_, mem_nonZeroDivisors_of_ne_zero x.v.ne_bot⟩
  have h1 : x.q ≠ 1 := fun h => x.v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  omega

theorem norm_one_iff {z : x.K} : ‖z‖ = 1 ↔ Valued.v z = 1 :=
  ⟨fun h => le_antisymm (Valued.toNormedField.norm_le_one_iff.mp h.le) (Valued.toNormedField.one_le_norm_iff.mp h.ge),
    fun h => le_antisymm (Valued.toNormedField.norm_le_one_iff.mpr h.le) (Valued.toNormedField.one_le_norm_iff.mpr h.ge)⟩

theorem deg_zero {a : LocalCorrespondence.ArtinMapFamily} (ha : LocalCorrespondence.IsArt a) (w : x.W) : LocalCorrespondence.LF.deg w = 0 ↔ Valued.v (a x w : x.K) = 1 := by
  rw [← norm_one_iff, (ha x).2.1 w]
  have hq : (1 : ℝ) < x.q := by exact_mod_cast one_lt_q x
  constructor
  · intro h; rw [h, zpow_zero]
  · intro h
    exact zpow_right_injective₀ (by linarith) hq.ne' (h.trans (zpow_zero _).symm)

def ev (U : LocalCorrespondence.WD x 1) : x.W →* ℂ where
  toFun w := U.ρ w 0 0
  map_one' := by simp
  map_mul' a b := by simp [Matrix.mul_apply]

theorem isCharacterOf_of_inertia_of_frobenius {a : LocalCorrespondence.ArtinMapFamily} (ha : LocalCorrespondence.IsArt a) {ϖ : x.Kˣ} (hu : RamanujanSelberg.Unif x.v ϖ) {Φ : x.W} (hΦ : (a x Φ : x.K) = ϖ)
    (U : LocalCorrespondence.WD x 1) (ch : x.K →*₀ ℂ) (h0 : ∀ w, LocalCorrespondence.LF.deg w = 0 → U.ρ w 0 0 = ch (a x w : x.K))
    (h1 : U.ρ Φ 0 0 = ch ϖ) : IsCharacterOfWeilDeligneRep a U ch := by
  intro w
  set m : ℤ := valuationOrder (a x w : x.K)
  have hv : Valued.v (a x (w * (Φ ^ m)⁻¹) : x.K) = 1 := by
    have hΦ' : a x Φ = ϖ := Units.ext hΦ
    rw [map_mul, map_inv, map_zpow, hΦ', Units.val_mul, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val, map_mul,
      map_inv₀, map_zpow₀, show Valued.v (ϖ : x.K) = WithZero.exp (-1 : ℤ) from hu, ← WithZero.exp_zsmul]
    have hne : Valued.v (a x w : x.K) ≠ 0 := by simp
    rw [← WithZero.exp_log hne, show m • (-1 : ℤ) = WithZero.log (Valued.v (a x w : x.K)) by simp [m, valuationOrder],
      mul_inv_cancel₀ WithZero.exp_ne_zero]
  have e := h0 _ ((deg_zero ha _).2 hv)
  have hw : w = w * (Φ ^ m)⁻¹ * Φ ^ m := by group
  have hz : ev U (Φ ^ m) = ch ((a x (Φ ^ m) : x.Kˣ) : x.K) := by
    rw [map_zpow, map_zpow, Units.val_zpow_eq_zpow_val, hΦ, map_zpow₀]
    exact congrArg (· ^ m) h1
  show ev U w = _
  rw [show ev U w = ev U (w * (Φ ^ m)⁻¹) * ev U (Φ ^ m) by rw [← map_mul, ← hw], hz,
    show ev U (w * (Φ ^ m)⁻¹) = _ from e, ← map_mul, ← Units.val_mul, ← map_mul, ← hw]

theorem sum_mat {N : ℕ} {U : Fin N → LocalCorrespondence.WD x 1} {V : LocalCorrespondence.WD x N} (h : LocalCorrespondence.WD.IsSum U 0 V) :
    V.N = 0 ∧ ∀ w, (V.ρ w).charpoly.roots = Finset.univ.val.map fun k => (U k).ρ w 0 0 := by
  obtain ⟨-, j, htop, hj⟩ := h
  have hN : ∀ k, (U k).N = 0 := fun k => by
    obtain ⟨m, hm⟩ := (U k).nil
    have e : ∀ M : Matrix (Fin 1) (Fin 1) ℂ, M = Matrix.scalar (Fin 1) (M 0 0) := fun M => by
      ext a b; fin_cases a; fin_cases b; simp
    rw [e (U k).N, ← map_pow] at hm
    have h0 : ((U k).N 0 0) ^ m = 0 := by
      simpa using congrFun (congrFun hm 0) 0
    rw [e (U k).N, eq_zero_of_pow_eq_zero h0, map_zero]
  let P : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun a k => j k a 0
  have hP : LinearMap.range P.mulVecLin = ⊤ := by
    rw [eq_top_iff, ← htop]
    refine iSup_le fun k => ?_
    rintro _ ⟨y, rfl⟩
    refine ⟨Pi.single k (y 0), funext fun a => ?_⟩
    simp [P, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hu : IsUnit P := Matrix.mulVec_surjective_iff_isUnit.1 (LinearMap.range_eq_top.1 hP)
  refine ⟨?_, fun w => ?_⟩
  · have e : V.N * P = 0 := by
      ext a k
      have := congrFun (congrFun (hj k).1 a) 0
      simpa [hN k, P, Matrix.mul_apply] using this
    exact hu.mul_left_eq_zero.1 e
  · suffices h : (V.ρ w : Matrix (Fin N) (Fin N) ℂ).charpoly.roots = Finset.univ.val.map fun k => ev (U k) w from h
    have e : V.ρ w * P = P * Matrix.diagonal fun k => ev (U k) w := by
      ext a k
      have := congrFun (congrFun ((hj k).2 w) a) 0
      simpa [P, ev, Matrix.mul_apply, Matrix.diagonal_apply, LocalCorrespondence.LF.nrm] using this
    obtain ⟨P', hP'⟩ := hu
    have e2 : (V.ρ w : Matrix (Fin N) (Fin N) ℂ) = P'.val * (Matrix.diagonal fun k => ev (U k) w) * (P'⁻¹).val := by
      rw [hP', ← e, ← hP', Units.mul_inv_cancel_right]
    rw [e2, Matrix.coe_units_inv, Matrix.charpoly_units_conj, Matrix.charpoly_diagonal, Polynomial.roots_prod]
    · simp [Polynomial.roots_X_sub_C]
    · exact Finset.prod_ne_zero_iff.2 fun k _ => Polynomial.X_sub_C_ne_zero _

theorem isSum_semisimplification_iff {N : ℕ} {U : Fin N → LocalCorrespondence.WD x 1} {V : LocalCorrespondence.WD x N} (hN : V.N = 0) :
    LocalCorrespondence.WD.IsSum U 0 (forgetMonodromy V) ↔ LocalCorrespondence.WD.IsSum U 0 V := by
  simp only [LocalCorrespondence.WD.IsSum, forgetMonodromy, hN]

theorem sum_reindex {N : ℕ} {U : Fin N → LocalCorrespondence.WD x 1} {V : LocalCorrespondence.WD x N} (h : LocalCorrespondence.WD.IsSum U 0 V) (e : Fin N ≃ Fin N) :
    LocalCorrespondence.WD.IsSum (fun k => U (e k)) 0 V := by
  obtain ⟨h1, j, h2, h3⟩ := h
  refine ⟨h1, fun k => j (e k), ?_, fun k => h3 (e k)⟩
  rw [← h2]; exact Equiv.iSup_comp (g := fun k => LinearMap.range (j k).mulVecLin) e

section cong
open DworkFamily.St (Ql)
variable {p : ℕ} [Fact p.Prime]

theorem two_norm (hp : p ≠ 2) : ‖(2 : Ql p)‖ = 1 := by
  have h : ‖((2 : ℕ) : ℚ_[p])‖ = 1 := by
    refine le_antisymm (by exact_mod_cast Padic.norm_int_le_one (p := p) 2) (not_lt.1 fun h => hp ?_)
    have : (p : ℤ) ∣ ((2 : ℕ) : ℤ) := (Padic.norm_intCast_lt_one_iff (p := p)).1 (by exact_mod_cast h)
    exact (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).1 (by exact_mod_cast this)
  rw [show (2 : Ql p) = algebraMap ℚ_[p] (Ql p) ((2 : ℕ) : ℚ_[p]) by rw [map_natCast]; rfl,
    PadicAlgCl.norm_extends, h]

theorem cong_ne_zero (ι : Ql p ≃+* ℂ) {a : ℂ} (h : ‖ι.symm a - 1‖ < 1) : a ≠ 0 := fun e => by simp [e] at h

theorem cong_ne_zero' (ι : Ql p ≃+* ℂ) {a : ℂ} (h : ‖ι.symm a + 1‖ < 1) : a ≠ 0 := fun e => by simp [e] at h

theorem cong_apart (hp : p ≠ 2) {a b : Ql p} (ha : ‖a - 1‖ < 1) (hb : ‖b + 1‖ < 1) : a ≠ b := fun e => by
  subst e
  have := IsUltrametricDist.norm_add_le_max (a + 1) (-(a - 1))
  rw [norm_neg, show a + 1 + -(a - 1) = 2 by ring, two_norm hp] at this
  exact absurd this (not_le.2 (max_lt hb ha))

theorem cong_mul (q : ℕ) (hq : ‖(q : Ql p) - 1‖ < 1) {a s : Ql p} (hs : ‖s‖ ≤ 1) (ha : ‖a - s‖ < 1) :
    ‖(q : Ql p) * a - s‖ < 1 := by
  rw [show (q : Ql p) * a - s = (q : Ql p) * (a - s) + ((q : Ql p) - 1) * s by ring]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
  · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ q)).trans_lt ha
  · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hs).trans_lt hq
end cong
end ArtinGaloisProofs.f43
