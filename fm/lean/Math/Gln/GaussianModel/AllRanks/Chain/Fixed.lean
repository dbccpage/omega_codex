import Gln.GaussianModel.AllRanks.Chain.Defs
import Gln.GaussianModel.AllRanks.RestrictionOfScalars.Defs

noncomputable section

namespace Grand.Chain

open MeasureTheory 𝔸 Matrix

variable {n : ℕ} {c c' : Chain n}

theorem G_eq_of_val (h : c.val = c'.val) : c.G = c'.G := LinearMap.ext fun φ => by
  have i := integral_origin c.dim_ne_zero
  simpa using DFunLike.congr_fun h ⟨φ - φ 0 • origin n - (∫ x, φ x) • Test.mirror (origin n), by simp [i], by
    rw [← Test.mass_apply, map_sub, map_sub, map_smul, map_smul]; simp [i]⟩

theorem val_eq_of_G (h : c.G = c'.G) : c.val = c'.val := by ext; simp [h]

variable [HasField n] (c)

@[simp] theorem twist_origin : twist n • origin n = origin n := by
  ext x; rw [Test.twist_apply]; exact origin_congr (by simp) (by simp)

@[simp] theorem twist_mirror_origin : twist n • Test.mirror (origin n) = Test.mirror (origin n) := by rw [← Test.mirror_twist, twist_origin]

@[simp] theorem fieldMirror_origin : Test.realPartFourierTransform (origin n) = Test.mirror (origin n) := by simp [Test.fmirror_eq]

@[simp] theorem fieldMirror_mirror_origin : Test.realPartFourierTransform (Test.mirror (origin n)) = origin n := by simp [Test.fmirror_eq]

theorem twist_G (φ) : (twist n • c).G φ = c.G (twist n • φ) := by simp [smul_G]

def fieldMirror : Chain n := twist n • c.mirror

theorem fmirror_eq : c.fieldMirror = twist n • c.mirror := rfl

theorem twist_fmirror : twist n • c.fieldMirror = c.mirror := twist_twist ..

theorem fieldMirror_G (φ) : c.fieldMirror.G φ = c.G (Test.realPartFourierTransform φ) := by rw [fieldMirror, twist_G, mirror_G, Test.fmirror_eq']

theorem fieldMirror_val (φ) : c.fieldMirror.val φ = c.val (Exponent.exponentFieldMirror φ) := c.fieldMirror_G _

@[simp] theorem fieldMirror_anomaly (k) : c.fieldMirror.anomaly k = c.mirror.anomaly k := smul_anomaly ..

@[simp] theorem fieldMirror_z : c.fieldMirror.z = c.mirror.z := smul_z ..

@[simp] theorem fmirror_zp_eq_mirror_zp (p) : c.fieldMirror.zp p = c.mirror.zp p := smul_fibreWeight ..

theorem fmirror_eq' : c.fieldMirror = (twist n • c).mirror := by
  refine ext_of_green (funext₂ fun a b => ?_) rfl rfl
  change ENNReal.ofReal 1 • (c.bwd.green a b).map ((twist n).1 *ᵥ ·) = ENNReal.ofReal (absDet (twist n)⁻¹) • (c.bwd.green a b).map ((dualGL (twist n)).1 *ᵥ ·)
  rw [twist_inv, absDet_twist, dualGL_twist]

@[simp] theorem mirror_fieldMirror : c.fieldMirror.mirror = twist n • c := by rw [fmirror_eq', mirror_mirror]

@[simp] theorem fmirror_fmirror : c.fieldMirror.fieldMirror = c := by rw [fmirror_eq, mirror_fieldMirror, twist_twist]

def IsFixed : Prop := ∀ (a : (Fld n)ˣ) (φ : Exponent n), c.val (multGL n a • φ) = c.val φ

def fieldAnomaly (a : (Fld n)ˣ) : ℝ := c.G ((multGL n a)⁻¹ • origin n)

@[simp] theorem fieldAnomaly_one : c.fieldAnomaly 1 = 0 := by simp [fieldAnomaly]

theorem multGL_eq_scalarGL {a : (Fld n)ˣ} {k : ℚ} (z : k ≠ 0) (e : a.1 = k) : multGL n a = scalarGL z := Units.ext <| by
  rw [val_multGL, coe_scalarGL, e, ← Algebra.algebraMap_eq_smul_one]; exact (multIn n 𝔸).commutes k

theorem fieldAnomaly_rat {a : (Fld n)ˣ} {k : ℚ} (e : a.1 = k) : c.fieldAnomaly a = c.anomaly k := by
  have z : k ≠ 0 := fun z => a.ne_zero (by simp [e, z])
  rw [fieldAnomaly, multGL_eq_scalarGL z e, scalarGL_smul, anomaly]

variable {c}

theorem isFixed_iff_G : c.IsFixed ↔ ∀ a, (multGL n a • c).G = c.G :=
  ⟨fun h a => G_eq_of_val (AddMonoidHom.ext fun φ => by rw [smul_val, ← map_inv, h]), fun h a φ => by
    rw [← val_eq_of_G (h a), smul_val, inv_smul_smul, val_eq_of_G (h a)]⟩

namespace IsFixed

variable (h : c.IsFixed)
include h

theorem of_val (e : c'.val = c.val) : c'.IsFixed := by rwa [IsFixed, e]

theorem smul {g} (m : g ∈ linearGL n) : (g • c).IsFixed := fun a φ => by
  rw [smul_val, smul_val, smul_smul, mem_linearGL.1 (inv_mem m), mul_smul, h]

protected theorem isFixed_fieldMirror : c.fieldMirror.IsFixed := fun a φ => by rw [fieldMirror_val, fieldMirror_val, Exponent.fmirror_multGL, h]

theorem G_multGL (a) : (multGL n a • c).G = c.G := isFixed_iff_G.1 h a

theorem G_mult (a φ) : c.G ((multGL n a)⁻¹ • φ) = c.G φ + φ 0 * c.fieldAnomaly a - (∫ x, φ x) * c.fieldMirror.fieldAnomaly a := by
  have i := integral_origin c.dim_ne_zero
  have e := c.smul_G (multGL n a) φ
  have k := c.fieldMirror.smul_G (multGL n a) (multGL n a • origin n)
  rw [h.G_multGL] at e
  rw [h.isFixed_fieldMirror.G_multGL, integral_act_eq_zero _ i, inv_smul_smul, G_origin, fieldMirror_G, Test.fmirror_multGL, map_inv, fieldMirror_origin] at k
  rw [e, k]; simp [fieldAnomaly]; ring

theorem fieldAnomaly_mul (a b) : c.fieldAnomaly (a * b) = c.fieldAnomaly a + c.fieldAnomaly b := by
  rw [fieldAnomaly, map_mul, _root_.mul_inv_rev, mul_smul, h.G_mult, integral_act_eq_zero _ (integral_origin c.dim_ne_zero)]; simp [fieldAnomaly]

theorem fieldAnomaly_inv (a) : c.fieldAnomaly a⁻¹ = -c.fieldAnomaly a := eq_neg_of_add_eq_zero_left (by simp [← h.fieldAnomaly_mul])

theorem fieldAnomaly_zpow (a) (k : ℤ) : c.fieldAnomaly (a ^ k) = k * c.fieldAnomaly a :=
  ((AddMonoidHom.mk' (fun a : Additive (Fld n)ˣ => c.fieldAnomaly a.toMul) fun _ _ => h.fieldAnomaly_mul ..).map_zsmul k (.ofMul a)).trans (zsmul_eq_mul ..)

end IsFixed

@[simp] theorem isFixed_fieldMirror₂ : c.fieldMirror.IsFixed ↔ c.IsFixed := ⟨fun h => c.fmirror_fmirror ▸ h.isFixed_fieldMirror, .isFixed_fieldMirror⟩

theorem isFixed_smul {g} (m : g ∈ linearGL n) : (g • c).IsFixed ↔ c.IsFixed := ⟨fun h => inv_smul_smul g c ▸ h.smul (inv_mem m), (·.smul m)⟩

end Grand.Chain
