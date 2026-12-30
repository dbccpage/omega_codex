import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.LocalSeries
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.HeckeEigenvalueBound
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
set_option autoImplicit false
open NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.z6sph
open RankinSelbergTheory.SphericalWhittaker SymplecticTransfer

variable {F : Type} [Field F] [NumberField F] {n : ℕ} (v : RamanujanSelberg.Pl F)

def cls (i : HermiteFormIndex n v) : GL (Fin n) (v.adicCompletion F) ⧸ RamanujanSelberg.KO v n := QuotientGroup.mk (hr i)

def phi (r : ℝ) (q : GL (Fin n) (v.adicCompletion F) ⧸ RamanujanSelberg.KO v n) : ℝ :=
  (ArtinGalois.HeckeEigenStandardLevel.intg v q.out.val).re * ‖q.out.val.det‖ ^ r

theorem out_eq (g : GL (Fin n) (v.adicCompletion F)) : ∃ k ∈ IntegralGLSubgroup v (Fin n),
    (QuotientGroup.mk g : GL (Fin n) (v.adicCompletion F) ⧸ RamanujanSelberg.KO v n).out = g * k := by
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO v n) g
  refine ⟨k, ?_, hk⟩
  rw [← RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact k.2

theorem cls_inj : Function.Injective (cls v (n := n)) := fun i j h => by
  unfold cls at h
  rw [QuotientGroup.eq, RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL] at h
  exact hermiteForm_unique h

theorem phi_nonneg (r : ℝ) (q : GL (Fin n) (v.adicCompletion F) ⧸ RamanujanSelberg.KO v n) : 0 ≤ phi v r q := by
  unfold phi ArtinGalois.HeckeEigenStandardLevel.intg
  split_ifs <;> simp <;> positivity

theorem phi_cls (r : ℝ) (i : HermiteFormIndex n v) : phi v r (cls v i) = ((qv v)⁻¹ ^ dgr i) ^ r := by
  obtain ⟨k, hk, e⟩ := out_eq v (hr i)
  unfold phi cls
  rw [e]
  have hi : ∀ a b, ‖(hr i * k).val a b‖ ≤ 1 := by
    rw [Units.val_mul]; exact (her_hr i).int.mul (mem_integralGLSubgroup.1 hk).1
  rw [ArtinGalois.HeckeEigenStandardLevel.intg, if_pos hi, Complex.one_re, one_mul, Units.val_mul, det_mul, norm_mul, (mem_integralGL_iff_norm_det.1 hk).2, mul_one,
    norm_det_hermiteForm]

theorem phi_eq_zero (r : ℝ) (q : GL (Fin n) (v.adicCompletion F) ⧸ RamanujanSelberg.KO v n) (hq : q ∉ Set.range (cls v (n := n))) :
    phi v r q = 0 := by
  unfold phi
  by_cases h : ∀ a b, ‖q.out.val a b‖ ≤ 1
  · exfalso
    obtain ⟨i, hi⟩ := exists_hermiteForm (v := v) (g := q.out) h
    refine hq ⟨i, ?_⟩
    rw [cls, ← QuotientGroup.out_eq' q, QuotientGroup.eq]
    exact (SetLike.ext_iff.1 RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL _).2 hi
  · rw [ArtinGalois.HeckeEigenStandardLevel.intg, if_neg h]; simp

theorem rp (d : ℕ) (r : ℝ) : ((qv v)⁻¹ ^ d) ^ r = (qv v ^ (-(r / 2))) ^ (2 * d) := by
  have q0 := residueCard_pos₃ v
  rw [inv_pow, Real.inv_rpow (by positivity), ← Real.rpow_natCast (qv v) d, ← Real.rpow_mul q0.le,
    ← Real.rpow_natCast (qv v ^ (-(r / 2))) (2 * d), ← Real.rpow_mul q0.le, ← Real.rpow_neg q0.le]
  congr 1
  push_cast
  ring

theorem two_le_residueCard₇ : (2 : ℝ) ≤ qv v := by
  have h := one_lt_residueCard₇ v
  unfold qv at h ⊢
  exact_mod_cast (Nat.one_lt_cast.1 h : 1 < Ideal.absNorm v.asIdeal)

theorem c_le {r : ℝ} (hr : 2 * n + 4 ≤ r) (a : Fin n) : qv v ^ (n - 1 - (a : ℕ)) * qv v ^ (-(r / 2)) ≤ 1 / 2 := by
  have q1 := (one_lt_residueCard₇ v).le
  have q0 := residueCard_pos₃ v
  have h1 : qv v ^ (n - 1 - (a : ℕ)) ≤ qv v ^ (n : ℝ) := by
    rw [Real.rpow_natCast]; exact pow_le_pow_right₀ q1 (by omega)
  have h2 : qv v ^ (-(r / 2)) ≤ qv v ^ (-(n : ℝ) - 2) := Real.rpow_le_rpow_of_exponent_le q1 (by linarith)
  have h3 : qv v ^ (n : ℝ) * qv v ^ (-(n : ℝ) - 2) = (qv v ^ (2 : ℝ))⁻¹ := by
    rw [← Real.rpow_add q0, ← Real.rpow_neg q0.le]; ring_nf
  have h4 : (4 : ℝ) ≤ qv v ^ (2 : ℝ) := by
    rw [Real.rpow_two]; nlinarith [two_le_residueCard₇ v]
  calc qv v ^ (n - 1 - (a : ℕ)) * qv v ^ (-(r / 2)) ≤ qv v ^ (n : ℝ) * qv v ^ (-(n : ℝ) - 2) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = (qv v ^ (2 : ℝ))⁻¹ := h3
    _ ≤ 1 / 2 := by rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith

theorem HI_sum {r : ℝ} (hr : 2 * n + 4 ≤ r) : ∃ P : ℝ, HasSum (fun i : HermiteFormIndex n v => (qv v ^ (-(r / 2))) ^ dgr i) P ∧
    P ≤ 2 ^ n := by
  have q0 := residueCard_pos₃ v
  set y := qv v ^ (-(r / 2)) with hy
  have y0 : 0 ≤ y := by positivity
  have hc := c_le v hr
  obtain ⟨-, H⟩ := hasSum_HI (v := v) (n := n) (fun _ => (y : ℂ)) fun a => by
    rw [Complex.norm_real, Real.norm_of_nonneg y0]; linarith [hc a]
  refine ⟨∏ a : Fin n, (1 - qv v ^ (n - 1 - (a : ℕ)) * y)⁻¹, ?_, ?_⟩
  · rw [← Complex.hasSum_ofReal]
    convert H using 1
    · funext i
      rw [Finset.prod_pow_eq_pow_sum]; push_cast; rfl
    · push_cast; rfl
  · calc ∏ a : Fin n, (1 - qv v ^ (n - 1 - (a : ℕ)) * y)⁻¹ ≤ ∏ _a : Fin n, (2 : ℝ) :=
          Finset.prod_le_prod₀ (fun a _ => by have := hc a; exact inv_nonneg.2 (by linarith))
            fun a _ => by
              have := hc a
              rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      _ = 2 ^ n := by simp

end ArtinGaloisProofs.z6sph
