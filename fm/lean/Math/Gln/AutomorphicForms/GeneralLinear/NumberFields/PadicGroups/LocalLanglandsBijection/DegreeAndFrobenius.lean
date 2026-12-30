import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.ResidueDegrees
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.Uniqueness
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.InertiaGroupMean
import Gln.GaussianModel.QuaternionForms.WeilGroup.NumberFields.Profinite

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup spinChar)
open Automorphic (IsChar)
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection.BoundedParameterInverseRoots
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Cuspidal
open GeneralLinearForms.Cuspidal.UnitaryCharacterTheory (ip)

variable {K : Type} [Field K] [NumberField K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {φ ψ : CompletionLanglandsSubgroup t → ℂ}

section
omit [NumberField K]
theorem deg_one : WeilGroup.deg (1 : CompletionLanglandsSubgroup t).1.1 = 0 := rfl
theorem deg_mul (g h : CompletionLanglandsSubgroup t) : WeilGroup.deg (g * h).1.1 = WeilGroup.deg g.1.1 + WeilGroup.deg h.1.1 := rfl
theorem deg_inv (g : CompletionLanglandsSubgroup t) : WeilGroup.deg (g⁻¹).1.1 = -WeilGroup.deg g.1.1 := rfl
theorem deg_pow (g : CompletionLanglandsSubgroup t) (k : ℕ) : WeilGroup.deg (g ^ k).1.1 = k * WeilGroup.deg g.1.1 := QuaternionForms.Local.Fields.deg_pow
theorem deg_zpow (g : CompletionLanglandsSubgroup t) (k : ℤ) : WeilGroup.deg (g ^ k).1.1 = k * WeilGroup.deg g.1.1 := QuaternionForms.Local.Fields.deg_zpow
theorem continuous_deg : Continuous fun g : CompletionLanglandsSubgroup t => WeilGroup.deg g.1.1 := QuaternionForms.Weil.Numbers.continuous_deg.comp (by fun_prop)

variable (t) in
def degHom : CompletionLanglandsSubgroup t →* Multiplicative ℤ := .mk' (fun g => .ofAdd (WeilGroup.deg g.1.1)) fun _ _ => rfl
variable (t) in
abbrev Zero : Subgroup (CompletionLanglandsSubgroup t) := (degHom t).ker
theorem mem_Zero {g : CompletionLanglandsSubgroup t} : g ∈ Zero t ↔ WeilGroup.deg g.1.1 = 0 := Iff.rfl
theorem coe_Zero : (Zero t : Set (CompletionLanglandsSubgroup t)) = degreeZero t := rfl
theorem isOpen_degreeZero : IsOpen (degreeZero t) := (isOpen_discrete {0}).preimage continuous_deg
theorem isClosed_degreeZero : IsClosed (degreeZero t) := (isClosed_discrete {0}).preimage continuous_deg

def spin : GaussianFoundations.Lie.S3 →* CompletionLanglandsSubgroup t := .mk' (fun c => ⟨(1, c), (CompletionLanglandsSubgroup t).one_mem⟩) fun _ _ => Subtype.ext (Prod.ext (mul_one _).symm rfl)
theorem continuous_spin : Continuous (spin (t := t)) := (continuous_const.prodMk continuous_id).subtype_mk _
theorem deg_spin (c) : WeilGroup.deg (spin (t := t) c).1.1 = 0 := rfl

theorem log_pos : 0 < Real.log (p : ℕ) := Real.log_pos (Nat.one_lt_cast.2 p.2.one_lt)
theorem nu_zero : nu (t := t) 0 = 1 := funext fun g => by simp [nu]
theorem nu_add (s s' : ℂ) : nu (t := t) (s + s') = nu s * nu s' := funext fun g => by
  rw [Pi.mul_apply, nu, nu, nu, ← exp_add]; congr 1; ring
theorem nu_neg_mul (s : ℂ) (φ : CompletionLanglandsSubgroup t → ℂ) : nu (-s) * (nu s * φ) = φ := by rw [← mul_assoc, ← nu_add, neg_add_cancel, nu_zero, one_mul]
theorem nu_mul_neg (s : ℂ) (φ : CompletionLanglandsSubgroup t → ℂ) : nu s * (nu (-s) * φ) = φ := by rw [← mul_assoc, ← nu_add, add_neg_cancel, nu_zero, one_mul]
theorem nu_ne_zero (s : ℂ) (g : CompletionLanglandsSubgroup t) : nu s g ≠ 0 := exp_ne_zero _
theorem nu_of_deg (s : ℂ) {g : CompletionLanglandsSubgroup t} (h : WeilGroup.deg g.1.1 = 0) : nu s g = 1 := by simp [nu, h]
theorem nu_one (s : ℂ) : nu s (1 : CompletionLanglandsSubgroup t) = 1 := nu_of_deg s rfl
theorem nu_mul (s : ℂ) (g h : CompletionLanglandsSubgroup t) : nu s (g * h) = nu s g * nu s h := by
  rw [nu, nu, nu, ← exp_add, deg_mul]; congr 1; push_cast; ring
def nuHom (s : ℂ) : CompletionLanglandsSubgroup t →* ℂ := ⟨⟨nu s, nu_one s⟩, nu_mul s⟩
theorem nu_pow (s : ℂ) (g : CompletionLanglandsSubgroup t) (k : ℕ) : nu s (g ^ k) = nu s g ^ k := map_pow (nuHom s) g k
theorem nu_zpow (s : ℂ) (g : CompletionLanglandsSubgroup t) (k : ℤ) : nu s (g ^ k) = nu s g ^ k := map_zpow (nuHom s) g k
theorem nu_inv (s : ℂ) (g : CompletionLanglandsSubgroup t) : nu s g⁻¹ = nu (-s) g := by
  rw [nu, nu, deg_inv]; congr 1; push_cast; ring
theorem star_nu (s : ℂ) : star (nu (t := t) s) = nu (conj s) := funext fun g => by
  rw [Pi.star_apply, nu, nu, star_def, ← exp_conj]; simp [-natCast_log]
theorem star_nu_I (y : ℝ) : star (nu (t := t) (y * I)) = nu (-(y * I)) := by rw [star_nu]; simp
theorem norm_nu (s : ℂ) (g : CompletionLanglandsSubgroup t) : ‖nu s g‖ = Real.exp (-s.re * WeilGroup.deg g.1.1 * Real.log (p : ℕ)) := by
  rw [nu, norm_exp]; simp [-natCast_log]
theorem continuous_nu (s : ℂ) : Continuous (nu (t := t) s) :=
  (continuous_of_discreteTopology (f := fun k : ℤ => exp (-s * k * Real.log (p : ℕ)))).comp continuous_deg
theorem continuous_nu_left (g : CompletionLanglandsSubgroup t) : Continuous fun s => nu s g := by unfold nu; fun_prop
theorem isChar_nu (y : ℝ) : IsChar 1 (nu (t := t) (y * I)) := Automorphic.isChar_one_iff.2 ⟨continuous_nu _, fun g => by simp [norm_nu], nu_mul _⟩
theorem isChar_twist {d : ℕ} (y : ℝ) (h : IsChar d φ) : IsChar d (nu (y * I) * φ) := ((isChar_nu y).mul h).of_eq (one_mul d) fun _ => rfl
theorem eff_twist (y : ℝ) (h : Eff φ) : Eff (nu (y * I) * φ) := h.imp fun _ => isChar_twist y
theorem eff_twist_iff (y : ℝ) : Eff (nu (y * I) * φ) ↔ Eff φ := ⟨fun h => by simpa [nu_neg_mul] using eff_twist (-y) h, eff_twist y⟩
theorem twist_mul_star (y : ℝ) (φ ψ : CompletionLanglandsSubgroup t → ℂ) : nu (y * I) * φ * star (nu (y * I) * ψ) = φ * star ψ := by
  rw [star_mul', star_nu_I, mul_mul_mul_comm, mul_assoc, nu_mul_neg]
theorem ip_nu_imaginary_mul (y : ℝ) (φ ψ : CompletionLanglandsSubgroup t → ℂ) : ip (nu (y * I) * φ) (nu (y * I) * ψ) = ip φ ψ := UnitaryCharacterTheory.innerProduct_congr₂ (twist_mul_star y φ ψ)
theorem irred_twist_iff (y : ℝ) : Irred (nu (y * I) * φ) ↔ Irred φ := by rw [Irred, Irred, eff_twist_iff, twist_mul_star]
theorem irred_twist (y : ℝ) (h : Irred φ) : Irred (nu (y * I) * φ) := (irred_twist_iff y).2 h
theorem exists_nu_eq {g : CompletionLanglandsSubgroup t} (h : WeilGroup.deg g.1.1 ≠ 0) {u : ℂ} (hu : ‖u‖ = 1) : ∃ y : ℝ, nu (y * I) g = u := by
  obtain ⟨θ, rfl⟩ := (norm_eq_one_iff u).1 hu
  refine ⟨-θ / (WeilGroup.deg g.1.1 * Real.log (p : ℕ)), congrArg exp ?_⟩
  have a : ((WeilGroup.deg g.1.1 : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 h
  have b := ofReal_ne_zero.2 (log_pos (p := p)).ne'
  rw [ofReal_div, ofReal_mul, ofReal_neg, ofReal_intCast]
  field_simp
end

theorem isCompact_degreeZero : IsCompact (degreeZero t) :=
  ((CompletionLanglandsSubgroup t).isClosed_of_isOpen (Uniq.isOpen_embeddingStabilizer t)).isClosedEmbedding_subtypeVal.isCompact_preimage ((QuaternionForms.Weil.Numbers.isCompact_deg 0).prod isCompact_univ) |>.of_isClosed_subset
    isClosed_degreeZero fun _ h => ⟨h, trivial⟩
theorem compactSpace_Zero : CompactSpace (Zero t) := isCompact_iff_compactSpace.1 isCompact_degreeZero

theorem one_lt_q (v : Pl K) : 1 < q v := one_lt_two.trans_le ((Main.Top.numberFieldPlaces_residueCard_holds K).1 v)
theorem q_eq (hp : PlaceOf t v) : q v = ((p : ℕ) : ℝ) ^ primeDegreeK v := by
  rw [← Nat.cast_pow, ← Twisted.DecompositionGroups₂.norm_eq hp]; rfl
theorem nu_of_deg_eq (hp : PlaceOf t v) (s : ℂ) {g : CompletionLanglandsSubgroup t} (h : WeilGroup.deg g.1.1 = primeDegreeK v) : nu s g = qs v s := by
  have := one_lt_q v
  rw [qs, cpow_def_of_ne_zero (ofReal_ne_zero.2 (by positivity)), ← ofReal_log (by positivity), q_eq hp, Real.log_pow, nu, h]
  congr 1; rw [ofReal_mul, ofReal_natCast, Int.cast_natCast]; ring

theorem exists_frobenius [RankinSelbergDefinitions.AdeleTopologyProperties K] (hp : PlaceOf t v) : ∃ F : CompletionLanglandsSubgroup t, F.1.2 = 1 ∧ WeilGroup.deg F.1.1 = primeDegreeK v ∧ ∀ g, ∃ k : ℤ, ∃ n ∈ degreeZero t, g = n * F ^ k := by
  obtain ⟨a, g, hg, d⟩ := Pairs.s_degrees K p t v hp
  refine ⟨⟨(g.1, 1), hg⟩, rfl, d, fun x => ?_⟩
  obtain ⟨k, e⟩ := a x x.2
  refine ⟨k, _, ?_, (inv_mul_cancel_right _ _).symm⟩
  rw [← coe_Zero, SetLike.mem_coe, mem_Zero, deg_mul, deg_inv, deg_zpow, e, d, mul_comm, add_neg_cancel]
theorem primeDegreeK_pos (v : Pl K) : 0 < primeDegreeK v := Well.deg_pos v

end GeneralLinearForms.LocalBijection.BoundedParameterInverseRoots
