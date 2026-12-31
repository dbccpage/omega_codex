import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerZetaSums.UnitInvariance
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldStatements.Statement
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldStatements.DivisorInverseFiniteness


noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots
namespace IdeleDivisorFiniteness

variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]

end IdeleDivisorFiniteness
end FunctionFieldLFunctionRoots
end G
end PadicSections
namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots
namespace IdeleDivisorFiniteness
variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]
theorem ideleFunctionInvariance_cst (d : AD l ka K) (hok : IsBasicWhittakerData d) (M : B.HDiv ka K) (x h : Ide ka K) (a : Kˣ)
    (ha : ∀ v, (h : B.HPlace ka K → Kˣ) v = a) : ideleBallFunction d M (x * h) = ideleBallFunction d M x := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hB⟩ := hok
  obtain ⟨hu, -, -, -, hdivex, hdeg0, -, -, hidv⟩ := hB
  obtain ⟨Dx, hx⟩ := hidv x
  obtain ⟨Da, hDa⟩ := hdivex (a : K) a.ne_zero
  have hh : IsIdDiv h Da := by
    intro V t ht; rw [ha V]; exact hDa V t ht
  unfold ideleBallFunction
  rw [ideleDivisor₂_eq hu (ideleDivisor₂_isMul hx hh), ideleDivisor₂_eq hu hx]
  have hf : ideleComponentFamily (x * h) = (a : K) • ideleComponentFamily x := by
    funext V
    simp only [ideleComponentFamily, Pi.smul_apply, smul_eq_mul, Subgroup.coe_mul, Pi.mul_apply, Units.val_mul, ha V]
    ring
  rw [hf, show -(Dx + Da) - M = (-Dx - M) - Da by abel]
  exact whittakerSum_smul_principal d hu hdivex hdeg0 hDa _ _

end IdeleDivisorFiniteness
end FunctionFieldLFunctionRoots
end G
end PadicSections

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots
namespace IdeleDivisorFiniteness

variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem ideleFunctionInvariance_unit (d : AD l ka K) (hok : IsBasicWhittakerData d) (M : B.HDiv ka K) (hM0 : 0 ≤ M)
    (hsq : ∀ V, M V ≤ 1) (x h : Ide ka K)
    (hunit : ∀ v : B.HPlace ka K, v.1.valuation ((h : B.HPlace ka K → Kˣ) v : K) = 1)
    (hcong : ∀ v : B.HPlace ka K, 0 < M v →
      v.1.valuation (((h : B.HPlace ka K → Kˣ) v : K) - 1) < 1) :
    ideleBallFunction d M (x * h) = ideleBallFunction d M x := by
  obtain ⟨-, -, -, -, -, -, hW, -, -, -, -, -, -, hB⟩ := hok
  obtain ⟨hu, -, -, -, -, -, -, -, hidv⟩ := hB
  obtain ⟨-, -, -, -, -, hkill, -, -⟩ := hW
  have hk : ∀ a ∈ PadicSections.K.RrA d.K0, d.om a = 0 := (hkill d.K0).2 le_rfl
  obtain ⟨Dx, hx⟩ := hidv x
  have hh : IsIdDiv h 0 := by
    intro V t ht; rw [hunit V]; simp
  unfold ideleBallFunction
  rw [ideleDivisor₂_eq hu (ideleDivisor₂_isMul hx hh), ideleDivisor₂_eq hu hx, add_zero]
  unfold WhittakerSum
  congr 1
  refine finsum_congr fun b => finsum_congr fun hb => ?_
  congr 2
  rw [← sub_eq_zero, ← map_sub, ← smul_sub]
  apply hk
  intro V t ht
  have hne := B.Voc_unif_ne_zero V ht
  have e : (b • (ideleComponentFamily (x * h) - ideleComponentFamily x)) V =
      b * ((x : B.HPlace ka K → Kˣ) V : K) * (((h : B.HPlace ka K → Kˣ) V : K) - 1) := by
    simp only [ideleComponentFamily, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Subgroup.coe_mul, Pi.mul_apply,
      Units.val_mul]
    ring
  have hb' := mem_LSp_iff₂.1 hb.1 V t ht
  have hx' := hx V t ht
  have hh' : V.1.valuation (((h : B.HPlace ka K → Kˣ) V : K) - 1) ≤ V.1.valuation t ^ (M V) := by
    have h01 : M V = 0 ∨ M V = 1 := by
      have := hM0 V; have := hsq V; simp only [Finsupp.coe_zero, Pi.zero_apply] at *; omega
    rcases h01 with h0 | h1
    · rw [h0, zpow_zero]
      refine (Valuation.map_sub _ _ _).trans ?_
      rw [hunit V, map_one, max_self]
    · rw [h1, zpow_one]
      exact ht.2 _ (hcong V (by rw [h1]; exact one_pos))
  rw [e, map_mul, map_mul]
  calc V.1.valuation b * V.1.valuation ((x : B.HPlace ka K → Kˣ) V : K) *
        V.1.valuation (((h : B.HPlace ka K → Kˣ) V : K) - 1)
      ≤ V.1.valuation t ^ (-((d.K0 - (-Dx - M)) V)) * V.1.valuation t ^ (Dx V) *
          V.1.valuation t ^ (M V) := mul_le_mul' (mul_le_mul' hb' (le_of_eq hx')) hh'
    _ = V.1.valuation t ^ (-(d.K0 V)) := by
      rw [← zpow_add₀ hne, ← zpow_add₀ hne]
      congr 1
      simp only [Finsupp.sub_apply, Finsupp.neg_apply]
      ring

theorem whittakerSum_idele_invariance : IdeleBallFunctionInvariant := by
  intro l _ ka K _ _ _ d hok M hM0 hsq
  suffices H : ∀ h ∈ principalMulCongruenceIdeles ka K M, ∀ x, ideleBallFunction d M (x * h) = ideleBallFunction d M x from
    fun x h hh => H h hh x
  intro h hh
  induction hh using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with ⟨a, ha⟩ | ⟨hunit, hcong⟩
    · exact fun x => ideleFunctionInvariance_cst d hok M x y a ha
    · exact fun x => ideleFunctionInvariance_unit d hok M hM0 hsq x y hunit hcong
  | one => intro x; rw [mul_one]
  | mul y z _ _ ihy ihz => intro x; rw [← mul_assoc, ihz, ihy]
  | inv y _ ih =>
    intro x
    have := ih (x * y⁻¹)
    rw [inv_mul_cancel_right] at this
    exact this.symm

end IdeleDivisorFiniteness
end FunctionFieldLFunctionRoots
end G
end PadicSections
