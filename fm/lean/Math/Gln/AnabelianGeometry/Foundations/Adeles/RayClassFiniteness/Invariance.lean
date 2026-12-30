import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.LocalIdeles
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldStatements.Inverse
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldStatements.Finiteness
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldStatements.Divisor
import Gln.AnabelianGeometry.Foundations.Curves.DivisorFiniteness.PlacesOfGivenDegree
import Gln.AnabelianGeometry.Foundations.Adeles.RayClassFiniteness.UnitIdeles

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem ok0_of_okZ {d : AD l ka K} {Z : Finset (B.HPlace ka K)} {t : B.HPlace ka K → EllAdicAlgClosure l}
    (hok : OkZ d Z t) : IdeleDivisorFiniteness.IsBasicWhittakerData d := by
  obtain ⟨hp, hl, hv, hka, hch, ⟨hF, hW, hψ, hpi⟩, hx0, -⟩ := hok
  have : Finite ka := hka
  exact ⟨hp, hl, hv, hka, hch, hF, hW, hψ, hpi, hx0, trivial, trivial, functionFieldDivisorFiniteness_holds ka K hF,
    base_holds ka K hF⟩

theorem invariant_of_mem_closure_idele {R : Type} {S : Set (Ide ka K)} {F : Ide ka K → R}
    (hS : ∀ h ∈ S, ∀ x, F (x * h) = F x) : ∀ h ∈ Subgroup.closure S, ∀ x, F (x * h) = F x := by
  intro h hh
  induction hh using Subgroup.closure_induction with
  | mem y hy => exact hS y hy
  | one => intro x; rw [mul_one]
  | mul y z _ _ ihy ihz => intro x; rw [← mul_assoc, ihz, ihy]
  | inv y _ ih =>
    intro x
    have := ih (x * y⁻¹)
    rw [inv_mul_cancel_right] at this
    exact this.symm

theorem mul_invariant_sup_of_invariant {R : Type} {A B : Subgroup (Ide ka K)} {F : Ide ka K → R}
    (hA : ∀ h ∈ A, ∀ x, F (x * h) = F x) (hB : ∀ h ∈ B, ∀ x, F (x * h) = F x) :
    ∀ h ∈ A ⊔ B, ∀ x, F (x * h) = F x := by
  intro h hh x
  obtain ⟨y, hy, z, hz, rfl⟩ := Subgroup.mem_sup.1 hh
  rw [← mul_assoc, hB z hz, hA y hy]

theorem ideleBallFunction_mul_congruent_unit (d : AD l ka K) (hok : IdeleDivisorFiniteness.IsBasicWhittakerData d) (N : B.HDiv ka K) (x h : Ide ka K)
    (hunit : ∀ v : B.HPlace ka K, v.1.valuation ((h : B.HPlace ka K → Kˣ) v : K) = 1)
    (hcong : ∀ v, Og v (ideleComponentFamily h v - 1) (N v)) :
    ideleBallFunction d N (x * h) = ideleBallFunction d N x := by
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
  have hh' : V.1.valuation (((h : B.HPlace ka K → Kˣ) V : K) - 1) ≤ V.1.valuation t ^ (N V) :=
    hcong V t ht
  rw [e, map_mul, map_mul]
  calc V.1.valuation b * V.1.valuation ((x : B.HPlace ka K → Kˣ) V : K) *
        V.1.valuation (((h : B.HPlace ka K → Kˣ) V : K) - 1)
      ≤ V.1.valuation t ^ (-((d.K0 - (-Dx - N)) V)) * V.1.valuation t ^ (Dx V) *
          V.1.valuation t ^ (N V) := mul_le_mul' (mul_le_mul' hb' (le_of_eq hx')) hh'
    _ = V.1.valuation t ^ (-(d.K0 V)) := by
      rw [← zpow_add₀ hne, ← zpow_add₀ hne]
      congr 1
      simp only [Finsupp.sub_apply, Finsupp.neg_apply]
      ring

theorem ideleBallFunction_mul_raySubgroup (d : AD l ka K) (hok : IdeleDivisorFiniteness.IsBasicWhittakerData d) (N : B.HDiv ka K) :
    ∀ h ∈ RaySubgroupOfDivisor N, ∀ x, ideleBallFunction d N (x * h) = ideleBallFunction d N x := by
  apply mul_invariant_sup_of_invariant
  · apply invariant_of_mem_closure_idele
    rintro y ⟨a, ha⟩ x
    exact IdeleDivisorFiniteness.ideleFunctionInvariance_cst d hok N x y a ha
  · apply invariant_of_mem_closure_idele
    rintro y ⟨hunit, hcong⟩ x
    exact ideleBallFunction_mul_congruent_unit d hok N x y hunit hcong

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
