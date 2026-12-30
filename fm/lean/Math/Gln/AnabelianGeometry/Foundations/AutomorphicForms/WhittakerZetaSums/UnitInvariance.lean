import Mathlib
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerZetaSums.IdeleDivisors
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.DegreeBound

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem mem_LSp_iff₂ {D : B.HDiv ka K} {b : K} : b ∈ B.LSp D ↔ B.InL D b :=
  ⟨PadicSections.K.inL_of_mem_LSp, fun h => Submodule.subset_span h⟩

theorem isDivOf_unique_of_exists_isUnif (hu : ∀ V : B.HPlace ka K, ∃ t : K, B.IsUnif V t) {b : K}
    {D D' : B.HDiv ka K} (h : B.IsDivOf ka K b D) (h' : B.IsDivOf ka K b D') : D = D' := by
  ext V
  obtain ⟨t, ht⟩ := hu V
  have e := (h V t ht).symm.trans (h' V t ht)
  have h0 : 0 < V.1.valuation t := zero_lt_iff.2 (B.Voc_unif_ne_zero V ht)
  exact zpow_right_injective₀ h0 ht.1.ne e

theorem dvF_eq_of_isDivOf_of_exists_isUnif (hu : ∀ V : B.HPlace ka K, ∃ t : K, B.IsUnif V t) {b : K}
    {D : B.HDiv ka K} (h : B.IsDivOf ka K b D) : dvF ka b = D := by
  have hex : ∃ D, B.IsDivOf ka K b D := ⟨D, h⟩
  unfold dvF; rw [dif_pos hex]; exact isDivOf_unique_of_exists_isUnif hu hex.choose_spec h

theorem isDivOf_mul₈ {b c : K} {D D' : B.HDiv ka K} (h : B.IsDivOf ka K b D)
    (h' : B.IsDivOf ka K c D') : B.IsDivOf ka K (b * c) (D + D') := by
  intro V t ht
  rw [map_mul, h V t ht, h' V t ht, Finsupp.add_apply, zpow_add₀ (B.Voc_unif_ne_zero V ht)]

theorem isDivOf_inv₉ {c : K} {D : B.HDiv ka K} (h : B.IsDivOf ka K c D) :
    B.IsDivOf ka K c⁻¹ (-D) := by
  intro V t ht
  rw [map_inv₀, h V t ht, Finsupp.neg_apply, zpow_neg]

theorem mul_mem_LSp_sub_of_isDivOf {A D : B.HDiv ka K} {b c : K} (hb : b ∈ B.LSp A) (hc : B.IsDivOf ka K c D) :
    b * c ∈ B.LSp (A - D) := by
  rw [mem_LSp_iff₂] at hb ⊢
  intro V t ht
  rw [map_mul, hc V t ht, Finsupp.sub_apply, show -(A V - D V) = -(A V) + D V by ring,
    zpow_add₀ (B.Voc_unif_ne_zero V ht)]
  exact mul_le_mul' (hb V t ht) le_rfl

end FunctionFieldLFunctionRoots
end G
end PadicSections

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem whittakerSum_smul_principal (d : AD l ka K) (hu : ∀ V : B.HPlace ka K, ∃ t : K, B.IsUnif V t)
    (hdivex : ∀ a : K, a ≠ 0 → ∃ D : B.HDiv ka K, B.IsDivOf ka K a D)
    (hdeg0 : ∀ (a : K) (D : B.HDiv ka K), a ≠ 0 → B.IsDivOf ka K a D → D.deg = 0)
    {a : Kˣ} {Da : B.HDiv ka K} (ha : B.IsDivOf ka K (a : K) Da) (D : B.HDiv ka K)
    (ξ : B.HPlace ka K → K) : WhittakerSum d (D - Da) ((a : K) • ξ) = WhittakerSum d D ξ := by
  unfold WhittakerSum
  have hdeg : (D - Da).deg = D.deg := by
    have := PadicSections.K.RiemannRochDimensionChain.deg_add (D - Da) Da
    rw [sub_add_cancel, hdeg0 _ _ a.ne_zero ha, add_zero] at this
    exact this.symm
  rw [hdeg]
  congr 1
  refine finsum_mem_eq_of_bijOn (s := {b : K | b ∈ B.LSp (d.K0 - (D - Da)) ∧ b ≠ 0})
    (t := {c : K | c ∈ B.LSp (d.K0 - D) ∧ c ≠ 0}) (fun b => b * a) ⟨?_, ?_, ?_⟩ ?_
  · intro b hb
    have h1 := mul_mem_LSp_sub_of_isDivOf hb.1 ha
    rw [show d.K0 - (D - Da) - Da = d.K0 - D by abel] at h1
    exact ⟨h1, mul_ne_zero hb.2 a.ne_zero⟩
  · intro b _ b' _ h
    exact mul_right_cancel₀ a.ne_zero h
  · intro c hc
    refine ⟨c * (a : K)⁻¹, ⟨?_, mul_ne_zero hc.2 (inv_ne_zero a.ne_zero)⟩, ?_⟩
    · have h1 := mul_mem_LSp_sub_of_isDivOf hc.1 (isDivOf_inv₉ ha)
      rwa [show d.K0 - D - -Da = d.K0 - (D - Da) by abel] at h1
    · show c * (a : K)⁻¹ * a = c
      rw [inv_mul_cancel_right₀ a.ne_zero]
  · intro b hb
    obtain ⟨Db, hDb⟩ := hdivex b hb.2
    rw [dvF_eq_of_isDivOf_of_exists_isUnif hu hDb, dvF_eq_of_isDivOf_of_exists_isUnif hu (isDivOf_mul₈ hDb ha), smul_smul,
      show Db + d.K0 - (D - Da) = Db + Da + d.K0 - D by abel]

theorem ideleFunctionInvariance_cst (d : AD l ka K) (hok : d.IsAdmissibleWhittakerData) (M : B.HDiv ka K) (x h : Ide ka K) (a : Kˣ)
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

end FunctionFieldLFunctionRoots
end G
end PadicSections

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem ideleFunctionInvariance_unit (d : AD l ka K) (hok : d.IsAdmissibleWhittakerData) (M : B.HDiv ka K) (hM0 : 0 ≤ M)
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

end FunctionFieldLFunctionRoots
end G
end PadicSections
