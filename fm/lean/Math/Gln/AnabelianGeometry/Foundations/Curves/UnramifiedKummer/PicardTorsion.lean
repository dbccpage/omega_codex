import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Defs
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.Degree

noncomputable section

namespace PadicSections
namespace G
namespace PicardTorsionCardinality

open B

variable (K F : Type) [Field K] [Field F] [Algebra K F]

def uS (l : ℕ) : Subgroup Fˣ where
  carrier := {f | ∃ D : HDiv K F, IsDivOf K F (f : F) D ∧ ∀ V, (l : ℤ) ∣ D V}
  one_mem' := ⟨0, fun V t _ => by simp, fun V => by simp⟩
  mul_mem' := by
    rintro f g ⟨D, hD, hDl⟩ ⟨E, hE, hEl⟩
    refine ⟨D + E, fun V t ht => ?_, fun V => by
      rw [Finsupp.add_apply]; exact dvd_add (hDl V) (hEl V)⟩
    rw [Units.val_mul, map_mul, hD V t ht, hE V t ht, Finsupp.add_apply,
      zpow_add₀ (Voc_unif_ne_zero V ht)]
  inv_mem' := by
    rintro f ⟨D, hD, hDl⟩
    refine ⟨-D, fun V t ht => ?_, fun V => by
      rw [Finsupp.neg_apply]; exact (dvd_neg).2 (hDl V)⟩
    rw [Units.val_inv_eq_inv_val, map_inv₀, hD V t ht, Finsupp.neg_apply, zpow_neg]

variable {K F}

theorem zpow_inj_of_lt {G : Type} [LinearOrderedCommGroupWithZero G] {a : G} (h0 : a ≠ 0)
    (h1 : a < 1) {m n : ℤ} (h : a ^ m = a ^ n) : m = n := by
  have hmn : a ^ (m - n) = 1 := by rw [zpow_sub₀ h0, h, div_self (zpow_ne_zero _ h0)]
  by_contra hne
  have hne' : m - n ≠ 0 := sub_ne_zero.mpr hne
  rcases Int.eq_nat_or_neg (m - n) with ⟨j, hj | hj⟩
  · have hj0 : j ≠ 0 := by rintro rfl; simp at hj; exact hne' hj
    rw [hj, zpow_natCast] at hmn
    exact absurd hmn (ne_of_lt (pow_lt_one₀ zero_le h1 hj0))
  · have hj0 : j ≠ 0 := by rintro rfl; simp at hj; exact hne' hj
    rw [hj, zpow_neg, zpow_natCast, inv_eq_one] at hmn
    exact absurd hmn (ne_of_lt (pow_lt_one₀ zero_le h1 hj0))

theorem div_uniq (hu : ∀ V : HPlace K F, ∃ t : F, IsUnif V t) {f : F} {D D' : HDiv K F}
    (hD : IsDivOf K F f D) (hD' : IsDivOf K F f D') : D = D' := by
  ext V
  obtain ⟨t, ht⟩ := hu V
  have h := (hD V t ht).symm.trans (hD' V t ht)
  exact zpow_inj_of_lt (Voc_unif_ne_zero V ht) ht.1 h

theorem nsmul_inj {l : ℕ} (hl : 0 < l) {D D' : HDiv K F} (h : l • D = l • D') : D = D' := by
  ext V
  have := congrArg (fun X : HDiv K F => X V) h
  simp only [Finsupp.smul_apply, nsmul_eq_mul] at this
  exact mul_left_cancel₀ (by exact_mod_cast hl.ne') this

theorem isDivOf_pow {f : F} {D : HDiv K F} (hD : IsDivOf K F f D) (l : ℕ) :
    IsDivOf K F (f ^ l) (l • D) := by
  intro V t ht
  rw [map_pow, hD V t ht, Finsupp.smul_apply, nsmul_eq_mul, ← zpow_natCast, ← zpow_mul,
    mul_comm]


theorem const_of_div_zero (hr : Module.finrank K (LSp (0 : HDiv K F)) = 1) {h : F}
    (hh : IsDivOf K F h 0) : ∃ c : K, h = algebraMap K F c := by
  have hin : ∀ x : F, IsDivOf K F x 0 → x ∈ LSp (0 : HDiv K F) := fun x hx =>
    Submodule.subset_span (fun V t ht => by rw [hx V t ht]; simp)
  have h1 : (⟨1, hin 1 (fun V t _ => by simp)⟩ : LSp (0 : HDiv K F)) ≠ 0 := by
    intro h0; exact one_ne_zero (congrArg Subtype.val h0)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ h1).1 hr ⟨h, hin h hh⟩
  refine ⟨c, ?_⟩
  have := congrArg Subtype.val hc
  simp only [SetLike.val_smul] at this
  rw [← this, Algebra.smul_def, mul_one]

variable (K F) in
def dv {l : ℕ} (f : uS K F l) : HDiv K F := Classical.choose f.2

theorem isDivOf_and_dvd_chosenDivisor {l : ℕ} (f : uS K F l) : IsDivOf K F ((f : Fˣ) : F) (dv K F f) ∧ ∀ V, (l : ℤ) ∣ dv K F f V :=
  Classical.choose_spec f.2

variable (K F) in
def dq {l : ℕ} (f : uS K F l) : HDiv K F := Finsupp.mapRange (fun n : ℤ => n / l) (by simp) (dv K F f)

theorem nsmul_dividedDivisor {l : ℕ} (f : uS K F l) : l • dq K F f = dv K F f := by
  ext V
  simp only [dq, Finsupp.smul_apply, Finsupp.mapRange_apply, nsmul_eq_mul]
  exact Int.mul_ediv_cancel' ((isDivOf_and_dvd_chosenDivisor f).2 V)

theorem isDivOf_smul_dq {l : ℕ} (f : uS K F l) : IsDivOf K F ((f : Fˣ) : F) (l • dq K F f) := by
  rw [nsmul_dividedDivisor]; exact (isDivOf_and_dvd_chosenDivisor f).1


theorem isDivOf_mul {f g : F} {D E : HDiv K F} (hD : IsDivOf K F f D) (hE : IsDivOf K F g E) :
    IsDivOf K F (f * g) (D + E) := by
  intro V t ht
  rw [map_mul, hD V t ht, hE V t ht, Finsupp.add_apply, zpow_add₀ (Voc_unif_ne_zero V ht)]

section Hom

variable (hu : ∀ V : HPlace K F, ∃ t : F, IsUnif V t) (hdeg : ∀ D ∈ Prin K F, D.deg = 0)
  {l : ℕ} (hl : 0 < l)
include hu hl

theorem dividedDivisor_mul (f g : uS K F l) : dq K F (f * g) = dq K F f + dq K F g := by
  apply nsmul_inj hl
  rw [smul_add]
  apply div_uniq hu (isDivOf_smul_dq (f * g))
  have := isDivOf_mul (isDivOf_smul_dq f) (isDivOf_smul_dq g)
  simpa only [Subgroup.coe_mul, Units.val_mul] using this

omit hu in
include hdeg in
theorem dq_mem_div0 (f : uS K F l) : dq K F f ∈ DegreeZeroDivisors K F := by
  have hP : l • dq K F f ∈ Prin K F := ⟨_, (f : Fˣ).ne_zero, isDivOf_smul_dq f⟩
  have h := hdeg _ hP
  show degHom K F (dq K F f) = 0
  have h2 : degHom K F (l • dq K F f) = 0 := h
  rw [map_nsmul, nsmul_eq_mul] at h2
  exact (mul_eq_zero.1 h2).resolve_left (by exact_mod_cast hl.ne')

omit hu in
include hdeg in
theorem mk_dq_mem_pic0Tors (f : uS K F l) :
    (QuotientAddGroup.mk (⟨dq K F f, dq_mem_div0 hdeg hl f⟩ : DegreeZeroDivisors K F) : PicardZero K F) ∈ Pic0Tors K F l := by
  show l • (QuotientAddGroup.mk (⟨dq K F f, dq_mem_div0 hdeg hl f⟩ : DegreeZeroDivisors K F) : PicardZero K F) = 0
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
  exact ⟨_, (f : Fˣ).ne_zero, isDivOf_smul_dq f⟩

include hdeg in
def psi : uS K F l →* Multiplicative (Pic0Tors K F l) :=
  MonoidHom.mk' (fun f => Multiplicative.ofAdd
    ⟨QuotientAddGroup.mk (⟨dq K F f, dq_mem_div0 hdeg hl f⟩ : DegreeZeroDivisors K F), mk_dq_mem_pic0Tors hdeg hl f⟩)
    (fun f g => by
      apply Multiplicative.toAdd.injective
      apply Subtype.ext
      simp only [toAdd_ofAdd, toAdd_mul, AddSubgroup.coe_add]
      rw [← QuotientAddGroup.mk_add]
      congr 1
      exact Subtype.ext (dividedDivisor_mul hu hl f g))

end Hom


section Ker

variable (hu : ∀ V : HPlace K F, ∃ t : F, IsUnif V t) (hdeg : ∀ D ∈ Prin K F, D.deg = 0)
  (hdv : ∀ f : F, f ≠ 0 → ∃ D : HDiv K F, IsDivOf K F f D)
  (hr : Module.finrank K (LSp (0 : HDiv K F)) = 1) (hK : IsAlgClosed K)
  {l : ℕ} (hl : 0 < l)

include hu hdeg hdv hr hK in
theorem psi_ker : (psi hu hdeg hl).ker = (twPow F l).subgroupOf (uS K F l) := by
  ext f
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  constructor
  · intro h
    have h1 : (QuotientAddGroup.mk (⟨dq K F f, dq_mem_div0 hdeg hl f⟩ : DegreeZeroDivisors K F) : PicardZero K F) = 0 :=
      congrArg Subtype.val (congrArg Multiplicative.toAdd h)
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h1
    obtain ⟨g, hg0, hg⟩ := h1
    have hq : IsDivOf K F (((f : Fˣ) : F) * (g ^ l)⁻¹) 0 := by
      have := isDivOf_mul (isDivOf_smul_dq f) (isDivOf_pow hg l)
      intro V t ht
      have h2 := this V t ht
      rw [map_mul, map_inv₀, map_pow]
      have h3 := isDivOf_pow hg l V t ht
      rw [map_pow] at h3
      rw [(isDivOf_smul_dq f) V t ht, h3, Finsupp.zero_apply, zpow_zero]
      exact mul_inv_cancel₀ (zpow_ne_zero _ (Voc_unif_ne_zero V ht))
    obtain ⟨c, hc⟩ := const_of_div_zero hr hq
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero] at hc
      exact mul_ne_zero (f : Fˣ).ne_zero (inv_ne_zero (pow_ne_zero l hg0)) hc
    obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c hl
    have hd0 : d ≠ 0 := by rintro rfl; rw [zero_pow hl.ne'] at hd; exact hc0 hd.symm
    have hgd : g * algebraMap K F d ≠ 0 := mul_ne_zero hg0 ((map_ne_zero _).2 hd0)
    refine ⟨Units.mk0 _ hgd, Units.ext ?_⟩
    simp only [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mk0]
    rw [mul_pow, ← map_pow, hd, ← hc]
    field_simp
  · rintro ⟨u, hu'⟩
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    show (QuotientAddGroup.mk (⟨dq K F f, dq_mem_div0 hdeg hl f⟩ : DegreeZeroDivisors K F) : PicardZero K F) = 0
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    obtain ⟨D, hD⟩ := hdv _ u.ne_zero
    refine ⟨_, u.ne_zero, ?_⟩
    have hfu : ((f : Fˣ) : F) = (u : F) ^ l := by
      rw [← hu']; simp [powMonoidHom_apply]
    have hDu : dq K F f = D := by
      apply nsmul_inj hl
      apply div_uniq hu (isDivOf_smul_dq f)
      rw [hfu]; exact isDivOf_pow hD l
    show IsDivOf K F (u : F) (dq K F f)
    rw [hDu]; exact hD

include hu hdeg in
theorem psi_surj : Function.Surjective (psi hu hdeg hl) := by
  intro x
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd x).1
  have ht := (Multiplicative.toAdd x).2
  have ht' : l • (QuotientAddGroup.mk y : PicardZero K F) = 0 := by rw [hy]; exact ht
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
    AddSubgroup.mem_addSubgroupOf] at ht'
  obtain ⟨f, hf0, hf⟩ := ht'
  have hmem : Units.mk0 f hf0 ∈ uS K F l :=
    ⟨_, hf, fun V => by
      simp only [AddSubgroup.coe_nsmul, Finsupp.smul_apply, nsmul_eq_mul]
      exact dvd_mul_right _ _⟩
  refine ⟨⟨_, hmem⟩, ?_⟩
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  show (QuotientAddGroup.mk (⟨dq K F ⟨_, hmem⟩, dq_mem_div0 hdeg hl _⟩ : DegreeZeroDivisors K F) : PicardZero K F) = _
  rw [← hy]
  congr 1
  apply Subtype.ext
  apply nsmul_inj hl
  apply div_uniq hu (isDivOf_smul_dq ⟨_, hmem⟩)
  simpa using hf

include hu hdeg hdv hr hK hl in
theorem pic_card : Nat.card (Pic0Tors K F l) =
    Nat.card (uS K F l ⧸ (twPow F l).subgroupOf (uS K F l)) := by
  have e := (QuotientGroup.quotientMulEquivOfEq (psi_ker hu hdeg hdv hr hK hl)).symm.trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (psi_surj hu hdeg hl))
  exact (Nat.card_congr (e.toEquiv.trans Multiplicative.toAdd)).symm

end Ker

end PicardTorsionCardinality
end G
end PadicSections

end
