import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerPairing.Values

noncomputable section

namespace PadicSections
namespace G
namespace KummerPairingAdditive

open B V K UnramifiedGaloisCover KummerValueOnTorsion

variable {k F : Type} [Field k] [Field F] [Algebra k F]
variable {Om : Type} [Field Om] [Algebra F Om]

theorem transfer [IsAlgClosed k] (hF : IsFunField k F) {n : ℕ} [NeZero n] {ζ : k}
    (hζ : IsPrimitiveRoot ζ n) (σ : Om ≃ₐ[F] Om) (D : DegreeZeroDivisors k F) (f : F) (hf : f ≠ 0)
    (hfD : IsDivOf k F f (n • (D : HDiv k F))) (r : Om) (hr : r ^ n = algebraMap F Om f)
    (a : ZMod n) (ha : σ r = algebraMap F Om (algebraMap k F ζ) ^ a.val * r) :
    IsKummerValue n ζ σ (QuotientAddGroup.mk D : PicardZero k F) a := by
  intro D' hD' f' hf' hf'D r' hr'
  have hB := CBaseT_base k F hF
  have hmem := QuotientAddGroup.eq.1 hD'
  rw [AddSubgroup.mem_addSubgroupOf] at hmem
  obtain ⟨g, hg0, hg⟩ := hmem
  have hq : IsDivOf k F (f * (f' * g ^ n)⁻¹) 0 := by
    refine isDivOf_congr (isDivOf_mul hfD (isDivOf_inv (isDivOf_mul hf'D (isDivOf_pow hg n)))) ?_
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg, smul_add, smul_neg]
    abel
  obtain ⟨c, hc⟩ := exists_eq_const_of_isDivOf_zero hB.2.2.2.1 hq
  have hn0 : n ≠ 0 := NeZero.ne n
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [zero_pow hn0, eq_comm, map_eq_zero] at hr
    exact hf hr
  have hr'0 : r' ≠ 0 := by
    rintro rfl
    rw [zero_pow hn0, eq_comm, map_eq_zero] at hr'
    exact hf' hr'
  have hG0 : algebraMap F Om g ≠ 0 := (map_ne_zero _).2 hg0
  set s := r / (r' * algebraMap F Om g) with hs
  have hsn : s ^ n = algebraMap F Om (algebraMap k F c) := by
    rw [← hc, hs, div_pow, mul_pow, hr, hr', ← map_pow, map_mul, map_inv₀, map_mul, div_eq_mul_inv]
  obtain ⟨d, hd⟩ := root_const hζ hsn
  have hσs : σ s = s := by rw [hd, AlgEquiv.commutes]
  have hrs : r = s * (r' * algebraMap F Om g) := by
    rw [hs, div_mul_cancel₀ _ (mul_ne_zero hr'0 hG0)]
  have hs0 : s ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hrs; exact hr0 hrs
  have key : s * (σ r' * algebraMap F Om g) =
      s * (algebraMap F Om (algebraMap k F ζ) ^ a.val * r' * algebraMap F Om g) := by
    have h1 := ha
    rw [hrs, map_mul, map_mul, hσs, AlgEquiv.commutes] at h1
    rw [h1]; ring
  have key2 := mul_left_cancel₀ hs0 key
  exact mul_right_cancel₀ hG0 key2

theorem data [IsAlgClosed Om] {n : ℕ} [NeZero n] (x : Pic0Tors k F n) :
    ∃ (D : DegreeZeroDivisors k F) (f : F) (r : Om), (QuotientAddGroup.mk D : PicardZero k F) = (x : PicardZero k F) ∧
      f ≠ 0 ∧ IsDivOf k F f (n • (D : HDiv k F)) ∧ r ^ n = algebraMap F Om f := by
  obtain ⟨D, hD⟩ := QuotientAddGroup.mk_surjective (x : PicardZero k F)
  have hx : n • (x : PicardZero k F) = 0 := x.2
  rw [← hD, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
    AddSubgroup.mem_addSubgroupOf] at hx
  obtain ⟨f, hf0, hf⟩ := hx
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F Om f)
    (Nat.pos_of_ne_zero (NeZero.ne n))
  refine ⟨D, f, r, hD, hf0, ?_, hr⟩
  simpa [AddSubgroup.coe_nsmul] using hf

end KummerPairingAdditive
end G
end PadicSections

namespace PadicSections
namespace G
namespace KummerPairingAdditive

open B V K UnramifiedGaloisCover KummerValueOnTorsion

variable {k F : Type} [Field k] [Field F] [Algebra k F]
variable {Om : Type} [Field Om] [Algebra F Om]

theorem r_ne {n : ℕ} [NeZero n] {f : F} (hf : f ≠ 0) {r : Om} (hr : r ^ n = algebraMap F Om f) :
    r ≠ 0 := by
  rintro rfl
  rw [zero_pow (NeZero.ne n), eq_comm, map_eq_zero] at hr
  exact hf hr

theorem exists_val [IsAlgClosed k] [IsAlgClosed Om] (hF : IsFunField k F) {n : ℕ} [NeZero n]
    {ζ : k} (hζ : IsPrimitiveRoot ζ n) (σ : Om ≃ₐ[F] Om) (x : Pic0Tors k F n) :
    ∃ a : ZMod n, IsKummerValue n ζ σ (x : PicardZero k F) a := by
  obtain ⟨D, f, r, hD, hf, hfD, hr⟩ := data (Om := Om) x
  obtain ⟨a, ha⟩ := sig_root hζ σ hr (r_ne hf hr)
  exact ⟨a, hD ▸ transfer hF hζ σ D f hf hfD r hr a ha⟩

theorem val_uniq [IsAlgClosed Om] {n : ℕ} [NeZero n] {ζ : k} (hζ : IsPrimitiveRoot ζ n)
    (σ : Om ≃ₐ[F] Om) (x : Pic0Tors k F n) {a b : ZMod n}
    (ha : IsKummerValue n ζ σ (x : PicardZero k F) a) (hb : IsKummerValue n ζ σ (x : PicardZero k F) b) : a = b := by
  obtain ⟨D, f, r, hD, hf, hfD, hr⟩ := data (Om := Om) x
  exact val_unique hζ (r_ne hf hr) ((ha D hD f hf hfD r hr).symm.trans (hb D hD f hf hfD r hr))

theorem val_add_x [IsAlgClosed k] [IsAlgClosed Om] (hF : IsFunField k F) {n : ℕ} [NeZero n]
    {ζ : k} (hζ : IsPrimitiveRoot ζ n) (σ : Om ≃ₐ[F] Om) (x y : Pic0Tors k F n) {a b : ZMod n}
    (ha : IsKummerValue n ζ σ (x : PicardZero k F) a) (hb : IsKummerValue n ζ σ (y : PicardZero k F) b) :
    IsKummerValue n ζ σ ((x + y : Pic0Tors k F n) : PicardZero k F) (a + b) := by
  obtain ⟨D, f, r, hD, hf, hfD, hr⟩ := data (Om := Om) x
  obtain ⟨D', f', r', hD', hf', hfD', hr'⟩ := data (Om := Om) y
  have h1 := ha D hD f hf hfD r hr
  have h2 := hb D' hD' f' hf' hfD' r' hr'
  have hz : (algebraMap F Om (algebraMap k F ζ)) ^ n = 1 := by
    rw [← map_pow, ← map_pow, hζ.pow_eq_one, map_one, map_one]
  have e := transfer hF hζ σ (D + D') (f * f') (mul_ne_zero hf hf')
    (isDivOf_congr (isDivOf_mul hfD hfD') (by simp [smul_add])) (r * r')
    (by rw [mul_pow, hr, hr', map_mul]) (a + b) (by
      rw [map_mul, h1, h2, ZMod.val_add, pow_mod_of hz, pow_add]; ring)
  rw [QuotientAddGroup.mk_add, hD, hD'] at e
  simpa using e

theorem val_add_sigma [IsAlgClosed k] [IsAlgClosed Om] (hF : IsFunField k F) {n : ℕ} [NeZero n]
    {ζ : k} (hζ : IsPrimitiveRoot ζ n) (σ τ : Om ≃ₐ[F] Om) (x : Pic0Tors k F n) {a b : ZMod n}
    (ha : IsKummerValue n ζ σ (x : PicardZero k F) a) (hb : IsKummerValue n ζ τ (x : PicardZero k F) b) :
    IsKummerValue n ζ (σ * τ) (x : PicardZero k F) (a + b) := by
  obtain ⟨D, f, r, hD, hf, hfD, hr⟩ := data (Om := Om) x
  have h1 := ha D hD f hf hfD r hr
  have h2 := hb D hD f hf hfD r hr
  have hz : (algebraMap F Om (algebraMap k F ζ)) ^ n = 1 := by
    rw [← map_pow, ← map_pow, hζ.pow_eq_one, map_one, map_one]
  have e := transfer hF hζ (σ * τ) D f hf hfD r hr (a + b) (by
    rw [AlgEquiv.mul_apply, h2, map_mul, map_pow, AlgEquiv.commutes, h1, ZMod.val_add,
      pow_mod_of hz, pow_add]; ring)
  rwa [hD] at e

end KummerPairingAdditive
end G
end PadicSections

namespace PadicSections
namespace G
namespace KummerPairingAdditive

open B V K UnramifiedGaloisCover KummerValueOnTorsion

variable {k F : Type} [Field k] [Field F] [Algebra k F]
variable {Om : Type} [Field Om] [Algebra F Om]

def kp [IsAlgClosed k] [IsAlgClosed Om] (hF : IsFunField k F) {n : ℕ} [NeZero n] {ζ : k}
    (hζ : IsPrimitiveRoot ζ n) (σ : Om ≃ₐ[F] Om) : Pic0Tors k F n →+ ZMod n :=
  AddMonoidHom.mk' (fun x => Classical.choose (exists_val hF hζ σ x)) (fun x y =>
    val_uniq hζ σ (x + y) (Classical.choose_spec (exists_val hF hζ σ (x + y)))
      (val_add_x hF hζ σ x y (Classical.choose_spec (exists_val hF hζ σ x))
        (Classical.choose_spec (exists_val hF hζ σ y))))

theorem kummerPairing_isKummerValue [IsAlgClosed k] [IsAlgClosed Om] (hF : IsFunField k F) {n : ℕ} [NeZero n]
    {ζ : k} (hζ : IsPrimitiveRoot ζ n) (σ : Om ≃ₐ[F] Om) (x : Pic0Tors k F n) :
    IsKummerValue n ζ σ (x : PicardZero k F) (kp hF hζ σ x) :=
  Classical.choose_spec (exists_val hF hζ σ x)

theorem kummerPairing_eq_of_isKummerValue [IsAlgClosed k] [IsAlgClosed Om] (hF : IsFunField k F) {n : ℕ} [NeZero n]
    {ζ : k} (hζ : IsPrimitiveRoot ζ n) (σ : Om ≃ₐ[F] Om) (x : Pic0Tors k F n) {a : ZMod n}
    (ha : IsKummerValue n ζ σ (x : PicardZero k F) a) : kp hF hζ σ x = a :=
  val_uniq hζ σ x (kummerPairing_isKummerValue hF hζ σ x) ha

theorem kummerPairing_mul [IsAlgClosed k] [IsAlgClosed Om] (hF : IsFunField k F) {n : ℕ} [NeZero n]
    {ζ : k} (hζ : IsPrimitiveRoot ζ n) (σ τ : Om ≃ₐ[F] Om) :
    kp hF hζ (σ * τ) = kp hF hζ σ + kp hF hζ τ := by
  ext x
  exact kummerPairing_eq_of_isKummerValue hF hζ _ x (val_add_sigma hF hζ σ τ x (kummerPairing_isKummerValue hF hζ σ x) (kummerPairing_isKummerValue hF hζ τ x))

theorem kummerPairing_apply_root [IsAlgClosed k] [IsAlgClosed Om] (hF : IsFunField k F) {n : ℕ} [NeZero n]
    {ζ : k} (hζ : IsPrimitiveRoot ζ n) (σ : Om ≃ₐ[F] Om) (x : Pic0Tors k F n) (D : DegreeZeroDivisors k F)
    (f : F) (r : Om) (hD : (QuotientAddGroup.mk D : PicardZero k F) = (x : PicardZero k F)) (hf : f ≠ 0)
    (hfD : IsDivOf k F f (n • (D : HDiv k F))) (hr : r ^ n = algebraMap F Om f) :
    σ r = algebraMap F Om (algebraMap k F ζ) ^ (kp hF hζ σ x).val * r :=
  kummerPairing_isKummerValue hF hζ σ x D hD f hf hfD r hr

theorem kummerPairing_eq_zero_iff [IsAlgClosed k] [IsAlgClosed Om] (hF : IsFunField k F) {n : ℕ} [NeZero n]
    {ζ : k} (hζ : IsPrimitiveRoot ζ n) (σ : Om ≃ₐ[F] Om) (x : Pic0Tors k F n) (D : DegreeZeroDivisors k F)
    (f : F) (r : Om) (hD : (QuotientAddGroup.mk D : PicardZero k F) = (x : PicardZero k F)) (hf : f ≠ 0)
    (hfD : IsDivOf k F f (n • (D : HDiv k F))) (hr : r ^ n = algebraMap F Om f) :
    kp hF hζ σ x = 0 ↔ σ r = r := by
  rw [kummerPairing_apply_root hF hζ σ x D f r hD hf hfD hr]
  constructor
  · intro h; rw [h, ZMod.val_zero, pow_zero, one_mul]
  · intro h
    apply val_unique (F := F) (Om := Om) hζ (r_ne hf hr)
    rw [h, ZMod.val_zero, pow_zero, one_mul]

end KummerPairingAdditive
end G
end PadicSections
