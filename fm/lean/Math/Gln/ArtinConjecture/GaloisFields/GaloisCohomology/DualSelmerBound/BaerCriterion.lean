import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Module.ZMod
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.EuclideanDomain.Int
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.DualModuleBound

theorem baer_zmod (n : ℕ) [NeZero n] : Module.Baer (ZMod n) (ZMod n) := by
  intro I g
  haveI : IsPrincipalIdealRing (ZMod n) :=
    IsPrincipalIdealRing.of_surjective (Int.castRingHom (ZMod n)) ZMod.intCast_surjective
  obtain ⟨d, hd⟩ := (IsPrincipalIdealRing.principal I).principal
  have hdI : d ∈ I := hd ▸ Ideal.mem_span_singleton_self d
  obtain ⟨w, hw⟩ : ∃ w, g ⟨d, hdI⟩ = d * w := by
    set v := g ⟨d, hdI⟩ with hvdef
    set D := d.val
    set e := Nat.gcd D n
    have hn0 : 0 < n := NeZero.pos n
    have he : 0 < e := Nat.gcd_pos_of_pos_right _ hn0
    have hne : e ∣ n := Nat.gcd_dvd_right _ _
    have heD : e ∣ D := Nat.gcd_dvd_left _ _
    have hdD : (D : ZMod n) = d := ZMod.natCast_zmod_val d
    have hkill : ((n / e : ℕ) : ZMod n) * d = 0 := by
      rw [← hdD, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
      obtain ⟨a, ha⟩ := heD
      obtain ⟨b, hb⟩ := hne
      refine ⟨a, ?_⟩
      rw [ha]
      conv_lhs => rw [hb]
      rw [Nat.mul_div_cancel_left _ he]
      conv_rhs => rw [hb]
      ring
    have hv : ((n / e : ℕ) : ZMod n) * v = 0 := by
      have h1 := g.map_smul ((n / e : ℕ) : ZMod n) ⟨d, hdI⟩
      have h0 : ((n / e : ℕ) : ZMod n) • (⟨d, hdI⟩ : I) = 0 := Subtype.ext (by simp [hkill])
      rw [h0, map_zero, smul_eq_mul] at h1
      exact h1.symm
    set V := v.val
    have hvV : (V : ZMod n) = v := ZMod.natCast_zmod_val v
    have heV : e ∣ V := by
      rw [← hvV, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at hv
      have hn : n = (n / e) * e := (Nat.div_mul_cancel hne).symm
      have hv' : (n / e) * e ∣ (n / e) * V := hn ▸ hv
      exact Nat.dvd_of_mul_dvd_mul_left (Nat.div_pos (Nat.le_of_dvd hn0 hne) he) hv'
    have hbez := Nat.gcd_eq_gcd_ab D n
    have hez : (e : ZMod n) = d * ((Nat.gcdA D n : ℤ) : ZMod n) := by
      have := congrArg (fun z : ℤ => (z : ZMod n)) hbez
      simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul, ZMod.natCast_self, zero_mul, add_zero] at this
      rw [show ((Nat.gcd D n : ℕ) : ZMod n) = (e : ZMod n) from rfl] at this
      rw [this, hdD]
    refine ⟨((Nat.gcdA D n : ℤ) : ZMod n) * ((V / e : ℕ) : ZMod n), ?_⟩
    have hV2 : (V : ZMod n) = (e : ZMod n) * ((V / e : ℕ) : ZMod n) := by
      rw [← Nat.cast_mul, Nat.mul_div_cancel' heV]
    rw [← hvV, hV2, hez]
    ring
  refine ⟨(LinearMap.id : ZMod n →ₗ[ZMod n] ZMod n).smulRight w, fun x hx => ?_⟩
  rw [hd] at hx
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hx
  have h2 : (⟨r * d, hd ▸ hx⟩ : I) = r • (⟨d, hdI⟩ : I) := Subtype.ext (by simp [smul_eq_mul])
  rw [h2, g.map_smul, hw]
  simp [smul_eq_mul, mul_assoc]

theorem ext_hom (n : ℕ) [NeZero n] {Y X : Type} [AddCommGroup Y] [AddCommGroup X]
    (hY : ∀ y : Y, n • y = 0) (hX : ∀ x : X, n • x = 0) (f : Y →+ X) (hf : Function.Injective f)
    (h : Y →+ ZMod n) : ∃ H : X →+ ZMod n, ∀ y, H (f y) = h y := by
  let _ : Module (ZMod n) Y := AddCommGroup.zmodModule hY
  let _ : Module (ZMod n) X := AddCommGroup.zmodModule hX
  obtain ⟨H, hH⟩ := (baer_zmod n).extension_property (f.toZModLinearMap n) hf (h.toZModLinearMap n)
  exact ⟨H.toAddMonoidHom, fun y => LinearMap.congr_fun hH y⟩

theorem divide (n c : ℕ) [NeZero n] {X : Type} [AddCommGroup X] (hX : ∀ x : X, n • x = 0)
    (F : X →+ ZMod n) (hF : ∀ x : X, c • x = 0 → F x = 0) : ∃ H : X →+ ZMod n, ∀ x, H (c • x) = F x := by
  let mc : X →+ X := nsmulAddMonoidHom c
  have hker : mc.ker ≤ F.ker := fun x hx => hF x hx
  let h0 : X ⧸ mc.ker →+ ZMod n := QuotientAddGroup.lift mc.ker F hker
  let e := QuotientAddGroup.quotientKerEquivRange mc
  let h : mc.range →+ ZMod n := h0.comp e.symm.toAddMonoidHom
  obtain ⟨H, hH⟩ := ext_hom n (fun y : mc.range => Subtype.ext (by simp [hX])) hX mc.range.subtype
    Subtype.val_injective h
  refine ⟨H, fun x => ?_⟩
  have := hH ⟨c • x, x, rfl⟩
  show H (mc.range.subtype ⟨c • x, x, rfl⟩) = F x
  rw [this]
  have he : e.symm ⟨c • x, x, rfl⟩ = (x : X ⧸ mc.ker) := by
    rw [AddEquiv.symm_apply_eq]
    rfl
  simp only [h, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, he, h0, QuotientAddGroup.lift_mk]

end ArtinGaloisProofs.DualModuleBound
