import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTorsion.Main
import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobenius.ActionOfPowers
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.TorsionPushforward

noncomputable section

namespace PadicSections
namespace G
namespace PicZeroTorsionCoordinates

open B WeilBoundSetting O
open scoped Matrix

variable {k L : Type} [Field k] [Field L] [Algebra k L]

def iota (k L : Type) [Field k] [Field L] [Algebra k L] : PicardZero k L →+ Pic k L :=
  QuotientAddGroup.map _ _ (DegreeZeroDivisors k L).subtype fun D hD => by
    rw [AddSubgroup.mem_comap]
    exact AddSubgroup.mem_addSubgroupOf.1 hD

theorem iota_mk (D : DegreeZeroDivisors k L) :
    iota k L (QuotientAddGroup.mk D) = (QuotientAddGroup.mk D.1 : Pic k L) := rfl

theorem iota_inj : Function.Injective (iota k L) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  induction z using QuotientAddGroup.induction_on with
  | H D =>
    rw [iota_mk, QuotientAddGroup.eq_zero_iff] at hz
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    exact hz

theorem iota_push (s : ConstantPreservingAut₃ k L) (z : PicardZero k L) :
    iota k L (PicardZero.push placeDegreeAutInvariant_holds s z) = Pic.push s (iota k L z) := by
  induction z using QuotientAddGroup.induction_on with
  | H D => rfl

theorem pic_push_inv (s : ConstantPreservingAut₃ k L) (x : Pic k L) : Pic.push s (Pic.push s.inv x) = x := by
  induction x using QuotientAddGroup.induction_on with
  | H D =>
    change (QuotientAddGroup.mk (HDiv.push s (HDiv.push s.inv D)) : Pic k L) = _
    rw [PicTorsionPushInverse.hDiv_push_push_inv]

def picZeroTorsionToPic (k L : Type) [Field k] [Field L] [Algebra k L] (m : ℕ) : Pic0Tors k L m →+ Pic k L :=
  (iota k L).comp (Pic0Tors k L m).subtype

theorem picZeroTorsionToPic_injective (m : ℕ) : Function.Injective (picZeroTorsionToPic k L m) :=
  iota_inj.comp Subtype.val_injective

theorem tors_lift {m : ℕ} (x : Pic k L) (hx : x ∈ pic0Set k L) (hm : m • x = 0) :
    ∃ z : Pic0Tors k L m, picZeroTorsionToPic k L m z = x := by
  obtain ⟨D, rfl⟩ := hx
  refine ⟨⟨QuotientAddGroup.mk D, ?_⟩, rfl⟩
  show m • (QuotientAddGroup.mk D : PicardZero k L) = 0
  apply iota_inj
  rw [map_nsmul, map_zero]
  exact hm

theorem picZeroTorsionToPic_mem {m : ℕ} (z : Pic0Tors k L m) :
    picZeroTorsionToPic k L m z ∈ pic0Set k L ∧ m • picZeroTorsionToPic k L m z = 0 := by
  obtain ⟨z, hz⟩ := z
  induction z using QuotientAddGroup.induction_on with
  | H D =>
    refine ⟨⟨D, rfl⟩, ?_⟩
    rw [← map_nsmul]
    have : m • (⟨QuotientAddGroup.mk D, hz⟩ : Pic0Tors k L m) = 0 := Subtype.ext hz
    rw [this, map_zero]

theorem tors_nsmul {m : ℕ} (z : Pic0Tors k L m) : m • z = 0 := Subtype.ext z.2

def coord {m n : ℕ} (xt : Fin n → Pic0Tors k L m) : (Fin n → ZMod m) →+ Pic0Tors k L m :=
  ∑ i, (ZMod.lift m ⟨zmultiplesHom _ (xt i), by
    rw [zmultiplesHom_apply, natCast_zsmul, tors_nsmul]⟩).comp
    (Pi.evalAddMonoidHom (fun _ => ZMod m) i)

theorem coord_int {m n : ℕ} (xt : Fin n → Pic0Tors k L m) (b : Fin n → ℤ) :
    coord xt (fun i => (b i : ZMod m)) = ∑ i, b i • xt i := by
  simp [coord, ZMod.lift_coe]

theorem val_cast {m : ℕ} [NeZero m] (a : ZMod m) : (((a.val : ℕ) : ℤ) : ZMod m) = a := by
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]


theorem coord_exists_int {m n : ℕ} [NeZero m] (a : Fin n → ZMod m) :
    ∃ b : Fin n → ℤ, a = fun i => (b i : ZMod m) :=
  ⟨fun i => ((a i).val : ℤ), funext fun i => (val_cast (a i)).symm⟩

theorem picZeroTorsionToPic_coord {m n : ℕ} (xt : Fin n → Pic0Tors k L m) (x : Fin n → Pic k L)
    (hxt : ∀ i, picZeroTorsionToPic k L m (xt i) = x i) (b : Fin n → ℤ) :
    picZeroTorsionToPic k L m (coord xt (fun i => (b i : ZMod m))) = ∑ i, b i • x i := by
  rw [coord_int, map_sum]
  simp only [map_zsmul, hxt]

theorem coord_inj {m n : ℕ} [NeZero m] (xt : Fin n → Pic0Tors k L m) (x : Fin n → Pic k L)
    (hxt : ∀ i, picZeroTorsionToPic k L m (xt i) = x i)
    (hind : ∀ a : Fin n → ℤ, ∑ i, a i • x i = 0 → ∀ i, ((m : ℕ) : ℤ) ∣ a i) :
    Function.Injective (coord xt) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨b, rfl⟩ := coord_exists_int a
  have h := congrArg (picZeroTorsionToPic k L m) ha
  rw [picZeroTorsionToPic_coord xt x hxt, map_zero] at h
  funext i
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (hind b h i)

theorem coord_surj {m n : ℕ} (xt : Fin n → Pic0Tors k L m) (x : Fin n → Pic k L)
    (hxt : ∀ i, picZeroTorsionToPic k L m (xt i) = x i)
    (hsp : ∀ y ∈ pic0Set k L, m • y = 0 → ∃ a : Fin n → ℤ, y = ∑ i, a i • x i) :
    Function.Surjective (coord xt) := by
  intro z
  obtain ⟨h1, h2⟩ := picZeroTorsionToPic_mem z
  obtain ⟨b, hb⟩ := hsp _ h1 h2
  refine ⟨fun i => (b i : ZMod m), picZeroTorsionToPic_injective m ?_⟩
  rw [picZeroTorsionToPic_coord xt x hxt, hb]

theorem push_basis {m n : ℕ} (xt : Fin n → Pic0Tors k L m) (x : Fin n → Pic k L)
    (hxt : ∀ i, picZeroTorsionToPic k L m (xt i) = x i) (s : ConstantPreservingAut₃ k L) (M : Matrix (Fin n) (Fin n) ℤ)
    (hM : ∀ j, Pic.push s (x j) = ∑ i, M i j • x i) (j : Fin n) :
    Pic0Tors.push placeDegreeAutInvariant_holds s m (xt j) = ∑ i, M i j • xt i := by
  apply picZeroTorsionToPic_injective m
  rw [map_sum]
  simp only [map_zsmul, hxt]
  rw [← hM j, ← hxt j]
  exact iota_push s _

theorem push_coord {m n : ℕ} [NeZero m] (xt : Fin n → Pic0Tors k L m) (x : Fin n → Pic k L)
    (hxt : ∀ i, picZeroTorsionToPic k L m (xt i) = x i) (s : ConstantPreservingAut₃ k L) (M : Matrix (Fin n) (Fin n) ℤ)
    (hM : ∀ j, Pic.push s (x j) = ∑ i, M i j • x i) (a : Fin n → ZMod m) :
    Pic0Tors.push placeDegreeAutInvariant_holds s m (coord xt a) =
      coord xt (M.map (Int.cast : ℤ → ZMod m) *ᵥ a) := by
  obtain ⟨b, rfl⟩ := coord_exists_int a
  have hv : (M.map (Int.cast : ℤ → ZMod m) *ᵥ fun i => (b i : ZMod m)) =
      fun i => (((M *ᵥ b) i : ℤ) : ZMod m) := by
    funext i
    simp [Matrix.mulVec, dotProduct]
  rw [hv, coord_int, coord_int, map_sum]
  simp only [map_zsmul, push_basis xt x hxt s M hM, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  simp [Matrix.mulVec, dotProduct, mul_comm]

theorem picZeroTorsion_push_pow {m : ℕ} (s : ConstantPreservingAut₃ k L) (j : ℕ) (z : Pic0Tors k L m) :
    Pic0Tors.push placeDegreeAutInvariant_holds (ConstantPreservingAutPowers.pow s j) m z =
      (Pic0Tors.push placeDegreeAutInvariant_holds s m)^[j] z := by
  apply Subtype.ext
  induction j with
  | zero => exact pic0_push_one _ _
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    change PicardZero.push _ (ConstantPreservingAutPowers.mul s (ConstantPreservingAutPowers.pow s j)) (z : PicardZero k L) =
      PicardZero.push _ s (((Pic0Tors.push _ s m)^[j] z : Pic0Tors k L m) : PicardZero k L)
    rw [pic0_push_mul_apply, ← ih]
    rfl

theorem iter_coord {m n : ℕ} [NeZero m] (xt : Fin n → Pic0Tors k L m) (x : Fin n → Pic k L)
    (hxt : ∀ i, picZeroTorsionToPic k L m (xt i) = x i) (s : ConstantPreservingAut₃ k L) (M : Matrix (Fin n) (Fin n) ℤ)
    (hM : ∀ j, Pic.push s (x j) = ∑ i, M i j • x i) (j : ℕ) (a : Fin n → ZMod m) :
    (Pic0Tors.push placeDegreeAutInvariant_holds s m)^[j] (coord xt a) =
      coord xt ((M.map (Int.cast : ℤ → ZMod m)) ^ j *ᵥ a) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, push_coord xt x hxt s M hM, Matrix.mulVec_mulVec,
      pow_succ']

theorem place_push_pow_eq_iterate₃ (s : ConstantPreservingAut₃ k L) (j : ℕ) :
    HPlace.push (ConstantPreservingAutPowers.pow s j) = (HPlace.push s)^[j] := by
  funext V
  induction j with
  | zero => exact ConstantPreservingAutPowers.push_one V
  | succ j ih =>
    rw [Function.iterate_succ_apply', ← ih]
    exact ConstantPreservingAutPowers.push_mul s _ V

end PicZeroTorsionCoordinates
end G
end PadicSections
