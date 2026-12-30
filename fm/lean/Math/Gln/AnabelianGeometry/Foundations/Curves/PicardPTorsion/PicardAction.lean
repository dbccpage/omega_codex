import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerTrace.PicardDegreeZero
import Gln.AnabelianGeometry.Foundations.TraceFormula.KummerCoverTrace.TorsionModule
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.WeilSchmidt
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.AutomorphismsPreserveDegree

noncomputable section

namespace PadicSections
namespace G
namespace PicZeroAutomorphismAction

open B

variable {k N : Type} [Field k] [Field N] [Algebra k N]

def act (s : ConstantPreservingAut₃ k N) : AddMonoid.End (PicardZero k N) := PicardZero.push placeDegreeAutInvariant_holds.{0} s

def idK (k N : Type) [Field k] [Field N] [Algebra k N] : ConstantPreservingAut₃ k N :=
  ⟨RingEquiv.refl N, fun c => ⟨c, rfl⟩, fun c => ⟨c, rfl⟩⟩

theorem act_id (x : PicardZero k N) : act (idK k N) x = x := by
  induction x using QuotientAddGroup.induction_on with
  | H D =>
    change QuotientAddGroup.mk (DegreeZeroDivisors.push placeDegreeAutInvariant_holds.{0} (idK k N) D) =
      (QuotientAddGroup.mk D : PicardZero k N)
    rw [PicZeroTorsionModule.div0_id placeDegreeAutInvariant_holds.{0} (idK k N) (fun z => rfl)]

theorem act_inj (s : ConstantPreservingAut₃ k N) : Function.Injective (act s) := by
  intro x y h
  have e : ∀ z : PicardZero k N, z = PicardZero.push placeDegreeAutInvariant_holds.{0} s.inv (act s z) := by
    intro z
    show z = PicardZero.push placeDegreeAutInvariant_holds.{0} s.inv (PicardZero.push placeDegreeAutInvariant_holds.{0} s z)
    rw [← PicZeroTorsionModule.pic0_push_comp₂ placeDegreeAutInvariant_holds.{0} s.inv s (idK k N)
      (fun w => (s.σ.symm_apply_apply w).symm) z]
    exact (act_id z).symm
  rw [e x, e y, h]

theorem act_pow (s : ConstantPreservingAut₃ k N) (m : ℕ) (z : PicardZero k N) : ((act s) ^ m) z = (⇑(act s))^[m] z := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', Function.iterate_succ_apply']
    show act s (((act s) ^ m) z) = _
    rw [ih]

theorem iota_iter (s : ConstantPreservingAut₃ k N) (m : ℕ) (z : PicardZero k N) :
    PicZeroInPic.iota k N ((⇑(act s))^[m] z) = (Pic.push s)^[m] (PicZeroInPic.iota k N z) :=
  Function.Semiconj.iterate_right (f := PicZeroInPic.iota k N)
    (fun w => PicZeroInPic.iota_push placeDegreeAutInvariant_holds.{0} s w) m z

theorem fix_eq (s : ConstantPreservingAut₃ k N) (m : ℕ) :
    {x : Pic k N | x ∈ HR.pic0Set k N ∧ (Pic.push s)^[m] x = x} =
      PicZeroInPic.iota k N '' (((act s) ^ m - 1 : AddMonoid.End (PicardZero k N)).ker : Set (PicardZero k N)) := by
  ext y
  constructor
  · rintro ⟨hy, hf⟩
    obtain ⟨z, rfl⟩ := (PicZeroInPic.iota_range y).1 hy
    refine ⟨z, ?_, rfl⟩
    show ((act s) ^ m) z - z = 0
    rw [sub_eq_zero, act_pow]
    apply PicZeroInPic.iota_inj
    rw [iota_iter]; exact hf
  · rintro ⟨z, hz, rfl⟩
    have hz' : ((act s) ^ m) z - z = 0 := hz
    rw [sub_eq_zero, act_pow] at hz'
    refine ⟨(PicZeroInPic.iota_range _).2 ⟨z, rfl⟩, ?_⟩
    rw [← iota_iter, hz']

theorem fix_card (s : ConstantPreservingAut₃ k N) (m : ℕ)
    (hfin : {x : Pic k N | x ∈ HR.pic0Set k N ∧ (Pic.push s)^[m] x = x}.Finite) :
    Finite (((act s) ^ m - 1 : AddMonoid.End (PicardZero k N)).ker) ∧
      Nat.card (((act s) ^ m - 1 : AddMonoid.End (PicardZero k N)).ker) =
        {x : Pic k N | x ∈ HR.pic0Set k N ∧ (Pic.push s)^[m] x = x}.ncard := by
  rw [fix_eq] at hfin ⊢
  refine ⟨Set.finite_coe_iff.2 (Set.Finite.of_finite_image hfin PicZeroInPic.iota_inj.injOn), ?_⟩
  rw [Set.ncard_image_of_injective _ PicZeroInPic.iota_inj, ← Nat.card_coe_set_eq]; rfl

theorem of_lt {T : Type*} (f : T → T) (hf : Function.Injective f) (a b : ℕ) (h : a < b)
    (he : f^[a] = f^[b]) : ∃ e : ℕ, 1 ≤ e ∧ f^[e] = id := by
  refine ⟨b - a, by omega, funext fun x => ?_⟩
  apply (hf.iterate a)
  show f^[a] (f^[b - a] x) = f^[a] x
  rw [← Function.iterate_add_apply, Nat.add_sub_cancel' h.le, ← he]

theorem period (s : ConstantPreservingAut₃ k N) (n : ℕ) (hT : Finite (Pic0Tors k N n)) :
    ∃ e : ℕ, 1 ≤ e ∧ ∀ x : PicardZero k N, n • x = 0 → ((act s) ^ e) x = x := by
  let f : Pic0Tors k N n → Pic0Tors k N n := fun x => ⟨act s x, by
    show n • act s x = 0
    rw [← map_nsmul]; rw [show n • (x : PicardZero k N) = 0 from x.2, map_zero]⟩
  have hf : Function.Injective f := fun a b h =>
    Subtype.ext (act_inj s (congrArg Subtype.val h))
  obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite (fun m : ℕ => f^[m])
  have key : ∃ e : ℕ, 1 ≤ e ∧ f^[e] = id := by
    rcases Nat.lt_or_gt_of_ne hab with h | h
    · exact of_lt f hf a b h he
    · exact of_lt f hf b a h he.symm
  obtain ⟨e, he1, hfe⟩ := key
  refine ⟨e, he1, fun x hx => ?_⟩
  have hs : Function.Semiconj (Subtype.val : Pic0Tors k N n → PicardZero k N) f (act s) := fun _ => rfl
  have h1 := hs.iterate_right e ⟨x, hx⟩
  rw [hfe] at h1
  rw [act_pow]
  exact h1.symm

end PicZeroAutomorphismAction
end G
end PadicSections
