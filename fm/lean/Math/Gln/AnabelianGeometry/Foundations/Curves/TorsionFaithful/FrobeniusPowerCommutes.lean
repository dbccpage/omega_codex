import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TorsionFaithful.CommutingAutomorphisms
import Gln.AnabelianGeometry.Foundations.Ordinarity.Frobenius.FunctionsFixedByPower
import Gln.AnabelianGeometry.Foundations.Ordinarity.Automorphisms.FixedPlacesBound
import Gln.AnabelianGeometry.Foundations.Ordinarity.Divisors.ZerosFinite
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesDegreeOne

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem exists_frobenius_pow_comm_aut {q : ℕ} [IsAlgClosed k] [CharP k q] (hq : q.Prime)
    (hk : ∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) (hF : IsFunField k F)
    (m : FrobeniusModel q k F) (s : ConstantPreservingAut₃ k F) (hs : e2OverK s) :
    ∃ t : ℕ, 0 < t ∧ ∀ y, (ConstantPreservingAutPowers.pow m.pi t).σ (s.σ y) = s.σ ((ConstantPreservingAutPowers.pow m.pi t).σ y) := by
  classical
  obtain ⟨S, hS⟩ := hF.1
  have hfix : ∀ x : F, ∃ n : ℕ, 0 < n ∧ (ConstantPreservingAutPowers.pow m.pi n).σ x = x :=
    fun x => exists_frobenius_pow_fixing_function q k F hq hk hF m x
  choose nf hnf hf using hfix
  set t : ℕ := ∏ x ∈ S, (nf x * nf (s.σ x)) with ht
  have htpos : 0 < t := Finset.prod_pos fun x _ => Nat.mul_pos (hnf x) (hnf _)
  have hfx : ∀ x ∈ S, (ConstantPreservingAutPowers.pow m.pi t).σ x = x ∧
      (ConstantPreservingAutPowers.pow m.pi t).σ (s.σ x) = s.σ x := by
    intro x hx
    have hd := Finset.dvd_prod_of_mem (fun x => nf x * nf (s.σ x)) hx
    obtain ⟨c, hc⟩ := (dvd_mul_right (nf x) (nf (s.σ x))).trans hd
    obtain ⟨c', hc'⟩ := (dvd_mul_left (nf (s.σ x)) (nf x)).trans hd
    refine ⟨?_, ?_⟩
    · rw [← ht] at hc; rw [hc]; exact autPow_mul_apply_eq_self _ _ _ (hf x) c
    · rw [← ht] at hc'; rw [hc']; exact autPow_mul_apply_eq_self _ _ _ (hf _) c'
  refine ⟨t, htpos, ?_⟩
  let f : F →+* F := (ConstantPreservingAutPowers.pow m.pi t).σ.toRingHom.comp s.σ.toRingHom
  let g : F →+* F := s.σ.toRingHom.comp (ConstantPreservingAutPowers.pow m.pi t).σ.toRingHom
  have hle : (⊤ : IntermediateField k F).toSubfield ≤ RingHom.eqLocusField f g := by
    rw [← hS, IntermediateField.adjoin_toSubfield, Subfield.closure_le]
    rintro y (⟨c, rfl⟩ | hy)
    · change (ConstantPreservingAutPowers.pow m.pi t).σ (s.σ (algebraMap k F c)) =
        s.σ ((ConstantPreservingAutPowers.pow m.pi t).σ (algebraMap k F c))
      rw [hs c, FrobeniusModel.pow_const, hs]
    · change (ConstantPreservingAutPowers.pow m.pi t).σ (s.σ y) = s.σ ((ConstantPreservingAutPowers.pow m.pi t).σ y)
      rw [(hfx y hy).1, (hfx y hy).2]
  intro y
  exact hle (show y ∈ (⊤ : IntermediateField k F) from IntermediateField.mem_top)

end

end G
end PadicSections
