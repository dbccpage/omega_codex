import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PicardPTorsion.AbelianizedLayer
import Gln.AnabelianGeometry.Foundations.Curves.PicardPTorsion.PrimaryFixedPoints
import Gln.AnabelianGeometry.Foundations.Curves.PicardPTorsion.PicardAction
import Gln.AnabelianGeometry.Foundations.Curves.PicardPTorsion.Valuations
import Gln.AnabelianGeometry.Foundations.Curves.PicardPTorsion.UnitRootCongruence
import Gln.AnabelianGeometry.Foundations.Curves.PicardPTorsion.RootProducts
import Gln.AnabelianGeometry.Foundations.Curves.PicardPTorsion.ValuationRatio
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.AllClosedFields
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.CountableClosedFields

noncomputable section

namespace PadicSections
namespace G
namespace PicZeroTorsionUnitRoots

open B

theorem TL3_of (hPA : UltralimitFunctionField.PicAll) : PadicSections.G.AbelianisedLayerKummer.SingleFunctionFieldTorsion := by
  intro p hp k N _ _ _ _ _ _ hFF g hg d hd s hs horb P hPm hdeg hW PP hv
  have hPic : PicHyp k N := by
    obtain ⟨l, hl1, hl⟩ := Nat.exists_infinite_primes (p + 1)
    exact (hPA k N p l (g : ℤ) inferInstance hp inferInstance hl (by omega) hFF hg).1
  set σ := PicZeroAutomorphismAction.act s with hσ
  obtain ⟨e, he1, hper⟩ := PicZeroAutomorphismAction.period s (p ^ 2) (hPic.fin (p ^ 2) (Nat.one_le_pow _ _ hp.pos))
  obtain ⟨d0, hd0, hcong⟩ := UnitRootPowerCongruence.unit_root PP p hp hv P hPm
  set j := e * d0 with hjdef
  have hj : 1 ≤ j := Nat.mul_pos he1 hd0
  have htriv : ∀ x : PicardZero k N, (p ^ 2) • x = 0 → (σ ^ j) x = x := by
    intro x hx
    rw [hjdef, pow_mul]
    have h1 : ∀ n : ℕ, ((σ ^ e) ^ n) x = x := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ']
        show (σ ^ e) (((σ ^ e) ^ n) x) = x
        rw [ih]; exact hper x hx
    exact h1 d0
  have hroot : ∀ α ∈ (P.map (Int.castRingHom HR.Qb)).roots, PP.valuation α = 1 →
      PP.valuation (α ^ j - 1) < PP.valuation (p : HR.Qb) := by
    intro α hα hu
    have h1 := hcong α (ValuationOverRationalPrime.root_mem PP P hPm α hα) (Polynomial.mem_roots'.1 hα).2 hu
    rw [hjdef, mul_comm, pow_mul]
    exact ValuationOverRationalPrime.pow_near PP p hv _ h1 e
  have hcnt : ∀ m : ℕ, 1 ≤ m → Finite (PrimaryFixedPointCount.Fix σ m) ∧
      ((Nat.card (PrimaryFixedPointCount.Fix σ m) : HR.Qb) =
        ((P.map (Int.castRingHom HR.Qb)).roots.map (fun α => 1 - α ^ m)).prod) := by
    intro m hm
    obtain ⟨-, -, hfS, hcS⟩ := hW m hm
    obtain ⟨hF, hc⟩ := PicZeroAutomorphismAction.fix_card s m hfS
    refine ⟨hF, (RootProductTransfer.prod_transfer P m _ ?_).symm⟩
    rw [show Nat.card (PrimaryFixedPointCount.Fix σ m) = _ from hc]
    exact hcS.symm
  have hjp : 1 ≤ j * p := Nat.mul_pos hj hp.pos
  obtain ⟨hFj, hcj⟩ := hcnt j hj
  obtain ⟨hFjp, hcjp⟩ := hcnt (j * p) hjp
  have hG := PrimaryFixedPointCount.primePart_card_fix_mul_eq_mul_card_torsion p hp σ (fun x => hPic.div p hp.pos x)
    (fun n hn => by
      haveI := hPic.fin n hn
      exact Finite.of_equiv _ (Equiv.subtypeEquivRight (fun (x : PicardZero k N) =>
        (Iff.rfl : x ∈ Pic0Tors k N n ↔ n • x = 0)))) j htriv
  have hval := RootProductValuationRatio.val_ratio p hp PP hv P hPm j hj hroot
  rw [← hcjp, ← hcj] at hval
  have hne : ∀ m, Finite (PrimaryFixedPointCount.Fix σ m) → Nat.card (PrimaryFixedPointCount.Fix σ m) ≠ 0 :=
    fun m _ => Nat.card_pos.ne'
  rw [ValuationOverRationalPrime.nat_eq PP p hp hv _ (hne _ hFjp), ValuationOverRationalPrime.nat_eq PP p hp hv _ (hne _ hFj),
    ← pow_add] at hval
  have hp0 : 0 < PP.valuation (p : HR.Qb) :=
    (Valuation.pos_iff _).2 (Nat.cast_ne_zero.2 hp.ne_zero)
  have hexp := (pow_right_strictAnti₀ hp0 hv).injective hval
  rw [hexp, pow_add, mul_comm] at hG
  have hcard := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) hG
  rw [hcard]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun (x : PicardZero k N) =>
    (Iff.rfl : x ∈ Pic0Tors k N p ↔ p • x = 0)))

theorem TL3_holds : PadicSections.G.AbelianisedLayerKummer.SingleFunctionFieldTorsion :=
  TL3_of (PicardTorsionClosedField.picAll PicardCountableClosedField.picAny)

end PicZeroTorsionUnitRoots
end G
end PadicSections
