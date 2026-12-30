import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusEigenvectors.PicardFixedClassesFinite
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusEigenvectors.PairingTorsionEigenvector
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.WeilPairing.PerfectnessCharZeroFiniteField
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilPairingPerfect.Main
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsion.OrdinaryCover
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.MovingLemma
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilPairing.Main
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.DivisibilityFinitenessCount
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Ordinarity.Frobenius.AlgebraicOverPrimeField

noncomputable section

namespace PadicSections
namespace G

open B PadicSections.O

theorem picZero_frobenius_eigenvector_bound : PicZeroFrobeniusEigenvectorBound := by
  intro k F _ _ _ hk hF hd q s hq hs ho
  have : IsAlgClosed k := hk
  refine ⟨finite_frobenius_fixed_picZero hk hF hd s hq hs ho, ?_⟩
  intro n hnk x hx
  have hp := ringChar_prime_of_frobenius s hq hs
  have hper := exists_pow_ringChar_pow_eq_self s hq hs ho
  have hSc : PadicSections.V.IsCharZeroOrAlgOverFinite k := isCharZeroOrAlgOverFinite_of_pow_eq_self (ringChar k) hp hper
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hnk
    · exact h
  obtain ⟨d, hd1, hqd⟩ := hq
  have : ExpChar k (ringChar k) := ExpChar.prime hp
  set τ : k ≃+* k := iterateFrobeniusEquiv k (ringChar k) d with hτ
  have hτa : ∀ c : k, τ c = c ^ q := by
    intro c; rw [hτ, iterateFrobeniusEquiv_apply, hqd, iterateFrobenius_def]
  have hOn : PadicSections.V.ActsOnConstantsBy s τ := by
    intro c; rw [hs, hτa, map_pow]
  obtain ⟨e, hIs, hPr⟩ := PadicSections.K.ClPair_main k F hF n hn hnk
  have hperf := PadicSections.V.CPPerfG_main PadicSections.V.CBaseT_base PadicSections.K.ClPerf_main PadicSections.K.ClTorDivP_main
    PadicSections.K.moving_lemma_curve PadicSections.K.ClPair_main PadicSections.K.ClLev_main k F hSc hF n hn hnk e hIs
  have hfinT : {y : PicardZero k F | n • y = 0}.Finite := by
    have := PadicSections.K.picTorsionFiniteCharZeroOrFinite_holds₂ k F hSc hF n hn hnk
    exact Set.toFinite ((Pic0Tors k F n : AddSubgroup (PicardZero k F)) : Set (PicardZero k F))
  have hcop : Nat.Coprime q n := by
    rw [hqd]
    apply Nat.Coprime.pow_left
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hdvd
    exact hnk ((CharP.cast_eq_zero_iff k (ringChar k) n).2 hdvd)
  let Fx : AddSubgroup (PicardZero k F) :=
    AddMonoidHom.eqLocus (PicardZero.push hd s) (AddMonoidHom.id (PicardZero k F))
  have hkill := card_fixed_smul_eigenvector_eq_zero (P := PicardZero.push hd s) (N := n) (q := q) (e := e) hn hcop hfinT
    hPr.1 hPr.2.1 hPr.2.2.1
    (fun a b ha hb => by rw [hPr.2.2.2 hd s τ hOn a b ha hb, hτa])
    hperf Fx (fun y hy => hy) x.2 (congrArg Subtype.val hx)
  apply Subtype.ext
  show Nat.card {y : PicardZero k F // PicardZero.push hd s y = y} • (x : PicardZero k F) = 0
  exact hkill

end G
end PadicSections

end
