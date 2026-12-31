import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.PicardTorsion.KummerPairingStatements
import Gln.AnabelianGeometry.Foundations.TraceFormula.PicardTorsion.RootsOfUnity
import Gln.AnabelianGeometry.Foundations.TraceFormula.PicardTorsion.DivisorsOnCover
import Gln.AnabelianGeometry.Foundations.TraceFormula.PicardTorsion.FixedPointDivisor
import Gln.AnabelianGeometry.Foundations.TraceFormula.PicardTorsion.OrderCongruence
import Gln.AnabelianGeometry.Foundations.TraceFormula.PicardTorsion.DescentToCover
import Gln.AnabelianGeometry.Foundations.TraceFormula.PicardTorsion.PairingLemmas
import Gln.AnabelianGeometry.Foundations.Curves.DivisorDescent.AutomorphismAction
import Gln.AnabelianGeometry.Foundations.Curves.KummerPairing.Values
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusEigenvectors.FrobeniusPeriods
import Gln.AnabelianGeometry.Foundations.Ordinarity.Frobenius.AlgebraicOverPrimeField
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.AlgebraicallyClosed

noncomputable section

namespace PadicSections
namespace G
namespace WeilPairingTraceFormula

open B V K UnramifiedGaloisCover

variable {k K F' : Type} [Field k] [Field K] [Field F'] [Algebra k K] [Algebra k F']
  [Algebra K F'] [IsScalarTower k K F']

theorem fam [IsAlgClosed k] (hF' : IsFunField k F') (cv : UnramifiedGaloisCover₂ k K F') (U : F') {DU : HDiv k F'}
    (hD : IsDivOf k F' U DU) (H : (F' ≃ₐ[K] F') → F') (hH0 : ∀ σ', H σ' ≠ 0) (n q : ℕ) (hn : 0 < n)
    (hUH : ∀ σ', σ' U * H σ' ^ n = U) (I : HDiv k K) (M' : HDiv k F')
    (hM : n • M' = q • cv.pull I - DU) : IsFam (k := k) M' H := by
  intro σ'
  refine ⟨hH0 σ', ?_⟩
  obtain ⟨DH, hDH⟩ := (CBaseT_base k F' hF').2.2.1 (H σ') (hH0 σ')
  have e1 := DivisorAutomorphismAction.isDivOf_mul (DivisorAutomorphismAction.isDivOf_map σ' hD) (KummerValueOnTorsion.isDivOf_pow hDH n)
  rw [hUH] at e1
  have e2 := DivisorAutomorphismAction.isDivOf_unique hF' e1 hD
  have hX : n • (HDiv.push (ConstantPreservingAut₄ σ') M' - M') = n • DH := by
    rw [nsmul_sub, ← map_nsmul, hM, map_sub, map_nsmul, UnramifiedCoverDivisors.pull_fix]
    rw [eq_sub_of_add_eq' e2]
    abel
  have hEq : HDiv.push (ConstantPreservingAut₄ σ') M' - M' = DH := by
    ext W
    have := congrArg (fun X : HDiv k F' => X W) hX
    simp only [Finsupp.smul_apply, nsmul_eq_mul] at this
    exact mul_left_cancel₀ (by exact_mod_cast hn.ne') this
  rw [hEq]
  exact hDH

end WeilPairingTraceFormula
end G
end PadicSections

namespace PadicSections
namespace G
namespace WeilPairingTraceFormula

open B V K UnramifiedGaloisCover

theorem end_holds : FrobeniusTraceConstantExtension.TraceFormulaFromWeilPairing := by
  intro h0 h3 hnumberFieldArith hPairStatement hDP k K _ _ _ hAC hK hd Q s hQ hs ho l c hl hc hlk M _ _ eM φ hφ
  have : IsAlgClosed k := hAC
  have hp : (ringChar k).Prime := ringChar_prime_of_frobenius s hQ hs
  have hfb : IsAlgebraicOverFiniteField k := PadicSections.O.isAlgebraicOverFiniteField_of_pow_eq_self (ringChar k) hp (exists_pow_ringChar_pow_eq_self s hQ hs ho)
  have hn0 : 0 < l ^ c := pow_pos hl.pos c
  have hn2 : 2 ≤ l ^ c := le_trans hl.two_le (Nat.le_self_pow (by omega) l)
  have hnk : ((l ^ c : ℕ) : k) ≠ 0 := by rw [Nat.cast_pow]; exact pow_ne_zero _ hlk
  have : NeZero (l ^ c) := ⟨hn0.ne'⟩
  obtain ⟨ζ, hζ⟩ := RootsOfUnityCharacters.exists_prim (l ^ c) hn0 hnk
  obtain ⟨kp, hkv, hadd, hsurj, F', _, _, _, _, j, hF', ⟨cv⟩, hdeg, hker⟩ :=
    h0 k K hfb hK (AlgebraicClosure K) l c hl hc hlk ζ hζ
  have := cv.hgal
  have := cv.hfin
  obtain ⟨rs, hrs, hrsS⟩ := RootsOfUnityCharacters.restr_ex (Om := AlgebraicClosure K) j
  have hT0D : FrobeniusTraceConstantExtension.KummerPairingData (l ^ c) (AlgebraicClosure K) ζ kp F' j rs :=
    ⟨hζ, hkv, hadd, hsurj, hker, hF', hdeg, hrs, hrsS⟩
  obtain ⟨e, he, hPr⟩ := hPairStatement k K hK (l ^ c) hn0 hnk
  obtain ⟨P0, P1, -, u, h, T, hu0, hh0, hTadd, hT0, hhrs, ⟨m0, hum, hhm⟩, hinv, hcomm, heid,
    hval⟩ := hnumberFieldArith k K hK hd Q s hQ hs ho l c hl hc hlk F' cv (AlgebraicClosure K) ζ kp j rs hT0D
      e he M eM φ hφ
  have hpn : Nat.Coprime (ringChar k) (l ^ c) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_primes hp hl]
    intro hpl
    apply hlk
    rw [← hpl]
    exact ringChar.Nat.cast_ringChar
  set q := ringChar k ^ (Nat.totient (l ^ c) * (m0 + 1)) with hqdef
  have hq1 : (q : ZMod (l ^ c)) = 1 := by
    have h2 := (Nat.ModEq.pow_totient hpn).pow (m0 + 1)
    rw [one_pow, ← pow_mul] at h2
    have h3 := (ZMod.natCast_eq_natCast_iff _ _ _).2 h2
    rw [Nat.cast_one] at h3
    exact h3
  have hdvd : ringChar k ^ m0 ∣ q := pow_dvd_pow _ (by
    have := Nat.totient_pos.2 hn0
    nlinarith)
  obtain ⟨U, H, hjU, hU0, hHrs, hH0, hUH⟩ :=
    FunctionDescentToCover.desc j rs hrs hrsS u h hu0 hh0 hhrs (ringChar k) m0 q (l ^ c) hdvd hum hhm hinv
  choose lift hlift using hrsS
  set TA : (F' ≃ₐ[K] F') → Pic0Tors k K (l ^ c) := fun σ' => T (lift σ') with hTA
  have hTArs : ∀ σ, TA (rs σ) = T σ := fun σ =>
    DescentToKummerCover.additive_eq_of_restrict_eq j rs hrs T hTadd hT0 _ _ (hlift (rs σ))
  have hTAadd : ∀ σ' τ', TA (σ' * τ') = TA σ' + TA τ' := by
    intro σ' τ'
    rw [← hlift σ', ← hlift τ', ← PairingPowerRestriction.restriction_mul_of_compatible j rs hrs, hTArs, hTArs, hTArs, hTadd]
  obtain ⟨DU, hDU⟩ := (CBaseT_base k F' hF').2.2.1 U hU0
  have hcongD : ∀ W, ∃ a : ℤ,
      DU W = q * FrobeniusTraceConstantExtension.iV s Q P0 P1 (cv.res W) + ((l ^ c : ℕ) : ℤ) * a := by
    intro W
    apply PairingPowerRestriction.ord_cong hF' (l ^ c) W hDU
    intro tW htW
    exact DescentToKummerCover.cong_W hK hF' cv j W u U hU0 q (ringChar k) (l ^ c) hpn hjU _
      (fun O hO t ht => hval O (cv.res W) hO t ht) tW htW
  have hfin := PairingPowerRestriction.fix_fin cv s Q P0 P1 DU q (l ^ c) hn2 hq1 hcongD
  have hdeg1 : ∀ V : HPlace k K, V.deg = 1 := (CBaseT_base k K hK).2.2.2.2.2.1
  obtain ⟨I, hI, hdegI⟩ := TraceFormulaArithmetic.iDiv s Q P0 P1 hfin hdeg1
  obtain ⟨M', hM'⟩ := UnramifiedCoverDivisors.div_n (l ^ c) (q • cv.pull I - DU) (by
    intro W
    obtain ⟨a, ha⟩ := hcongD W
    refine ⟨-a, ?_⟩
    rw [Finsupp.sub_apply, Finsupp.smul_apply, UnramifiedGaloisCover₂.pull_apply, hI, ha, nsmul_eq_mul]
    ring)
  have hfam := fam hF' cv U hDU H hH0 (l ^ c) q hn0 hUH I M' hM'
  have hdegM : ((l ^ c : ℕ) : ℤ) * HDiv.deg M' = q * Module.finrank K F' *
      ((Nat.card {V : HPlace k K // HPlace.push s V = V} : ℤ) - 1 - Q) := by
    have e1 : HDiv.deg ((l ^ c) • M') = ((l ^ c : ℕ) : ℤ) * HDiv.deg M' := by
      change degHom k F' _ = _
      rw [map_nsmul, nsmul_eq_mul]
      rfl
    have hDP0 : HDiv.deg DU = 0 :=
      principalDegreeZeroOfBaseFacts_holds CBaseT_base riemannRoch_algClosed k F' hF' DU ⟨U, hU0, hDU⟩
    rw [← e1, hM']
    change degHom k F' _ = _
    rw [map_sub, map_nsmul]
    change q • HDiv.deg (cv.pull I) - HDiv.deg DU = _
    rw [hDP k K F' hK hF' cv I, hdegI, hDP0, nsmul_eq_mul]
    ring
  have hom : ∀ σ τ, omega H (rs σ) (rs τ) = algebraMap k F'
      (ζ ^ (kp σ ((fun σ' => q • TA σ') (rs τ)) - kp τ ((fun σ' => q • TA σ') (rs σ))).val) := by
    intro σ τ
    rw [FunctionDescentToCover.omH j rs hrs h H q hHrs hH0 σ τ _ (hcomm σ τ)]
    congr 1
    simp only [hTArs, map_nsmul, ← smul_sub, RootsOfUnityCharacters.zpow_val_nsmul hζ]
  have heid' : ∀ (x : Pic0Tors k K (l ^ c)) σ, e (x : PicardZero k K)
      ((fun σ' => q • TA σ') (rs σ) : PicardZero k K) = ζ ^ (kp σ (eM ((q • φ) (eM.symm x)))).val := by
    intro x σ
    simp only [hTArs, AddSubgroup.coe_nsmul, LinearMap.smul_apply, map_nsmul,
      RootsOfUnityCharacters.zpow_val_nsmul hζ]
    rw [PairingPowerRestriction.e_pow e hn0 hPr _ _ x.2 (T σ).2, heid x σ]
  have h3' := h3 k K F' hfb hK cv l c hl hc hlk (AlgebraicClosure K) ζ kp j rs hT0D e he M eM
    (q • φ) (fun σ' => q • TA σ') (by intro σ' τ'; simp only [hTAadd, smul_add]) heid' M' H hfam
    hom
  rw [map_nsmul] at h3'
  have hd0 : 0 < Module.finrank K F' := Module.finrank_pos
  have harith := TraceFormulaArithmetic.arith (l ^ c) (Module.finrank K F') q hd0 hq1 _ (HDiv.deg M')
    (LinearMap.trace (ZMod (l ^ c)) M φ) hdegM h3'
  refine ⟨hfin, ?_⟩
  push_cast at harith
  linear_combination harith

end WeilPairingTraceFormula
end G
end PadicSections
