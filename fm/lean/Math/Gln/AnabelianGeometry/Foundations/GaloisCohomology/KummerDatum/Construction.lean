import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerDatum.Lemmas

noncomputable section

namespace PadicSections
namespace G
namespace KummerTwistRatio

open KummerCharacterFamilies

variable {K : Type} [Field K]

theorem hasCoprimeFieldSizes_of_charP (p l : ℕ) (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l) (D : HE.Datum K)
    [CharP D.Om p] (hR : HE.DensityEvaluationRootConditions p l D) : HasCoprimeFieldSizes p l D := by
  intro b
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨z, hz⟩ := hR.2.1.1 b
  obtain ⟨N0, hN01, hQ, -⟩ := card_rootsField_eq_pow_and_dvd_sub_one D.Om p l b hl hpl z hz
  have hQb : HE.Qb l D b = p ^ N0 := hQ
  have hp2 : 2 ≤ p ^ N0 := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  refine ⟨by rw [hQb]; omega, ?_⟩
  rw [hQb, Nat.Prime.coprime_iff_not_dvd hp]
  intro hd
  have h1 : p ∣ p ^ N0 := dvd_pow_self p (by omega)
  have h2 := Nat.dvd_sub h1 hd
  rw [Nat.sub_sub_self (by omega)] at h2
  exact hp.one_lt.ne' (Nat.dvd_one.1 h2)

end KummerTwistRatio

theorem kummerDatumTwistEvaluation_of (hK : ConstantSubfieldsClosed) (hM1 : ConstantOfTrivialKummerFamily) (hM2 : KummerZeroIffTrivialFamily) : KummerDatumTwistEvaluation := by
  intro p l hp hl hpl ka K _ _ _ _ _ hKf D hR io ch hKo _
  haveI : CharP (HE.Cl K) p := HE.charP_algClosure_of_algebra (ka := ka) p
  haveI : CharP D.Om p := HE.charP_of_evaluation hp hR.1 hR.2.2.1
  have hQ := KummerTwistRatio.hasCoprimeFieldSizes_of_charP p l hp hl hpl D hR
  obtain ⟨k0, k, hk0, hk, hk0c, hk0i, hkc, io', hio'⟩ := hK p l hp hl hpl ka K hKf D hR io ch hKo
  let d : KummerDatumOverConstants p l D io :=
    { k0 := k0, k0_eq := hk0, k := k, k_eq := hk, k0_closed := hk0c, k0_infinite := hk0i,
      k_closed := hkc, io' := io', io'_eq := hio', DD := Additive (KummerCharacterFamilies.FamiliesModLocallyTorsion K p l),
      TorsionFree₂ := fun n d hn h => KummerTwistRatio.DD0_eq_zero_of_nsmul_eq_zero p l n d hn h,
      ka := KummerTwistRatio.primaryPartCharacterHom p l hp hl hpl D hR hKo hQ,
      br := KummerTwistRatio.brH p l hp hl D hQ,
      kernelCondition := fun y => by
        show (QuotientGroup.mk _ : KummerCharacterFamilies.FamiliesModLocallyTorsion K p l) = 1 ↔ _
        rw [KummerTwistRatio.mk_one_iff, hk]
        exact ⟨hM1 p l hp hl hpl ka K hKf D hR _ y.ne_zero,
          KummerTwistRatio.brF_const p l hp hl D hQ y.ne_zero⟩
      kummerMap_const := fun x hx => by
        show (KummerTwistRatio.primaryPartCharacterHom p l hp hl hpl D hR hKo hQ x : KummerCharacterFamilies.FamiliesModLocallyTorsion K p l) = 1
        rw [KummerTwistRatio.primaryPartCharacterHom_eq_mk p l hp hl hpl D hR hKo hQ x (KummerTwistRatio.mOf_mem D hR.2.1.2.2.1 _)]
        exact (KummerTwistRatio.mk_one_iff p l _).2 (KummerTwistRatio.primaryPartCharacterFamily_const_mem p l hp hl hpl D hR hKo hQ
          (KummerTwistRatio.mOf_mem D hR.2.1.2.2.1 _) hx x.ne_zero)
      kummerClass_zero_iff := fun m x hx => by
        show _ ↔ (KummerTwistRatio.primaryPartCharacterHom p l hp hl hpl D hR hKo hQ x : KummerCharacterFamilies.FamiliesModLocallyTorsion K p l) = 1
        rw [KummerTwistRatio.primaryPartCharacterHom_eq_mk p l hp hl hpl D hR hKo hQ x hx, KummerTwistRatio.mk_one_iff]
        exact hM2 p l hp hl hpl ka K hKf D hR io ch hKo m m x hx hx x.ne_zero
      sDD := fun s => KummerTwistRatio.dAct p l s
      kummerMap_equivariant := fun s x => KummerTwistRatio.primaryPartCharacterHom_equivariant p l hp hl hpl D hR hKo hQ s x
      compatibility₄ := fun s y => KummerTwistRatio.brH_equivariant p l hp hl D hQ s y }
  refine ⟨d, fun f => KummerTwistRatio.tw p l hp hl hpl f, fun f => KummerTwistRatio.tw_inj p l hp hl hpl f,
    fun f s x => KummerTwistRatio.tw_act p l hp hl hpl f s x,
    fun a a' c c' ha hc n hfr u => KummerTwistRatio.tw_frob p l hp hl hpl a a' c c' ha hc n hfr u, ?_⟩
  intro m t ht hkt y si si' hy hau hw σ hσ h x y' hx hy'
  exact KummerTwistRatio.link p l hp hl hpl D hR hKo hQ k0 hk0 k io' hio' t hau hw σ hσ h x y' hx hy'

end G
end PadicSections
