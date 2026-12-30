import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.PicardTorsion.GluingStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusEigenvectors.FrobeniusPeriods
import Gln.AnabelianGeometry.Foundations.Ordinarity.Frobenius.AlgebraicOverPrimeField
import Gln.AnabelianGeometry.Foundations.WildCovers.BasePoints.Uniformizer

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusTraceConstantExtension

open B V UnramifiedGaloisCover

theorem translationDataOfWeilPairingConst_holds : TranslationDataOfWeilPairingConst := by
  intro hPf hC hE' h4a' h4b' h4c' h5'
  have hE := hE' hC
  have h4a := h4a' hC
  have h4b := h4b' hC
  have h4c := h4c' hC
  have h5 := h5' hC
  intro k K _ _ _ _ hK hd Q s hQ hs ho l c hl hc hlk F' _ _ _ _ hU Om _ _ _ ζ kp j rs hT0 e he
    M _ _ eM φ hφ
  letI : Algebra k Om := ((algebraMap K Om).comp (algebraMap k K)).toAlgebra
  haveI : IsScalarTower k K Om := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hTF : IsFrobeniusSemilinearFiniteOrbits Q s := ⟨hQ, hs, ho⟩
  obtain ⟨F, _, _, _, act, eta, xP, cP, ev, P0, P1, g, E, Tl, tl, hSet, hED⟩ :=
    hE k K hK Q s hTF l c hl hc hlk Om
  obtain ⟨T, v, hTadd, hv⟩ :=
    h4a k K hK Q s hTF l c hl hc hlk Om F act eta xP cP ev P0 P1 g E Tl tl hSet hED
  have h4b' := h4b k K hK hd Q s hTF l c hl hc hlk Om F act eta xP cP ev P0 P1 g E Tl tl hSet hED
    F' hU ζ kp j rs hT0 e he M eM φ hφ T v hTadd hv
  have hT0F : ∀ σ, (∀ x : F', σ (j x) = j x) → T σ = 0 := by
    intro σ hσ
    have hk0 : kp σ = 0 := (hT0.2.2.2.2.1 σ).2 hσ
    by_contra hne
    have hfb : IsAlgebraicOverFiniteField k :=
      PadicSections.O.isAlgebraicOverFiniteField_of_pow_eq_self (ringChar k) (ringChar_prime_of_frobenius s hQ hs) (exists_pow_ringChar_pow_eq_self s hQ hs ho)
    have hn1 : 1 ≤ l ^ c := Nat.one_le_pow _ _ hl.pos
    have hnk : ((l ^ c : ℕ) : k) ≠ 0 := by rw [Nat.cast_pow]; exact pow_ne_zero _ hlk
    have hpair' : IsWeilPairingOfLevel (l ^ c) (fun a b => (e b a)⁻¹) := by
      intro D D' f f' a b hf hf' hD hD' hdisj ha hb
      have := he D' D f' f b a hf' hf hD' hD hdisj.symm hb ha
      simp only [this, inv_div]
    obtain ⟨y, hy, hey⟩ := hPf k K (Or.inr hfb) hK (l ^ c) hn1 hnk _ hpair' (T σ : PicardZero k K)
      (T σ).2 (fun h => hne (Subtype.ext h))
    have h1 := h4b' ⟨y, hy⟩ σ
    rw [hk0, AddMonoidHom.zero_apply, ZMod.val_zero, pow_zero] at h1
    exact hey (by simp only [h1, inv_one])
  obtain ⟨b, h, ⟨hb0, hbV⟩, hh0, hhrs, hpow, hinv, hcomm⟩ :=
    h4c k K hK Q s hTF l c hl hc hlk Om F act eta xP cP ev P0 P1 g E Tl tl hSet hED
      F' hU ζ kp j rs hT0 T v hTadd hv hT0F
  obtain ⟨hFF, hinj, -, -, hex, hoff, -⟩ := hC k K hK Q s hTF Om F act eta xP cP hSet
  have hunit : UnitAt2 eta (cP P0) g := by
    constructor
    · obtain ⟨t, ht⟩ := PadicSections.Y.exists_isUnif_of_isFunField₆ hFF eta
      rw [hED.2.2.2.2.2.2.1 eta t ht]
      have h0 : (Finsupp.single xP 1 - Finsupp.single (cP P1) 1 - (l ^ c : ℕ) • E : HDiv Om F) eta = 0 := by
        simp [hED.2.2.2.2.2.2.2.1, hex.symm, (hoff P1).1.symm]
      rw [h0, zpow_zero]
    · obtain ⟨t, ht⟩ := PadicSections.Y.exists_isUnif_of_isFunField₆ hFF (cP P0)
      rw [hED.2.2.2.2.2.2.1 (cP P0) t ht]
      have hne1 : cP P1 ≠ cP P0 := hinj.ne hED.1.symm
      have h0 : (Finsupp.single xP 1 - Finsupp.single (cP P1) 1 - (l ^ c : ℕ) • E : HDiv Om F) (cP P0) = 0 := by
        simp [hED.2.2.2.2.2.2.2.2.1, (hoff P0).2, hne1]
      rw [h0, zpow_zero]
  have hev : ev g ≠ 0 := (hED.2.1 g hunit).1
  refine ⟨P0, P1, hED.1, ev g * b ^ (l ^ c), h, T, mul_ne_zero hev (pow_ne_zero _ hb0), hh0,
    hTadd, hT0F, hhrs, hpow, hinv, hcomm, h4b', ?_⟩
  intro O V hO t ht
  exact h5 k K hK Q s hTF l c hl hc hlk Om F act eta xP cP ev P0 P1 g E Tl tl hSet hED
    F' hU ζ kp j rs hT0 T v hTadd hv hT0F b ⟨hb0, hbV⟩ O V hO t ht

end FrobeniusTraceConstantExtension
end G
end PadicSections
