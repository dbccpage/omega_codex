import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.FibreFrobeniusTrace.Defs
import Gln.AnabelianGeometry.Foundations.Curves.AffinePoints.Main
import Gln.AnabelianGeometry.Foundations.Assembly.Correspondences.Part01
import Gln.AnabelianGeometry.Foundations.Algebra.TruncatedWittLifts.Reduction
import Gln.AnabelianGeometry.Foundations.Algebra.TruncatedWittLifts.ReductionCompatibility
import Gln.AnabelianGeometry.Foundations.FormalGeometry.LiftedGaloisAction.Extensionality
import Gln.AnabelianGeometry.Foundations.LocalFields.TeichmullerRing.Extension

noncomputable section

namespace PadicSections
namespace G
namespace FiberPointsHom

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel

theorem fiber_points_hom_holds : PadicSections.G.FibPtsDefs.PtsHom := by
  intro p _ k K _ _ _ _ _ hF y Fs th Fb hMD om hadd q hq κ hκ Q hQ
  obtain ⟨κ', rfl⟩ : ∃ κ', κ = κ' + 1 := ⟨κ - 1, by omega⟩
  have hMD' : IsMonogenicModelData k y Fs th := ⟨hMD.1, hMD.2.1, hMD.2.2.1, Fb, hMD.2.2.2⟩
  let _ := Fintype.ofFinite k
  have hqc : q = Fintype.card k := by rw [hq, Nat.card_eq_fintype_card]
  obtain ⟨n, hn1, rfl⟩ := hQ
  obtain ⟨f, -, hf⟩ := FiniteField.card k p
  have hQp : q ^ n = p ^ ((f : ℕ) * n) := by rw [hqc, hf, pow_mul]
  have hQ1 : 1 ≤ q ^ n := by rw [hQp]; exact Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  obtain ⟨rd, hry, hrt, hrc, hrk, hrr, -⟩ :=
    TruncatedWittReduction.truncatedWitt_reduction_holds p k K hF y Fs th Fb hMD om hadd q hq κ'
  set S := Algebra.adjoin k ({y, (LinearFactorProduct₃ y Fs)⁻¹, th} : Set K) with hS
  obtain ⟨e0, he0⟩ := IntegralPointsResidue.pointsAsAlgebraHoms_holds CorrespondencesPart01.correspondence_holds p k K hF y Fs th hMD' (q ^ n) hQ1
  have hmem : ∀ a, rd a ∈ S := fun a => by
    show rd a ∈ (S : Set K)
    rw [← hrr]; exact ⟨a, rfl⟩
  let rd' : LevelAdjoinRootRing om q (κ' + 1) Fs Fb →+* S := rd.codRestrict S hmem
  have hrd' : ∀ a, (rd' a : K) = rd a := fun _ => rfl
  have hsurj : Function.Surjective rd' := by
    rintro ⟨z, hz⟩
    have hz' : z ∈ Set.range rd := by rw [hrr]; exact hz
    obtain ⟨a, ha⟩ := hz'
    exact ⟨a, Subtype.ext ha⟩
  have hcst : ∀ a : k, rd' (algebraMap (WittLevelRing om q (κ' + 1)) _ (Ideal.Quotient.mk _ (tk om q a))) =
      algebraMap k S a := fun a => Subtype.ext (hrc a)
  let fr : AlgebraicClosure k →+* AlgebraicClosure k := iterateFrobenius (AlgebraicClosure k) p ((f : ℕ) * n)
  have hfr : ∀ z, fr z = z ^ (q ^ n) := fun z => by
    rw [hQp]; rfl
  have hp0 : ((p : ℕ) : AlgebraicClosure k) = 0 := CharP.cast_eq_zero _ p
  have hfix : ∀ χ : LevelAdjoinRootRing om q (κ' + 1) Fs Fb →+* AlgebraicClosure k,
      (∀ a : k, χ (algebraMap (WittLevelRing om q (κ' + 1)) _ (Ideal.Quotient.mk _ (tk om q a))) =
        algebraMap k (AlgebraicClosure k) a) →
      χ (yk om q (κ' + 1) Fs Fb) ^ (q ^ n) = χ (yk om q (κ' + 1) Fs Fb) →
      χ (levelAdjoinedRoot om q (κ' + 1) Fs Fb) ^ (q ^ n) = χ (levelAdjoinedRoot om q (κ' + 1) Fs Fb) →
      ∀ a, χ a ^ (q ^ n) = χ a := by
    intro χ h1 h2 h3
    have hW := TeichmullerRingExtensionProof.teichmullerRingExtension_holds p k om q (κ' + 1) hq (AlgebraicClosure k) hp0
      (χ.comp (algebraMap _ _)) (fr.comp (χ.comp (algebraMap _ _))) (fun a => by
        simp only [RingHom.comp_apply]
        rw [h1, hfr, ← map_pow]
        congr 1
        rw [hqc]; exact (FiniteField.pow_card_pow n a).symm)
    have hA := LiftedRingHomExtProof.akext_holds p k om q (κ' + 1) Fs Fb (AlgebraicClosure k) χ (fr.comp χ)
      (fun c => RingHom.congr_fun hW c) (by rw [RingHom.comp_apply, hfr, h2])
      (by rw [RingHom.comp_apply, hfr, h3])
    intro a
    rw [← hfr]
    exact (RingHom.congr_fun hA a).symm
  let Fw : {φ : S →ₐ[k] AlgebraicClosure k // ∀ z, φ z ^ (q ^ n) = φ z} →
      {χ : LevelAdjoinRootRing om q (κ' + 1) Fs Fb →+* AlgebraicClosure k //
        (∀ a : k, χ (algebraMap (WittLevelRing om q (κ' + 1)) _ (Ideal.Quotient.mk _ (tk om q a))) =
          algebraMap k (AlgebraicClosure k) a) ∧
        χ (yk om q (κ' + 1) Fs Fb) ^ (q ^ n) = χ (yk om q (κ' + 1) Fs Fb) ∧
        χ (levelAdjoinedRoot om q (κ' + 1) Fs Fb) ^ (q ^ n) = χ (levelAdjoinedRoot om q (κ' + 1) Fs Fb)} :=
    fun φ => ⟨φ.1.toRingHom.comp rd', fun a => by
        show φ.1 (rd' _) = _
        rw [hcst]; exact φ.1.commutes a, φ.2 _, φ.2 _⟩
  have inj : Function.Injective Fw := by
    intro φ₁ φ₂ h
    have h' := congrArg Subtype.val h
    apply Subtype.ext
    apply AlgHom.ext
    intro z
    obtain ⟨a, rfl⟩ := hsurj z
    exact RingHom.congr_fun h' a
  have surj : Function.Surjective Fw := by
    rintro ⟨χ, h1, h2, h3⟩
    have hker : RingHom.ker rd' ≤ RingHom.ker χ := by
      intro a ha
      have ha' : rd a = 0 := by
        exact congrArg Subtype.val (RingHom.mem_ker.mp ha)
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ((hrk a).mp ha')
      rw [RingHom.mem_ker, map_mul, map_natCast, hp0, mul_zero]
    let ψ : S →+* AlgebraicClosure k := (Ideal.Quotient.lift (RingHom.ker rd') χ (fun a ha => hker ha)).comp
      (RingHom.quotientKerEquivOfSurjective hsurj).symm.toRingHom
    have hψ : ∀ a, ψ (rd' a) = χ a := by
      intro a
      have : (RingHom.quotientKerEquivOfSurjective hsurj).symm (rd' a) =
          Ideal.Quotient.mk _ a := by
        rw [RingEquiv.symm_apply_eq]; rfl
      show Ideal.Quotient.lift (RingHom.ker rd') χ (fun a ha => hker ha)
        ((RingHom.quotientKerEquivOfSurjective hsurj).symm (rd' a)) = _
      rw [this]
      exact Ideal.Quotient.lift_mk _ _ _
    let φ : S →ₐ[k] AlgebraicClosure k :=
      { ψ with
        commutes' := fun c => by
          show ψ (algebraMap k S c) = _
          rw [← hcst, hψ, h1] }
    refine ⟨⟨φ, fun z => ?_⟩, ?_⟩
    · obtain ⟨a, rfl⟩ := hsurj z
      show ψ (rd' a) ^ (q ^ n) = ψ (rd' a)
      rw [hψ]; exact hfix χ h1 h2 h3 a
    · apply Subtype.ext
      exact RingHom.ext hψ
  refine ⟨e0.trans (Equiv.ofBijective Fw ⟨inj, surj⟩), fun x P => ?_⟩
  have hrP : rd' (hk om q (κ' + 1) Fs Fb P) =
      ⟨MvPolynomial.aeval ![y, (LinearFactorProduct₃ y Fs)⁻¹, th] P, (LiftedPolynomialReduction.reductionOfLiftedPolynomial_holds p k K om q (κ' + 1) Fs Fb y th
        rd hry hrt hrc P) ▸ hmem _⟩ :=
    Subtype.ext (LiftedPolynomialReduction.reductionOfLiftedPolynomial_holds p k K om q (κ' + 1) Fs Fb y th rd hry hrt hrc P)
  show _ = (e0 x).1 (rd' (hk om q (κ' + 1) Fs Fb P))
  rw [hrP, he0]

end FiberPointsHom
end G
end PadicSections
