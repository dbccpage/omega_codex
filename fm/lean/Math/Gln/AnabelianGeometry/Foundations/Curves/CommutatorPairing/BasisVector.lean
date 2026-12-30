import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CommutatorPairing.DivisorFamilies
import Gln.AnabelianGeometry.Foundations.TraceFormula.PicardTorsion.PullbackDegree

noncomputable section

namespace PadicSections
namespace G
namespace CommutatorPairingBasisVector

open B V K UnramifiedGaloisCover FrobeniusTraceConstantExtension KummerSubcoverDuality

section One
variable {k K F' : Type} [Field k] [Field K] [Field F'] [Algebra k K] [Algebra k F']
  [Algebra K F'] [IsScalarTower k K F'] {n : ℕ} {Om : Type} [Field Om] [Algebra K Om] {ζ : k}
  {kp : (Om ≃ₐ[K] Om) → (Pic0Tors k K n →+ ZMod n)} {j : F' →ₐ[K] Om}
  {rs : (Om ≃ₐ[K] Om) → (F' ≃ₐ[K] F')}

theorem restriction_mul_of_kummerPairingData (hT : KummerPairingData n Om ζ kp F' j rs) (σ σ' : Om ≃ₐ[K] Om) :
    rs (σ * σ') = rs σ * rs σ' := by
  ext x
  apply j.injective
  change j _ = j _
  rw [← hT.2.2.2.2.2.2.2.1, AlgEquiv.mul_apply, AlgEquiv.mul_apply, hT.2.2.2.2.2.2.2.1,
    hT.2.2.2.2.2.2.2.1]

theorem kummerPairing_eq_of_rs_eq (hT : KummerPairingData n Om ζ kp F' j rs) {σ σ' : Om ≃ₐ[K] Om} (h : rs σ = rs σ') :
    kp σ = kp σ' := by
  have h1 : kp (σ'⁻¹ * σ) = 0 := by
    rw [hT.2.2.2.2.1]
    intro x
    rw [AlgEquiv.mul_apply, hT.2.2.2.2.2.2.2.1, h, ← hT.2.2.2.2.2.2.2.1, ← AlgEquiv.mul_apply,
      inv_mul_cancel, AlgEquiv.one_apply]
  have h2 := hT.2.2.1 σ' (σ'⁻¹ * σ)
  rw [h1, add_zero, ← mul_assoc, mul_inv_cancel, one_mul] at h2
  exact h2

end One

theorem rep {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ} (x : Pic0Tors k K n) :
    ∃ (D : DegreeZeroDivisors k K) (f : K), DegreeZeroClass D = (x : PicardZero k K) ∧ f ≠ 0 ∧
      IsDivOf k K f (n • (D : HDiv k K)) := by
  obtain ⟨D, hD⟩ := QuotientAddGroup.mk_surjective (x : PicardZero k K)
  have hx : n • (x : PicardZero k K) = 0 := x.2
  rw [← hD, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
    AddSubgroup.mem_addSubgroupOf] at hx
  obtain ⟨f, hf, hfD⟩ := hx
  refine ⟨D, f, hD, hf, ?_⟩
  simpa using hfD

theorem one_vec (hRoot : RootExistence) (hKummerSubcoverUnramified : KummerSubcoverUnramified) (hEv : CyclicCoverEvaluation) (hFam : PullbackFamilyCommutatorFormula)
    (hTwo : UnramifiedCoverNorm.CyclicCoverNormDivisor) {k K F' : Type} [Field k] [IsAlgClosed k] [Field K] [Field F']
    [Algebra k K] [Algebra k F'] [Algebra K F'] [IsScalarTower k K F'] (hk : IsAlgebraicOverFiniteField k)
    (hK : IsFunField k K) (c : UnramifiedGaloisCover₂ k K F') {l cc : ℕ} (hl : l.Prime) (hc : 1 ≤ cc)
    (hlk : (l : k) ≠ 0) {Om : Type} [Field Om] [Algebra K Om] [IsAlgClosure K Om] {ζ : k}
    {kp : (Om ≃ₐ[K] Om) → (Pic0Tors k K (l ^ cc) →+ ZMod (l ^ cc))} {j : F' →ₐ[K] Om}
    {rs : (Om ≃ₐ[K] Om) → (F' ≃ₐ[K] F')} (hT : KummerPairingData (l ^ cc) Om ζ kp F' j rs)
    (e : PicardZero k K → PicardZero k K → k) (he : IsWeilPairingOfLevel (l ^ cc) e)
    (x x' : Pic0Tors k K (l ^ cc)) (σ₁ : Om ≃ₐ[K] Om) (h1 : kp σ₁ x = 1) :
    ∃ (Mt : HDiv k F') (H : (F' ≃ₐ[K] F') → F'), IsFam Mt H ∧
      (∀ σ σ', omega H (rs σ) (rs σ') =
        algebraMap k F' (ζ ^ (kp σ x' * kp σ' x - kp σ' x' * kp σ x).val)) ∧
      ∀ a : ℕ, e x x' = ζ ^ a → ∃ q : ℤ, ((l ^ cc : ℕ) : ℤ) * HDiv.deg Mt =
        (Module.finrank K F' : ℤ) * (-(a : ℤ) + ((l ^ cc : ℕ) : ℤ) * q) := by
  obtain ⟨D, f, hDx, hf0, hfD⟩ := rep x
  obtain ⟨D', f', hDx', hf0', hfD'⟩ := rep x'
  obtain ⟨y, hy, hyrs⟩ := hRoot k K F' hk hK c l cc hl hc hlk Om ζ kp j rs hT x D f hDx hf0 hfD
  obtain ⟨z, hz, hzrs⟩ :=
    hRoot k K F' hk hK c l cc hl hc hlk Om ζ kp j rs hT x' D' f' hDx' hf0' hfD'
  obtain ⟨hK1, hrk, c1, c', τ, hgen, hτy, hres, hrsτ⟩ :=
    hKummerSubcoverUnramified k K F' hk hK c l cc hl hc hlk Om ζ kp j rs hT x σ₁ h1 f y hf0 hy hyrs
  obtain ⟨M, h, a0, hh0, ha0, hdivh, hnm⟩ :=
    hTwo k K _ hk hK hK1 c1 l cc hl hlk hrk τ hgen (D' : HDiv k K) f' hf0' hfD'
  have hF' : IsFunField k F' := hT.2.2.2.2.2.1
  have hprim : IsPrimitiveRoot ζ (l ^ cc) := hT.1
  have hn1 : 1 ≤ l ^ cc := Nat.one_le_pow _ _ hl.pos
  have hnk : ((l ^ cc : ℕ) : k) ≠ 0 := by rw [Nat.cast_pow]; exact pow_ne_zero _ hlk
  have hy' : IntermediateField.AdjoinSimple.gen K y ^ (l ^ cc) =
      algebraMap K (IntermediateField.adjoin K ({y} : Set F')) f := Subtype.ext (by simpa using hy)
  have hev := hEv k K _ hK hK1 c1 (l ^ cc) ζ hn1 hnk hprim τ hgen hrk D D' f f' _ hf0 hf0' hfD
    hfD' hy' hτy M h a0 hh0 ha0 hdivh hnm e he
  have hsurj := hT.2.2.2.2.2.2.2.2
  let pre : (F' ≃ₐ[K] F') → (Om ≃ₐ[K] Om) := fun ρ => Classical.choose (hsurj ρ)
  have hpre : ∀ ρ, rs (pre ρ) = ρ := fun ρ => Classical.choose_spec (hsurj ρ)
  have hi : ∀ ρ (w : IntermediateField.adjoin K ({y} : Set F')),
      ρ (algebraMap _ F' w) = algebraMap _ F' ((τ ^ (kp (pre ρ) x).val) w) := by
    intro ρ w
    have := hrsτ (pre ρ) w
    rw [hpre] at this
    exact this
  have hzi : ∀ ρ, ρ z = algebraMap k F' ζ ^ (kp (pre ρ) x').val * z := by
    intro ρ
    have := hzrs (pre ρ)
    rw [hpre] at this
    exact this
  obtain ⟨H, hH, hom⟩ := hFam k K _ F' hK hK1 hF' c1 c' c hres (l ^ cc) ζ hn1 hnk hprim τ hgen hrk
    (fun ρ => kp (pre ρ) x) hi (D' : HDiv k K) f' z (fun ρ => kp (pre ρ) x') hf0' hfD' hz hzi M h
    hh0 hdivh
  refine ⟨c'.pull M, H, hH, fun σ σ' => ?_, fun a ha => ?_⟩
  · rw [hom]
    have e1 := kummerPairing_eq_of_rs_eq hT (hpre (rs σ))
    have e2 := kummerPairing_eq_of_rs_eq hT (hpre (rs σ'))
    simp only [e1, e2]
  · have hdeg := CoverDegreePullback.degPull k _ F' hK1 hF' c' M
    have htow := Module.finrank_mul_finrank K (IntermediateField.adjoin K ({y} : Set F')) F'
    rw [hDx, hDx', ha] at hev
    have h0 : ζ ^ (-HDiv.deg M - (a : ℤ)) = 1 := by
      rw [zpow_sub₀ (hprim.ne_zero (by omega)), ← hev, zpow_natCast, div_self]
      exact pow_ne_zero _ (hprim.ne_zero (by omega))
    obtain ⟨q', hq'⟩ := (hprim.zpow_eq_one_iff_dvd _).1 h0
    refine ⟨-q', ?_⟩
    rw [hdeg, ← htow, hrk]
    push_cast
    have : HDiv.deg M = -(a : ℤ) - (l : ℤ) ^ cc * q' := by
      push_cast at hq'
      linarith
    rw [this]
    ring

end CommutatorPairingBasisVector
end G
end PadicSections
