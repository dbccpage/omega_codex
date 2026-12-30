import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.CompositumResidueFields.Defs

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE Polynomial

theorem exists_forall_pow_prime_pow_eq_self (p : ℕ) (hp : p.Prime) (k : Type) [Field k] [Finite k] [CharP k p] :
    ∃ dk : ℕ, 1 ≤ dk ∧ ∀ c : k, c ^ (p ^ dk) = c := by
  have : Fintype k := Fintype.ofFinite k
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, hn, hc⟩ := FiniteField.card k p
  refine ⟨n, n.pos, fun c => ?_⟩
  rw [← hc]; exact FiniteField.pow_card c

theorem charP_galoisConstantCompositum (p : ℕ) {K' : Type} [Field K'] (K2 : IntermediateField K' (Cl K'))
    (k : Type) [Field k] [Algebra k K2] (y : K2) (n : ℕ) [CharP k p] :
    CharP (galoisConstantCompositum K2 k y p n) p :=
  charP_of_injective_ringHom (constantsToCompositum K2 k y p n).injective p

theorem compositum_residue_pow_fixed (hB : AdjoinResiduesAtRoots) (hA1 : GaloisClosureBoundedDegree)
    (hA3 : PlaceOverZeroPoleOrRoot) :
    ∀ (p : ℕ) (K' : Type) [Field K'] (K2 : IntermediateField K' (Cl K')) (k : Type) [Field k]
    [Algebra k K2] (y : K2), separatingFunFieldHyp p K2 k y →
    ∀ Q : Polynomial k, Q ≠ 0 → ∃ e : ℕ, 1 ≤ e ∧ ∀ n : ℕ,
    ∀ (k3 : Type) [Field k3] [Algebra k3 (constantExtensionInClosure K2 p n)], Finite k3 →
    B.IsFunField k3 (constantExtensionInClosure K2 p n) → ∀ Fs : Finset k3,
    (∀ b ∈ Fs, Polynomial.eval₂ (constantsEmbedding₂ K2 k)
      ((algebraMap k3 (constantExtensionInClosure K2 p n) b : constantExtensionInClosure K2 p n) : Cl K') Q = 0) →
    letI := closureAlgebra (constantExtensionInClosure K2 p n) k3
    haveI := isScalarTower_closureAlgebra (constantExtensionInClosure K2 p n) k3
    ∀ v ∈ NonUnitPlacesOfTranslates k3 (baseElementInCompositum K2 k y p n) Fs,
    ∀ x ∈ galoisClosureInCompositum K2 k y p n, x ∈ v → v.valuation (x ^ (p ^ e) - x) < 1 := by
  intro p K' _ K2 k _ _ y hb Q hQ
  obtain ⟨hp, hk, hch, hfun, hfd, hy, hsep⟩ := hb
  have : Finite k := hk
  obtain ⟨dk, hdk, hkc⟩ := exists_forall_pow_prime_pow_eq_self p hp k
  obtain ⟨D, hD⟩ := hA1 p K' K2 k y ⟨hp, hk, hch, hfun, hfd, hy, hsep⟩
  set s := dk * Q.natDegree.factorial
  have hs : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (Nat.factorial_ne_zero _))
  refine ⟨s * D.factorial, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega)
    (Nat.factorial_ne_zero _)), fun n k3 _ _ hk3 hF3 Fs hFs => ?_⟩
  letI := closureAlgebra (constantExtensionInClosure K2 p n) k3
  haveI := isScalarTower_closureAlgebra (constantExtensionInClosure K2 p n) k3
  intro v hv x hx hxv
  letI := compositumAlgebra K2 k y p n
  haveI := charP_galoisConstantCompositum p K2 k y n
  have hcase := hA3 p K' K2 k y ⟨hp, hk, hch, hfun, hfd, hy, hsep⟩ Q hQ n k3 hk3 hF3 Fs hFs v hv
  have hK := hB (galoisConstantCompositum K2 k y p n) k p hp v dk hdk hkc Q hQ _ hcase
  obtain ⟨f, hf0, hfD, hfK, hfx⟩ := hD n x hx
  obtain ⟨j, hj1, hjD, hj⟩ := exists_valuation_pow_sub_lt_one_of_root p hp v
    (IntermediateField.adjoin k {baseElementInCompositum K2 k y p n}).toSubfield s D
    (fun z hz hzv => hK z hz hzv) x hxv f hf0 hfD hfK hfx
  rw [valuation_pow_sub_lt_one_iff_residue_pow_eq v x hxv] at hj ⊢
  obtain ⟨c, hc⟩ := Nat.dvd_factorial hj1 hjD
  have := pow_pow_mul_eq_self_of_pow_pow_eq₅ p (IsLocalRing.residue v ⟨x, hxv⟩) (s * j) c hj
  rw [hc, ← mul_assoc]
  exact this

theorem compositumRationalPlaces_of_generatedByRoots (hFL : ResiduePowFixedOfGenerated) (hC : ResidueFieldCardOfPowFixed)
    (hB : AdjoinResiduesAtRoots) (hA1 : GaloisClosureBoundedDegree) (hA3 : PlaceOverZeroPoleOrRoot)
    (hQq : CompositumGeneratedByRoots) : CompositumRationalPlaces := by
  intro p K' _ K2 k _ _ y hb Q hQ
  obtain ⟨e, he, hA⟩ := compositum_residue_pow_fixed hB hA1 hA3 p K' K2 k y hb Q hQ
  refine ⟨e, he, fun n hn k3 _ _ hk3 hF3 Fs hFs => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · exact absurd hF3 (not_isFunField_constantExtension_zero K2 p k3 hk3)
  obtain ⟨N, hN, hcard, hgen, hroots⟩ := hQq p K' K2 k y hb e n he hnpos hn k3 hk3 hF3
  letI := closureAlgebra (constantExtensionInClosure K2 p n) k3
  haveI := isScalarTower_closureAlgebra (constantExtensionInClosure K2 p n) k3
  intro v hv
  have : CharP k p := hb.2.2.1
  haveI := charP_galoisConstantCompositum p K2 k y n
  have hRL := hFL (galoisConstantCompositum K2 k y p n) p hb.1 (galoisClosureInCompositum K2 k y p n) v e N he hN
    hgen hroots (hA n k3 hk3 hF3 Fs hFs v hv)
  have : Finite k3 := hk3
  refine hC (galoisConstantCompositum K2 k y p n) k3 v (fun c => hv.1.2 c) ?_
  rw [hcard]; exact hRL

end KummerReductionSourceData
end G
end PadicSections
