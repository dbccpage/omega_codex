import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CommutatorPairing.BasisVector

noncomputable section

namespace PadicSections
namespace G
namespace CommutatorPairingComparison

open B V K UnramifiedGaloisCover FrobeniusTraceConstantExtension KummerSubcoverDuality

theorem zeta_val_add {k : Type} [Field k] {n : ℕ} [NeZero n] {ζ : k} (hz : IsPrimitiveRoot ζ n)
    (a b : ZMod n) : ζ ^ (a + b).val = ζ ^ a.val * ζ ^ b.val := by
  rw [ZMod.val_add, ← pow_add]
  conv_rhs => rw [← Nat.mod_add_div (a.val + b.val) n]
  rw [pow_add, pow_mul, hz.pow_eq_one, one_pow, mul_one]

theorem zeta_val_sum {k : Type} [Field k] {n : ℕ} [NeZero n] {ζ : k} (hz : IsPrimitiveRoot ζ n)
    {ι : Type} (s : Finset ι) (a : ι → ZMod n) :
    ∏ i ∈ s, ζ ^ (a i).val = ζ ^ (∑ i ∈ s, a i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, zeta_val_add hz]

section One
variable {k K F' : Type} [Field k] [Field K] [Field F'] [Algebra k K] [Algebra k F']
  [Algebra K F'] [IsScalarTower k K F'] {n : ℕ} {Om : Type} [Field Om] [Algebra K Om] {ζ : k}
  {kp : (Om ≃ₐ[K] Om) → (Pic0Tors k K n →+ ZMod n)} {j : F' →ₐ[K] Om}
  {rs : (Om ≃ₐ[K] Om) → (F' ≃ₐ[K] F')}

theorem rs_eq_of_kummerPairing_eq (hT : KummerPairingData n Om ζ kp F' j rs) {σ σ' : Om ≃ₐ[K] Om} (h : kp σ = kp σ') :
    rs σ = rs σ' := by
  have h1 : kp (σ'⁻¹ * σ) = 0 := by
    have h2 := hT.2.2.1 σ' (σ'⁻¹ * σ)
    rw [← mul_assoc, mul_inv_cancel, one_mul, h] at h2
    exact (add_eq_left.1 h2.symm)
  have h3 := (hT.2.2.2.2.1 _).1 h1
  have h4 : rs (σ'⁻¹ * σ) = 1 := by
    ext x
    apply j.injective
    change j _ = j x
    rw [← hT.2.2.2.2.2.2.2.1, h3 x]
  calc rs σ = rs (σ' * (σ'⁻¹ * σ)) := by rw [← mul_assoc, mul_inv_cancel, one_mul]
    _ = rs σ' * rs (σ'⁻¹ * σ) := CommutatorPairingBasisVector.restriction_mul_of_kummerPairingData hT _ _
    _ = rs σ' := by rw [h4, mul_one]

theorem algEquiv_mul_comm_of_T0Dat (hT : KummerPairingData n Om ζ kp F' j rs) (ρ ρ' : F' ≃ₐ[K] F') : ρ * ρ' = ρ' * ρ := by
  obtain ⟨σ, rfl⟩ := hT.2.2.2.2.2.2.2.2 ρ
  obtain ⟨σ', rfl⟩ := hT.2.2.2.2.2.2.2.2 ρ'
  rw [← CommutatorPairingBasisVector.restriction_mul_of_kummerPairingData hT, ← CommutatorPairingBasisVector.restriction_mul_of_kummerPairingData hT]
  apply rs_eq_of_kummerPairing_eq hT
  rw [hT.2.2.1, hT.2.2.1, add_comm]

end One

theorem t3_of (hRoot : RootExistence) (hKummerSubcoverUnramified : KummerSubcoverUnramified) (hEv : CyclicCoverEvaluation) (hFam : PullbackFamilyCommutatorFormula)
    (hDual : PicTorsionDualBasis) (hTr : TraceInDualBases) (hT1 : FirstAuxiliaryTheorem) (hTwo : UnramifiedCoverNorm.CyclicCoverNormDivisor) : WeilPairingTraceIdentity := by
  intro k K F' _ _ _ _ _ _ _ _ hk hK c l cc hl hc hlk Om _ _ _ ζ kp j rs hT e he M _ _ eM φ T
    hTadd hTe M' h hfam hom
  have hn1 : 1 ≤ l ^ cc := Nat.one_le_pow _ _ hl.pos
  have : NeZero (l ^ cc) := ⟨by omega⟩
  have hprim : IsPrimitiveRoot ζ (l ^ cc) := hT.1
  have hF' : IsFunField k F' := hT.2.2.2.2.2.1
  obtain ⟨b, D, σ, hdual, hexp, -, hTexp⟩ :=
    hDual k K F' hk hK c l cc hl hc hlk Om ζ kp j rs hT
  have h1 : ∀ i, kp (σ i) (D i) = 1 := fun i => by rw [hdual]; simp
  choose Mt H hH homH hdeg using fun i =>
    CommutatorPairingBasisVector.one_vec hRoot hKummerSubcoverUnramified hEv hFam hTwo hk hK c hl hc hlk hT e he (D i) (T (rs (σ i)))
      (σ i) (h1 i)
  obtain ⟨hfs, homs⟩ := DivisorFamilyProducts.fam_sum Finset.univ Mt H (fun i _ => hH i)
  have hsum : ∀ ρ ρ' : Om ≃ₐ[K] Om,
      ∑ i, (kp ρ (T (rs (σ i))) * kp ρ' (D i) - kp ρ' (T (rs (σ i))) * kp ρ (D i)) =
        kp ρ (T (rs ρ')) - kp ρ' (T (rs ρ)) := by
    intro ρ ρ'
    rw [hTexp _ T hTadd ρ', hTexp _ T hTadd ρ, map_sum, map_sum, Finset.sum_sub_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;>
      rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]
  have hωs : ∀ ρ ρ' : Om ≃ₐ[K] Om, omega (∏ i, H i) (rs ρ) (rs ρ') = omega h (rs ρ) (rs ρ') := by
    intro ρ ρ'
    rw [homs, hom]
    simp only [homH]
    rw [← map_prod, zeta_val_sum hprim, hsum]
  have hω0 : ∀ ρ ρ', omega (∏ i, H i) ρ ρ' ≠ 0 := by
    intro ρ ρ'
    obtain ⟨s, rfl⟩ := hT.2.2.2.2.2.2.2.2 ρ
    obtain ⟨s', rfl⟩ := hT.2.2.2.2.2.2.2.2 ρ'
    rw [homs]
    simp only [homH]
    exact Finset.prod_ne_zero_iff.2 fun i _ =>
      (map_ne_zero _).2 (pow_ne_zero _ (hprim.ne_zero (by omega)))
  have hfam2 := DivisorFamilyProducts.fam_mul hfam (DivisorFamilyProducts.fam_inv hfs)
  have hω1 : ∀ ρ ρ', omega (h * (∏ i, H i)⁻¹) ρ ρ' = 1 := by
    intro ρ ρ'
    obtain ⟨s, rfl⟩ := hT.2.2.2.2.2.2.2.2 ρ
    obtain ⟨s', rfl⟩ := hT.2.2.2.2.2.2.2.2 ρ'
    rw [DivisorFamilyProducts.omega_mul, DivisorFamilyProducts.omega_inv, ← hωs, mul_inv_cancel₀ (hω0 _ _)]
  obtain ⟨-, hdvd⟩ := hT1 k K F' hK hF' c (algEquiv_mul_comm_of_T0Dat hT) _ _ hfam2 (Or.inl hω1)
  have hdegs : ∀ i, ∃ q : ℤ, ((l ^ cc : ℕ) : ℤ) * HDiv.deg (Mt i) =
      (Module.finrank K F' : ℤ) *
        (-((kp (σ i) (eM (φ (eM.symm (D i))))).val : ℤ) + ((l ^ cc : ℕ) : ℤ) * q) :=
    fun i => hdeg i _ (hTe (D i) (σ i))
  choose q hq using hdegs
  have htr := hTr (l ^ cc) hn1 (Pic0Tors k K (l ^ cc)) b D (fun i => kp (σ i)) hdual hexp M eM φ
  obtain ⟨r, hr⟩ := hdvd
  have hdM : HDiv.deg (M' + -∑ i, Mt i) = HDiv.deg M' - ∑ i, HDiv.deg (Mt i) := by
    change degHom k F' _ = degHom k F' M' - ∑ i, degHom k F' (Mt i)
    rw [map_add, map_neg, map_sum, ← sub_eq_add_neg]
  set t : Fin b → ℕ := fun i => (kp (σ i) (eM (φ (eM.symm (D i))))).val with ht
  have htrv : ((LinearMap.trace (ZMod (l ^ cc)) M φ).val : ℤ) =
      (∑ i, (t i : ℤ)) % ((l ^ cc : ℕ) : ℤ) := by
    rw [htr]
    have : (∑ i, kp (σ i) (eM (φ (eM.symm (D i))))) = ((∑ i, t i : ℕ) : ZMod (l ^ cc)) := by
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ => (ZMod.natCast_zmod_val _).symm
    rw [this, ZMod.val_natCast]
    push_cast
    rfl
  rw [Int.modEq_zero_iff_dvd, htrv]
  set nn : ℤ := ((l ^ cc : ℕ) : ℤ) with hnn
  set NN : ℤ := (Module.finrank K F' : ℤ) with hNN
  have hM' : HDiv.deg M' = ∑ i, HDiv.deg (Mt i) + NN * r := by
    have := hdM.symm.trans hr
    linarith
  have hsumq : nn * ∑ i, HDiv.deg (Mt i) = NN * (-(∑ i, (t i : ℤ)) + nn * ∑ i, q i) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ => hq i, ← Finset.mul_sum]
    simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, ht]
  refine ⟨∑ i, q i + r - (∑ i, (t i : ℤ)) / nn, ?_⟩
  rw [hM', mul_add, hsumq]
  have hmod := Int.emod_def (∑ i, (t i : ℤ)) nn
  rw [hmod]
  ring

end CommutatorPairingComparison
end G
end PadicSections
