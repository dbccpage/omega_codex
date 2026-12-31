import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open scoped TensorProduct
namespace ArtinGaloisProofs.F8A_normal

open IsLocalRing in
theorem local_tensor (A A' T : Type) [CommRing A] [IsLocalRing A] [CommRing A'] [IsLocalRing A']
    [IsDomain A'] [CommRing T] [IsDomain T] [IsLocalRing T] [Algebra A A'] [Algebra A T]
    [Module.Finite A T] [FaithfulSMul A T] [IsLocalHom (algebraMap A A')]
    (hinj : Function.Injective (algebraMap A A'))
    (hres : ∀ t : T, ∃ c : A, t - algebraMap A T c ∈ maximalIdeal T) :
    IsLocalRing (A' ⊗[A] T) := by
  classical
  have : Nontrivial (A' ⊗[A] T) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain A A' T hinj
      (FaithfulSMul.algebraMap_injective A T)
  have : Algebra.IsIntegral A' (A' ⊗[A] T) := Algebra.IsIntegral.of_finite A' _
  have : Algebra.IsIntegral A T := Algebra.IsIntegral.of_finite A T
  let ι : T →ₐ[A] A' ⊗[A] T := Algebra.TensorProduct.includeRight
  have hA' : ∀ M : Ideal (A' ⊗[A] T), M.IsMaximal → M.comap (algebraMap A' _) = maximalIdeal A' :=
    fun M hM => eq_maximalIdeal (CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal M)
  have hAmax : (maximalIdeal A').comap (algebraMap A A') = maximalIdeal A :=
    IsLocalRing.maximalIdeal_comap _
  have hT : ∀ M : Ideal (A' ⊗[A] T), M.IsMaximal → M.comap ι.toRingHom = maximalIdeal T := by
    intro M hM
    have hP : (M.comap ι.toRingHom).IsPrime := Ideal.comap_isPrime _ M
    have hc : (M.comap ι.toRingHom).comap (algebraMap A T) = maximalIdeal A := by
      rw [Ideal.comap_comap]
      have : ι.toRingHom.comp (algebraMap A T) = (algebraMap A' (A' ⊗[A] T)).comp (algebraMap A A') := by
        ext c; simp [ι, Algebra.algebraMap_eq_smul_one]
      rw [this, ← Ideal.comap_comap, hA' M hM, hAmax]
    have : ((M.comap ι.toRingHom).comap (algebraMap A T)).IsMaximal := by
      rw [hc]; exact maximalIdeal.isMaximal A
    exact eq_maximalIdeal (CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (M.comap ι.toRingHom) this)
  have hdec : ∀ x : A' ⊗[A] T, ∃ a : A',
      x - algebraMap A' _ a ∈ Ideal.map ι.toRingHom (maximalIdeal T) := by
    intro x
    induction x using CompatibilityTheory.TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul a t =>
      obtain ⟨c, hc⟩ := hres t
      refine ⟨algebraMap A A' c * a, ?_⟩
      have key : a ⊗ₜ[A] (algebraMap A T c) = (algebraMap A A' c * a) ⊗ₜ[A] (1 : T) := by
        rw [Algebra.algebraMap_eq_smul_one (A := T) c, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
          Algebra.smul_def]
      have : a ⊗ₜ[A] t - algebraMap A' (A' ⊗[A] T) (algebraMap A A' c * a) =
          (algebraMap A' (A' ⊗[A] T) a) * ι (t - algebraMap A T c) := by
        rw [map_sub, mul_sub]
        simp only [ι, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
          Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, key]
      rw [this]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hc)
    | add x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      refine ⟨a + b, ?_⟩
      have := Ideal.add_mem _ ha hb
      convert this using 1
      rw [map_add]; abel
  have hle : ∀ M N : Ideal (A' ⊗[A] T), M.IsMaximal → N.IsMaximal → M ≤ N := by
    intro M N hM hN x hx
    obtain ⟨a, ha⟩ := hdec x
    have hMm : Ideal.map ι.toRingHom (maximalIdeal T) ≤ M :=
      Ideal.map_le_iff_le_comap.mpr (hT M hM).ge
    have hNm : Ideal.map ι.toRingHom (maximalIdeal T) ≤ N :=
      Ideal.map_le_iff_le_comap.mpr (hT N hN).ge
    have haM : algebraMap A' _ a ∈ M := by
      have := M.sub_mem hx (hMm ha); simpa using this
    have haA : a ∈ maximalIdeal A' := by rw [← hA' M hM]; exact haM
    have haN : algebraMap A' _ a ∈ N := by
      rw [← hA' N hN] at haA; exact haA
    have := N.add_mem (hNm ha) haN
    simpa using this
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (A' ⊗[A] T)
  exact IsLocalRing.of_unique_max_ideal ⟨M, hM, fun N hN => le_antisymm (hle N M hN hM) (hle M N hM hN)⟩

end ArtinGaloisProofs.F8A_normal
