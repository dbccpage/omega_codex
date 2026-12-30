import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WildCyclicCovers.KummerCovers.Irreducibility

namespace AbsoluteGrothendieck.WildCyclicCovers.Cy
open Polynomial

theorem exists_powerBasis_kummer {F L : Type} [Field F] [Field L] [Algebra F L] {y : L} {f : F} {N : ℕ} (hN : N ≠ 0)
    (hirr : Irreducible (X ^ N - C f : F[X])) (hy : y ^ N = algebraMap F L f)
    (hgen : IntermediateField.adjoin F {y} = ⊤) :
    ∃ pb : PowerBasis F L, pb.gen = y ∧ pb.dim = N ∧ minpoly F y = X ^ N - C f := by
  have hmon : (X ^ N - C f : F[X]).Monic := monic_X_pow_sub_C f hN
  have hroot : aeval y (X ^ N - C f : F[X]) = 0 := by simp [hy]
  have hint : IsIntegral F y := ⟨_, hmon, by rwa [← aeval_def]⟩
  have hmin : X ^ N - C f = minpoly F y := minpoly.eq_of_irreducible_of_monic hirr hroot hmon
  let e : IntermediateField.adjoin F {y} ≃ₐ[F] L :=
    (IntermediateField.equivOfEq hgen).trans IntermediateField.topEquiv
  refine ⟨(IntermediateField.adjoin.powerBasis hint).map e, ?_, ?_, hmin.symm⟩
  · simp only [PowerBasis.map_gen, IntermediateField.adjoin.powerBasis_gen]
    rfl
  · rw [PowerBasis.map_dim, IntermediateField.adjoin.powerBasis_dim, ← hmin, natDegree_X_pow_sub_C]

theorem exists_basis_pow_of_kummer_generator {F L : Type} [Field F] [Field L] [Algebra F L] {y : L} {f : F} {N : ℕ} (hN : N ≠ 0)
    (hirr : Irreducible (X ^ N - C f : F[X])) (hy : y ^ N = algebraMap F L f)
    (hgen : IntermediateField.adjoin F {y} = ⊤) :
    ∃ b : Module.Basis (Fin N) F L, ∀ n : Fin N, b n = y ^ (n : ℕ) := by
  obtain ⟨pb, h1, h2, -⟩ := exists_powerBasis_kummer hN hirr hy hgen
  subst h2
  exact ⟨pb.basis, fun n => by rw [pb.basis_eq_pow, h1]⟩

theorem exists_ringHom_extend_of_pow_eq {F L M : Type} [Field F] [Field L] [Field M] [Algebra F L] {y : L} {f : F} {N : ℕ} (hN : N ≠ 0)
    (hirr : Irreducible (X ^ N - C f : F[X])) (hy : y ^ N = algebraMap F L f)
    (hgen : IntermediateField.adjoin F {y} = ⊤) (φ : F →+* M) (w : M) (hw : w ^ N = φ f) :
    ∃ ψ : L →+* M, (∀ a : F, ψ (algebraMap F L a) = φ a) ∧ ψ y = w := by
  obtain ⟨pb, h1, -, h3⟩ := exists_powerBasis_kummer hN hirr hy hgen
  let _ : Algebra F M := φ.toAlgebra
  have h2 : aeval w (minpoly F pb.gen) = 0 := by
    rw [h1, h3, map_sub, map_pow, aeval_X, aeval_C, hw]
    exact sub_self _
  refine ⟨(pb.lift w h2).toRingHom, fun a => (pb.lift w h2).commutes a, ?_⟩
  rw [← h1]
  exact pb.lift_gen w h2

theorem eigenvector_mem_of_sum_mem_invariant {K L ι : Type} [Field K] [AddCommGroup L] [Module K L] (T : L → L) (W : Submodule K L)
    (hW : ∀ z ∈ W, T z ∈ W) (hadd : ∀ a b : L, T (a + b) = T a + T b) (h0 : T 0 = 0)
    (hsm : ∀ (c : K) (a : L), T (c • a) = c • T a) (μ : ι → K) (hμ : Function.Injective μ) (s : Finset ι) :
    ∀ v : ι → L, (∀ n : ι, T (v n) = μ n • v n) → ∑ n ∈ s, v n ∈ W → ∀ n ∈ s, v n ∈ W := by
  classical
  let T' : L →+ L := ⟨⟨T, h0⟩, hadd⟩
  induction s using Finset.induction_on with
  | empty => intro v _ _ n hn; simp at hn
  | insert a s ha ih =>
    intro v hv hs
    have h1 : ∑ n ∈ s, (μ n - μ a) • v n ∈ W := by
      have h2 := W.sub_mem (hW _ hs) (W.smul_mem (μ a) hs)
      have h3 : T (∑ n ∈ insert a s, v n) = ∑ n ∈ insert a s, μ n • v n := by
        rw [show T (∑ n ∈ insert a s, v n) = ∑ n ∈ insert a s, T (v n) from map_sum T' _ _]
        exact Finset.sum_congr rfl fun n _ => hv n
      rw [h3, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.sum_insert ha, sub_self, zero_add] at h2
      simpa only [sub_smul] using h2
    have h4 := ih (fun n => (μ n - μ a) • v n) (fun n => by rw [hsm, hv, smul_comm]) h1
    have h5 : ∀ n ∈ s, v n ∈ W := fun n hn =>
      (W.smul_mem_iff (sub_ne_zero.2 fun e => ha (by rwa [hμ e] at hn))).1 (h4 n hn)
    intro n hn
    rcases Finset.mem_insert.1 hn with rfl | hn
    · rw [Finset.sum_insert ha] at hs
      simpa using W.sub_mem hs (W.sum_mem h5)
    · exact h5 n hn

theorem irreducible_X_pow_sub_C_of_pow_eq_imp_dvd {F : Type} [Field F] {f : F} {N : ℕ} (hN : N ≠ 0)
    (h : ∀ (b : F) (d : ℕ), b ^ N = f ^ d → N ∣ d) : Irreducible (X ^ N - C f : F[X]) := by
  have hmon : (X ^ N - C f : F[X]).Monic := monic_X_pow_sub_C f hN
  have hd : (X ^ N - C f : F[X]).natDegree = N := natDegree_X_pow_sub_C
  obtain ⟨g, hg, hi, hdvd⟩ := exists_monic_irreducible_factor (X ^ N - C f : F[X]) fun hu => by
    have := natDegree_eq_zero_of_isUnit hu
    omega
  have h1 := h _ _ (coeff_zero_pow_eq_of_dvd_X_pow_sub_C g f N hg hdvd)
  rw [eq_of_monic_of_dvd_of_natDegree_le hg hmon hdvd (by rw [hd]; exact Nat.le_of_dvd hi.natDegree_pos h1)]
  exact hi

end AbsoluteGrothendieck.WildCyclicCovers.Cy
