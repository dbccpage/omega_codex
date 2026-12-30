import Gln.AnabelianGeometry.Foundations.MagnusRankThree.AdaptedNormalWords.SymplecticCoefficients

namespace PadicSections
namespace MagnusRankThree

open MagnusFiltration

section
variable (p : ℕ) [Fact p.Prime] (g : ℕ)

theorem cast_padicIntRepresentative (N : ℕ) (z : ℤ_[p]) :
    ((padicIntRepresentative p N z : ℤ) : ZMod (p ^ N)) = PadicInt.toZModPow N z := by
  have : NeZero (p ^ N) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  rw [padicIntRepresentative, Int.cast_natCast, ZMod.natCast_zmod_val]

omit [Fact p.Prime] in
theorem exists_eq_add_pow_mul_of_zmod_eq (N : ℕ) {m m' : ℤ} (h : (m : ZMod (p ^ N)) = (m' : ZMod (p ^ N))) :
    ∃ t : ℤ, m = m' + (p : ℤ) ^ N * t := by
  have := (ZMod.intCast_eq_intCast_iff_dvd_sub m' m (p ^ N)).mp h.symm
  obtain ⟨t, ht⟩ := this
  exact ⟨t, by push_cast at ht; linarith⟩

noncomputable def ToAdaptedLetters (N : ℕ) (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p])) :
    FreeAlgebra ℤ (SL g) →ₐ[ℤ] FreeAlgebra ℤ (SL g) :=
  FreeAlgebra.lift ℤ fun i => ∑ a, padicIntRepresentative p N (κ (Pi.single i 1) a) • FreeAlgebra.ι ℤ a

theorem sig_iota (N : ℕ) (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p])) (i : SL g) :
    ToAdaptedLetters p g N κ (FreeAlgebra.ι ℤ i) =
      ∑ a, padicIntRepresentative p N (κ (Pi.single i 1) a) • FreeAlgebra.ι ℤ a := by
  simp [ToAdaptedLetters]

theorem back_sig_iota (w n N : ℕ) (hnN : n ≤ N)
    (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p])) (i : SL g) :
    SurfaceWordRing.mk p g w n (s3back p N g κ (ToAdaptedLetters p g N κ (FreeAlgebra.ι ℤ i))) =
      SurfaceWordRing.mk p g w n (FreeAlgebra.ι ℤ i) := by
  rw [sig_iota, map_sum]
  simp_rw [map_zsmul, back_iota, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  have hC : ∀ j : SL g, ∃ t : ℤ, ∑ a, padicIntRepresentative p N (κ (Pi.single i 1) a) *
      padicIntRepresentative p N (κ.symm (Pi.single a 1) j) = (if j = i then 1 else 0) + (p : ℤ) ^ N * t := by
    intro j
    apply exists_eq_add_pow_mul_of_zmod_eq p N
    push_cast
    simp_rw [cast_padicIntRepresentative, ← map_mul, ← map_sum]
    have hl := linearMap_apply_eq_sum_single₂ p g (κ.symm : (SL g → ℤ_[p]) →ₗ[ℤ_[p]] (SL g → ℤ_[p]))
      (κ (Pi.single i 1)) j
    simp only [LinearEquiv.coe_coe] at hl
    rw [← hl, LinearEquiv.symm_apply_apply, Pi.single_apply]
    split_ifs <;> simp
  choose t ht using hC
  simp_rw [ht, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, ite_smul, one_smul,
    zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true, map_add,
    surfaceRing_mk_prime_pow_smul_eq_zero p g w n N hnN, add_zero]

theorem back_sig (w n N : ℕ) (hnN : n ≤ N)
    (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p])) (x : FreeAlgebra ℤ (SL g)) :
    SurfaceWordRing.mk p g w n (s3back p N g κ (ToAdaptedLetters p g N κ x)) = SurfaceWordRing.mk p g w n x := by
  induction x using FreeAlgebra.induction with
  | grade0 r => simp only [AlgHom.commutes]
  | grade1 i => exact back_sig_iota p g w n N hnN κ i
  | mul a b ha hb => simp only [map_mul, ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]

end

end MagnusRankThree
end PadicSections
