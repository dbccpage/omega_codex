import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.RamifiedWittVectors.Digits
import Gln.AnabelianGeometry.Foundations.Algebra.RamifiedWittVectors.Reduction

namespace PadicSections.G.RamifiedWittVectors.WittTeichmullerReduction

noncomputable section

open TensorProduct Polynomial

variable (p : ℕ) [Fact p.Prime] (E : Polynomial ℤ) (k : Type) [CommRing k] [CharP k p]
  [PerfectRing k p]

theorem pw_dvd_natCast_prime (hE : Eis p E) : pw p E k ∣ (p : RamifiedWittVector p E k) := by
  obtain ⟨v, hv⟩ := unit_exists p E k hE
  obtain ⟨n, hn⟩ : ∃ n, E.natDegree = n + 1 := ⟨E.natDegree - 1, by have := hE.2.1; omega⟩
  have : (p : RamifiedWittVector p E k) = pw p E k ^ E.natDegree * ↑v⁻¹ := by
    rw [hv, mul_assoc, Units.mul_inv, mul_one]
  refine ⟨pw p E k ^ n * ↑v⁻¹, ?_⟩
  rw [this, hn, pow_succ]
  ring

theorem dvd_of_cc (hE : Eis p E) (w : WittVector p k) (hw : WittVector.constantCoeff w = 0) :
    pw p E k ∣ Algebra.TensorProduct.includeLeftRingHom (R := ℤ) (B := AdjoinRoot E) w := by
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1
    ((WittVector.mem_span_p_iff_coeff_zero_eq_zero w).2 hw)
  rw [hy, map_mul, map_natCast]
  exact dvd_mul_of_dvd_left (pw_dvd_natCast_prime p E k hE) _

theorem inc_cong (hE : Eis p E) (w : WittVector p k) :
    pw p E k ∣ Algebra.TensorProduct.includeLeftRingHom (R := ℤ) (B := AdjoinRoot E) w -
      tc p E (w.coeff 0) := by
  rw [teichmuller_eq_includeLeft, ← map_sub]
  apply dvd_of_cc p E k hE
  rw [map_sub, WittVector.constantCoeff_apply, WittVector.constantCoeff_apply,
    WittVector.teichmuller_coeff_zero, sub_self]

theorem uniformizer_dvd_teichmuller_add_sub (hE : Eis p E) (a b : k) :
    pw p E k ∣ tc p E (a + b) - tc p E a - tc p E b := by
  rw [teichmuller_eq_includeLeft, teichmuller_eq_includeLeft, teichmuller_eq_includeLeft, ← map_sub, ← map_sub]
  apply dvd_of_cc p E k hE
  rw [map_sub, map_sub, WittVector.constantCoeff_apply, WittVector.constantCoeff_apply,
    WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero,
    WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero]
  ring

theorem exists_uniformizer_dvd_sub_teichmuller (hE : Eis p E) (x : RamifiedWittVector p E k) : ∃ a, pw p E k ∣ x - tc p E a := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨(0 : WittVector p k).coeff 0, by simpa using inc_cong p E k hE 0⟩
  | tmul w r =>
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective r
    obtain ⟨q, hq⟩ := X_dvd_sub_C (p := f)
    have e1 : (w ⊗ₜ[ℤ] AdjoinRoot.mk E f : RamifiedWittVector p E k) =
        Algebra.TensorProduct.includeLeftRingHom (R := ℤ) (B := AdjoinRoot E) w *
          aeval (pw p E k) f := by
      rw [aeval_uniformizer, Algebra.TensorProduct.includeLeftRingHom_apply,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    have e2 : aeval (pw p E k) f = (f.coeff 0 : RamifiedWittVector p E k) + pw p E k * aeval (pw p E k) q := by
      have := congrArg (aeval (pw p E k)) hq
      have hC : aeval (pw p E k) (C (f.coeff 0)) = (f.coeff 0 : RamifiedWittVector p E k) := by
        rw [aeval_C]; exact eq_intCast _ _
      simp only [map_sub, map_mul, aeval_X, hC] at this
      rw [← this]; ring
    refine ⟨(w * (f.coeff 0 : WittVector p k)).coeff 0, ?_⟩
    have h3 := inc_cong p E k hE (w * (f.coeff 0 : WittVector p k))
    have e3 : (w ⊗ₜ[ℤ] AdjoinRoot.mk E f : RamifiedWittVector p E k) - tc p E ((w * (f.coeff 0 : WittVector p k)).coeff 0)
        = (Algebra.TensorProduct.includeLeftRingHom (R := ℤ) (B := AdjoinRoot E)
            (w * (f.coeff 0 : WittVector p k)) - tc p E ((w * (f.coeff 0 : WittVector p k)).coeff 0))
          + pw p E k * (Algebra.TensorProduct.includeLeftRingHom (R := ℤ) (B := AdjoinRoot E) w *
            aeval (pw p E k) q) := by
      rw [e1, e2, map_mul, map_intCast]; ring
    rw [e3]
    exact dvd_add h3 (dvd_mul_right _ _)
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨a + b, ?_⟩
    have := dvd_sub (dvd_add ha hb) (uniformizer_dvd_teichmuller_add_sub p E k hE a b)
    convert this using 1
    ring

theorem main (hE : Eis p E) : (∀ x, pw p E k * x = 0 → x = 0) ∧
    IsAdicComplete (Ideal.span {pw p E k}) (RamifiedWittVector p E k) ∧
    (∀ x, ∃! a : k, pw p E k ∣ x - tc p E a) ∧
    (∀ a b : k, pw p E k ∣ tc p E (a + b) - tc p E a - tc p E b) ∧
    ∃ u : (RamifiedWittVector p E k)ˣ, (p : RamifiedWittVector p E k) = u * pw p E k ^ E.natDegree := by
  obtain ⟨v, hv⟩ := unit_exists p E k hE
  obtain ⟨n, hn⟩ : ∃ n, E.natDegree = n + 1 := ⟨E.natDegree - 1, by have := hE.2.1; omega⟩
  refine ⟨fun x hx => ?_, isAdicComplete_of_pow_eq_mul_unit _ _ E.natDegree hE.2.1 v hv (pcomp p E k hE.1),
    fun x => ?_, uniformizer_dvd_teichmuller_add_sub p E k hE, ⟨v⁻¹, ?_⟩⟩
  · have h1 : (p : RamifiedWittVector p E k) * (↑v * x) = 0 := by
      rw [← mul_assoc, ← hv, hn, pow_succ, mul_assoc, hx, mul_zero]
    have h2 := ptf p E k hE.1 _ h1
    have h3 := congrArg (fun z => (↑v⁻¹ : RamifiedWittVector p E k) * z) h2
    simpa [← mul_assoc] using h3
  · obtain ⟨a, ha⟩ := exists_uniformizer_dvd_sub_teichmuller p E k hE x
    refine ⟨a, ha, fun b hb => ?_⟩
    obtain ⟨c, hc⟩ := dvd_sub ha hb
    have e : x - tc p E a - (x - tc p E b) = tc p E b - tc p E a := by ring
    rw [e] at hc
    have := congrArg (red p E k hE) hc
    rw [map_sub, reduction_teichmuller, reduction_teichmuller, map_mul, reduction_uniformizer, zero_mul] at this
    exact sub_eq_zero.1 this
  · rw [hv, mul_comm (p : RamifiedWittVector p E k), ← mul_assoc, Units.inv_mul, one_mul]

end

end PadicSections.G.RamifiedWittVectors.WittTeichmullerReduction

namespace PadicSections.G.RamifiedWittVectors

theorem W1_holds : W1 := by
  intro p _ E k _ _ _ hE
  exact WittTeichmullerReduction.main p E k hE

end PadicSections.G.RamifiedWittVectors
