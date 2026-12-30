import Mathlib

namespace AbsoluteGrothendieck.FrobeniusInertiaGalois
open NumberField
open scoped Pointwise

variable {K : Type} [Field K] [NumberField K]

theorem mem_differentIdeal_iff_trace (x : 𝓞 K) : x ∈ differentIdeal ℤ (𝓞 K) ↔
    ∀ y : K, (∀ z : 𝓞 K, ∃ m : ℤ, (m : ℚ) = Algebra.trace ℚ K (y * z)) →
      ∃ w : 𝓞 K, (w : K) = x * y := by
  have h := coeSubmodule_differentIdeal ℤ ℚ (L := K) (𝓞 K)
  have h1 : x ∈ differentIdeal ℤ (𝓞 K) ↔
      (x : K) ∈ IsLocalization.coeSubmodule K (differentIdeal ℤ (𝓞 K)) := by
    rw [IsLocalization.mem_coeSubmodule]
    constructor
    · intro hx; exact ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, e⟩
      have : y = x := RingOfIntegers.ext e
      exact this ▸ hy
  rw [h1, h, Submodule.mem_div_iff_forall_mul_mem]
  refine forall_congr' fun y => imp_congr ?_ ?_
  · rw [Submodule.mem_traceDual]
    constructor
    · intro H z
      obtain ⟨m, hm⟩ := H z (Submodule.mem_one.mpr ⟨z, rfl⟩)
      exact ⟨m, by simpa using hm⟩
    · intro H a ha
      obtain ⟨z, rfl⟩ := Submodule.mem_one.mp ha
      obtain ⟨m, hm⟩ := H z
      exact ⟨m, by simpa using hm⟩
  · exact Submodule.mem_one

theorem coe_algEquiv_smul_ringOfIntegers (σ : K ≃ₐ[ℚ] K) (x : 𝓞 K) : ((σ • x : 𝓞 K) : K) = σ x := rfl

theorem smul_mem_diff (σ : K ≃ₐ[ℚ] K) (x : 𝓞 K) (hx : x ∈ differentIdeal ℤ (𝓞 K)) :
    σ • x ∈ differentIdeal ℤ (𝓞 K) := by
  rw [mem_differentIdeal_iff_trace] at hx ⊢
  intro y hy
  obtain ⟨w, hw⟩ := hx (σ.symm y) (fun z => by
    obtain ⟨m, hm⟩ := hy (σ • z)
    refine ⟨m, ?_⟩
    rw [hm, coe_algEquiv_smul_ringOfIntegers, ← Algebra.trace_eq_of_algEquiv σ (σ.symm y * z)]
    simp)
  refine ⟨σ • w, ?_⟩
  rw [coe_algEquiv_smul_ringOfIntegers, coe_algEquiv_smul_ringOfIntegers, hw]
  simp

theorem smul_ideal_eq_of_forall_smul_mem (I : Ideal (𝓞 K))
    (h : ∀ (σ : K ≃ₐ[ℚ] K) (x : 𝓞 K), x ∈ I → σ • x ∈ I) (σ : K ≃ₐ[ℚ] K) : σ • I = I := by
  ext x
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  refine ⟨fun H => ?_, h _ _⟩
  simpa using h σ _ H

theorem smul_diff (σ : K ≃ₐ[ℚ] K) : σ • differentIdeal ℤ (𝓞 K) = differentIdeal ℤ (𝓞 K) :=
  smul_ideal_eq_of_forall_smul_mem _ smul_mem_diff σ

theorem smul_span_natCast_ringOfIntegers (m : ℕ) (σ : K ≃ₐ[ℚ] K) :
    σ • Ideal.span {(m : 𝓞 K)} = Ideal.span {(m : 𝓞 K)} := by
  refine smul_ideal_eq_of_forall_smul_mem _ (fun τ x hx => ?_) σ
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  refine Ideal.mem_span_singleton'.mpr ⟨τ • a, ?_⟩
  rw [smul_mul']
  congr 1
  exact (map_natCast (MulSemiringAction.toRingHom _ (𝓞 K) τ) m).symm

theorem emult_smul (σ : K ≃ₐ[ℚ] K) (P I : Ideal (𝓞 K)) (h : σ • I = I) :
    emultiplicity (σ • P) I = emultiplicity P I := by
  have := emultiplicity_map_eq (MulSemiringAction.toRingEquiv (K ≃ₐ[ℚ] K) (Ideal (𝓞 K)) σ)
    (a := P) (b := I)
  simpa [h] using this

theorem span_natCast_not_dvd_differentIdeal (m : ℕ) (hm : Module.finrank ℚ K < m) :
    ¬ Ideal.span {(m : 𝓞 K)} ∣ differentIdeal ℤ (𝓞 K) := by
  refine not_dvd_differentIdeal_of_intTrace_not_mem ℤ (p := Ideal.span {(m : ℤ)}) _ ⊤ ?_ 1
    trivial ?_
  · simp [Ideal.map_span]
  · have h : Algebra.intTrace ℤ (𝓞 K) 1 = (Module.finrank ℚ K : ℤ) := by
      have := Algebra.algebraMap_intTrace (A := ℤ) (K := ℚ) (L := K) (1 : 𝓞 K)
      rw [map_one (algebraMap (𝓞 K) K), ← map_one (algebraMap ℚ K), Algebra.trace_algebraMap] at this
      apply Int.cast_injective (α := ℚ)
      simpa using this
    rw [h, Ideal.mem_span_singleton, Int.natCast_dvd_natCast]
    exact fun H => absurd (Nat.le_of_dvd Module.finrank_pos H) (by omega)

end AbsoluteGrothendieck.FrobeniusInertiaGalois
