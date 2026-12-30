import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.GaloisActionOnSections.NormalConstants
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.GaloisActionOnSections.QuadraticScaling

namespace PadicSections.G.GaloisMultiplierEven

open PadicSections.G.ThetaVarieties PadicSections.G.SecondDifference PadicSections.G.QuadraticScaling

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem galoisFixed_smul_algEquiv (hk : IsAlgClosure K k) (T : ThetaVarietyData K Ω) (σ : Ω ≃ₐ[K] Ω) {X : T.M}
    (hX : T.IsFixedOverSubfield (k0 K k Ω) X) : T.IsFixedOverSubfield (k0 K k Ω) (σ • X) := by
  intro τ hτ
  have hρ : ∀ c ∈ k0 K k Ω, (σ⁻¹ * τ * σ) c = c := by
    intro c hc
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hτ _ (PadicSections.G.ConstantFieldNormal.k0_map hk σ hc), AlgEquiv.aut_inv,
      AlgEquiv.symm_apply_apply]
  have h1 := hX _ hρ
  have e : τ * σ = σ * (σ⁻¹ * τ * σ) := by group
  rw [← mul_smul, e, mul_smul, h1]

theorem galoisFixed_add₅ (T : ThetaVarietyData K Ω) {L : IntermediateField K Ω} {X Y : T.M} (hX : T.IsFixedOverSubfield L X) (hY : T.IsFixedOverSubfield L Y) :
    T.IsFixedOverSubfield L (X + Y) := fun τ hτ => by rw [smul_add, hX τ hτ, hY τ hτ]

theorem galoisFixed_neg₂ (T : ThetaVarietyData K Ω) {L : IntermediateField K Ω} {X : T.M} (hX : T.IsFixedOverSubfield L X) :
    T.IsFixedOverSubfield L (-X) := fun τ hτ => by rw [smul_neg, hX τ hτ]

theorem galoisFixed_sub₂ (T : ThetaVarietyData K Ω) {L : IntermediateField K Ω} {X Y : T.M} (hX : T.IsFixedOverSubfield L X) (hY : T.IsFixedOverSubfield L Y) :
    T.IsFixedOverSubfield L (X - Y) := by rw [sub_eq_add_neg]; exact galoisFixed_add₅ T hX (galoisFixed_neg₂ T hY)

theorem galoisFixed_nsmul₅ (T : ThetaVarietyData K Ω) {L : IntermediateField K Ω} {X : T.M} (hX : T.IsFixedOverSubfield L X) (n : ℕ) :
    T.IsFixedOverSubfield L (n • X) := fun τ hτ => by rw [smul_comm, hX τ hτ]

theorem np1 {p : ℕ} (hp : p.Prime) : ∀ n ∈ ({1} : Finset ℤ), ¬ (p : ℤ) ∣ n := by
  intro n hn hd
  rw [Finset.mem_singleton] at hn
  subst hn
  have := Int.eq_one_of_dvd_one (by positivity) hd
  have := hp.one_lt
  omega

theorem exists_galoisFixed_theta_add_ne_zero {p h : ℕ} (hp : p.Prime) {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (F : Finset T.M) :
    ∃ A, T.IsFixedOverSubfield (k0 K k Ω) A ∧ ∀ X ∈ F, T.ϑ (X + A) ≠ 0 := by
  obtain ⟨A, hA, h⟩ := hT.o11 F {1} (np1 hp)
  exact ⟨A, hA, fun X hX => by simpa using h X hX 1 (Finset.mem_singleton_self 1)⟩

theorem q_even {p h : ℕ} (hp : p.Prime) {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (σ : Ω ≃ₐ[K] Ω)
    {Q : T.M → Ωˣ} (hQ : IsQuadraticUnitsFunction Q) (hϑ : ∀ X, T.ϑ (σ • X) = Q X * σ (T.ϑ X)) : ∀ X, Q (-X) = Q X := by
  classical
  obtain ⟨ε, hε⟩ := hT.o3
  have hε0 : ((ε : ℤ) : Ω) ≠ 0 := by
    rcases Int.isUnit_iff.mp ε.isUnit with h | h <;> rw [h] <;> simp
  have loc : ∀ X, T.ϑ X ≠ 0 → Q (-X) = Q X := by
    intro X hX
    have h1 := hϑ (-X)
    rw [smul_neg, hε, hε, hϑ, map_mul, map_intCast] at h1
    have hs : σ (T.ϑ X) ≠ 0 := by simpa using hX
    apply Units.ext
    have : ((Q (-X) : Ωˣ) : Ω) * (((ε : ℤ) : Ω) * σ (T.ϑ X)) = (Q X : Ω) * (((ε : ℤ) : Ω) * σ (T.ϑ X)) := by
      linear_combination -h1
    exact (mul_right_cancel₀ (mul_ne_zero hε0 hs) this)
  apply even_of hQ
  intro X
  obtain ⟨A, -, hA⟩ := exists_galoisFixed_theta_add_ne_zero hp hT {X, 0}
  refine ⟨A, loc _ (hA X (by simp)), ?_⟩
  exact loc _ (by simpa using hA 0 (by simp))

end PadicSections.G.GaloisMultiplierEven
