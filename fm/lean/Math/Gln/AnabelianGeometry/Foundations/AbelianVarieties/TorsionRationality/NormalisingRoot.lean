import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.CoveringFamily
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.Separation
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.CoveringRationality
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.SymmetricSections

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section A

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem fx_add_of_fx₂ {T : ThetaVarietyData K Ω} {L : IntermediateField K Ω} {X Y : T.M} (hX : T.IsFixedOverSubfield L X)
    (hY : T.IsFixedOverSubfield L Y) : T.IsFixedOverSubfield L (X + Y) := fun σ hσ => by rw [smul_add, hX σ hσ, hY σ hσ]

theorem fx_nsmul_of_fx₂ {T : ThetaVarietyData K Ω} {L : IntermediateField K Ω} {X : T.M} (hX : T.IsFixedOverSubfield L X)
    (n : ℕ) : T.IsFixedOverSubfield L (n • X) := fun σ hσ => by
  have e := map_nsmul (DistribSMul.toAddMonoidHom T.M σ) n X
  simp only [DistribSMul.toAddMonoidHom_apply] at e
  rw [e, hX σ hσ]

theorem latticePairing_and_cocycle_mem_constants (hC0 : C0) {p h : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {T : ThetaVarietyData K Ω}
    (hT : T.IsThetaVariety p k h) {y : T.M} (hy : y ∈ T.Λ) (hyF : T.IsFixedOverSubfield (k0 K k Ω) y) {X : T.M}
    (hX : T.IsFixedOverSubfield (k0 K k Ω) X) : T.χv ⟨y, hy⟩ X ∈ k0 K k Ω ∧ ((T.c ⟨y, hy⟩ : Ωˣ) : Ω) ∈ k0 K k Ω := by
  obtain ⟨hk0, -, -, -⟩ := hC0 p K k Ω hp hU
  have hval : ∀ Z, T.IsFixedOverSubfield (k0 K k Ω) Z → T.ϑ Z ∈ k0 K k Ω := fun Z hZ => (hT.o6a _ hk0 Z hZ).1
  have h1 : ∀ Z, T.IsFixedOverSubfield (k0 K k Ω) Z → ∃ A, T.IsFixedOverSubfield (k0 K k Ω) A ∧ T.ϑ A ≠ 0 ∧ T.ϑ (Z + A) ≠ 0 := by
    intro Z _
    obtain ⟨A, hA, hne⟩ := hT.o11 {0, Z} {1} (by
      intro n hn
      rw [Finset.mem_singleton] at hn
      subst hn
      exact fun hd => hp.not_dvd_one (by exact_mod_cast hd))
    exact ⟨A, hA, by simpa using hne 0 (by simp) 1 (by simp), by simpa using hne Z (by simp) 1 (by simp)⟩
  have hcx : ∀ A, T.IsFixedOverSubfield (k0 K k Ω) A → T.ϑ A ≠ 0 →
      ((T.c ⟨y, hy⟩ : Ωˣ) : Ω) * T.χv ⟨y, hy⟩ A ∈ k0 K k Ω := by
    intro A hA hϑA
    have e := hT.o1 A ⟨y, hy⟩
    have : ((T.c ⟨y, hy⟩ : Ωˣ) : Ω) * T.χv ⟨y, hy⟩ A = T.ϑ (A + y) / T.ϑ A := by
      rw [show A + y = A + ((⟨y, hy⟩ : T.Λ) : T.M) from rfl, e]; field_simp
    rw [this]
    exact div_mem (hval _ (fx_add_of_fx₂ hA hyF)) (hval _ hA)
  have hchi : ∀ Z, T.IsFixedOverSubfield (k0 K k Ω) Z → T.χv ⟨y, hy⟩ Z ∈ k0 K k Ω := by
    intro Z hZ
    obtain ⟨A, hA, hϑA, hϑZA⟩ := h1 Z hZ
    have e1 := hcx A hA hϑA
    have e2 := hcx (Z + A) (fx_add_of_fx₂ hZ hA) hϑZA
    rw [chiv_add_eq_mul] at e2
    have hne : ((T.c ⟨y, hy⟩ : Ωˣ) : Ω) * T.χv ⟨y, hy⟩ A ≠ 0 :=
      mul_ne_zero (Units.ne_zero _) (chiv_ne_zero T _ _)
    have : T.χv ⟨y, hy⟩ Z = ((T.c ⟨y, hy⟩ : Ωˣ) : Ω) * (T.χv ⟨y, hy⟩ Z * T.χv ⟨y, hy⟩ A) /
        (((T.c ⟨y, hy⟩ : Ωˣ) : Ω) * T.χv ⟨y, hy⟩ A) := by
      have hχA := chiv_ne_zero T ⟨y, hy⟩ A
      have hcc := (T.c ⟨y, hy⟩).ne_zero
      field_simp
    rw [this]
    exact div_mem e2 e1
  refine ⟨hchi X hX, ?_⟩
  obtain ⟨A, hA, hϑA, -⟩ := h1 X hX
  have : ((T.c ⟨y, hy⟩ : Ωˣ) : Ω) = ((T.c ⟨y, hy⟩ : Ωˣ) : Ω) * T.χv ⟨y, hy⟩ A / T.χv ⟨y, hy⟩ A := by
    field_simp [chiv_ne_zero T ⟨y, hy⟩ A]
  rw [this]
  exact div_mem (hcx A hA hϑA) (hchi A hA)

theorem exists_normalisingRoot_mem_k0 (hC0 : C0) {p h : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {T : ThetaVarietyData K Ω}
    (hT : T.IsThetaVariety p k h) {X : T.M} (hX : T.IsFixedOverSubfield (k0 K k Ω) X) {n : ℕ} (hpn : ¬ p ∣ n)
    (hn : n • X ∈ T.Λ) : ∃ q ∈ k0 K k Ω, q ≠ 0 ∧ ZarhinThetaJacobians.IsNormalisingRoot p T X q := by
  obtain ⟨hk0, -, -, -⟩ := hC0 p K k Ω hp hU
  have hn0 : 0 < n ^ 2 := by
    have : n ≠ 0 := by rintro rfl; exact hpn (dvd_zero p)
    positivity
  obtain ⟨-, hc⟩ := latticePairing_and_cocycle_mem_constants hC0 hp hU hT hn (fx_nsmul_of_fx₂ hX n) hX
  have : IsAlgClosed (k0 K k Ω) := hk0.1
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (⟨_, hc⟩ : k0 K k Ω) hn0
  refine ⟨z, z.2, ?_, n, hpn, hn, ?_⟩
  · intro h0
    have : ((z : Ω)) ^ (n ^ 2) = 0 := by rw [h0]; exact zero_pow hn0.ne'
    have h2 := congrArg Subtype.val hz
    simp only [SubmonoidClass.coe_pow] at h2
    rw [h2] at this
    exact (Units.ne_zero _) this
  · have h2 := congrArg Subtype.val hz
    simp only [SubmonoidClass.coe_pow] at h2
    rw [h2]
    unfold ThetaVarietyData.cx
    rw [dif_pos hn]

end A

end PadicSections.G.Mv
