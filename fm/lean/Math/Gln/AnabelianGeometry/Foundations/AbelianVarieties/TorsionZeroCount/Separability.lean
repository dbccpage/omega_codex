import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionZeroCount.DivisionFieldCount

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace PointFieldSeparableMultiple

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω] {p h : ℕ}

theorem smul_nsmul' (T : ThetaVarietyData K Ω) (σ : Ω ≃ₐ[K] Ω) (m : ℕ) (x : T.M) : σ • (m • x) = m • (σ • x) :=
  map_nsmul (DistribSMul.toAddMonoidHom T.M σ) m x

theorem smul_sub_mem_torsion_of_fixes_pointField (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) {m : ℕ} {x z : T.M} (hx : m • x - z ∈ T.Λ)
    (σ : Ω ≃ₐ[K] Ω) (hσ : ∀ a ∈ T.fl z, σ a = a) : σ • x - x ∈ T.TorsionPreimageSubgroup m := by
  show m • (σ • x - x) ∈ T.Λ
  have h1 : σ • (m • x - z) ∈ T.Λ := (hT.o4 σ).1 _ hx
  have h2 : σ • z - z ∈ T.Λ := hT.o5e z σ hσ
  have e : m • (σ • x - x) = (σ • (m • x - z) - (m • x - z)) + (σ • z - z) := by
    rw [smul_sub σ (m • x) z, smul_nsmul', nsmul_sub]; abel
  rw [e]
  exact T.Λ.add_mem (T.Λ.sub_mem h1 hx) h2

theorem agree (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) {x : T.M} (σ σ' : Ω ≃ₐ[K] Ω)
    (hs : σ • x - σ' • x ∈ T.Λ) : ∀ a ∈ T.fl x, σ a = σ' a := by
  intro a ha
  have h1 : (σ'⁻¹ * σ) • x - x ∈ T.Λ := by
    have := (hT.o4 σ'⁻¹).1 _ hs
    rw [smul_sub, ← mul_smul, ← mul_smul, inv_mul_cancel, one_smul] at this
    exact this
  have h2 := hT.o5f x (σ'⁻¹ * σ) h1 a ha
  have h3 : σ' ((σ'⁻¹ * σ) a) = σ' a := by rw [h2]
  rw [AlgEquiv.mul_apply] at h3
  simpa using h3

theorem fl_nsmul_le_of_sub_mem_lattice (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) {m : ℕ} {x z : T.M} (hx : m • x - z ∈ T.Λ) :
    T.fl (m • x) ≤ T.fl z := by
  have h0 : T.fl (m • x - z) = ⊥ := hT.o5c _ hx
  have hneg : T.fl (-z) ≤ T.fl z := by
    have := hT.o5d 0 z
    rw [zero_sub, hT.o5c 0 T.Λ.zero_mem, bot_sup_eq] at this
    exact this
  have := hT.o5d (m • x - z) (-z)
  rw [sub_neg_eq_add, sub_add_cancel, h0, bot_sup_eq] at this
  exact this.trans hneg

theorem sep_up {F0 : IntermediateField K Ω} {L : IntermediateField k Ω} (hle : ∀ c ∈ F0, c ∈ L)
    {a : Ω} (ha : IsSeparable F0 a) : IsSeparable L a := by
  let φ : F0 →+* L :=
    { toFun := fun c => ⟨c, hle c c.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hq : Polynomial.aeval a ((minpoly F0 a).map φ) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have : (algebraMap L Ω).comp φ = algebraMap F0 Ω := by ext c; rfl
    rw [this, ← Polynomial.aeval_def, minpoly.aeval]
  exact (Polynomial.Separable.map ha).of_dvd (minpoly.dvd L a hq)

end PointFieldSeparableMultiple

end PadicSections.G.Mv
