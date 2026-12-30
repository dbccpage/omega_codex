import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.AuxiliaryFields.Defs
open ArtinSoluble ArtinAllFields.Gal Filter
open scoped Classical
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.AuxiliaryFields
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]

theorem exists_pow_mem (U : LimitField p) (g : 𝔾 p) : ∃ m : ℕ, 0 < m ∧ g ^ m ∈ U := by
  let U' : OpenSubgroup (𝔾 p) := ⟨U.toSubgroup, U.isOpen⟩
  have : (U' : Subgroup (𝔾 p)).FiniteIndex := inferInstance
  have : (U.toSubgroup).FiniteIndex := this
  exact ⟨U.toSubgroup.normalCore.index, Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero,
    U.toSubgroup.normalCore_le (Subgroup.pow_index_mem _ g)⟩

theorem anti_pow {D : Setting p} {F' : Subgroup (𝔾 p)} {Q : Set (Place p)} {γ : 𝔾 p → ℤ_[p]} (hγ : Anti D F' Q γ)
    {g : 𝔾 p} (hg : g ∈ F' ⊓ D.E.E) (m : ℕ) : γ (g ^ m) = m * γ g := by
  induction m with
  | zero =>
    have := hγ.add 1 (one_mem _) 1 (one_mem _)
    simp only [mul_one] at this
    simpa using this
  | succ m ih =>
    rw [pow_succ, hγ.add _ (pow_mem hg m) _ hg, ih]
    push_cast; ring

theorem exists_Γ_ne {D₁ D' : Setting p} (hD : ∃ h : D₁.IsExt D'.F, D' = D₁.extend h) {γ : 𝔾 p → ℤ_[p]}
    (hγ : Anti D' D₁.F ∅ γ) {g : 𝔾 p} (hg : g ∈ D₁.F ⊓ D'.E.E) (hne : γ g ≠ 0) : ∃ x ∈ D'.Γ, γ x ≠ 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨h, hD⟩ := hD
  have LF : ∀ x ∈ D'.L₀, x ∈ D₁.F := fun x hx => h.le (by rw [hD] at hx; exact hx.2)
  have LE : ∀ x ∈ D'.L₀, x ∈ D'.E.E := fun x hx => D'.L₀_le_E hx
  have cF : complexConjugation p ∈ D'.F := by simpa using D'.real 1
  have L0 : ∀ x ∈ D'.L₀, γ x = 0 := fun x hx => by
    have hx' : x ∈ D₁.F ⊓ D'.E.E := ⟨LF x hx, LE x hx⟩
    have cx : complexConjugation p * x * (complexConjugation p)⁻¹ ∈ D'.L₀ := D'.galois.conj_mem _ cF x hx
    have hy1 : x⁻¹ * (complexConjugation p * x * (complexConjugation p)⁻¹) ∈ D'.L₀.toSubgroup :=
      D'.L₀.toSubgroup.mul_mem (D'.L₀.toSubgroup.inv_mem (show x ∈ D'.L₀.toSubgroup from hx)) cx
    have hy2 : x⁻¹ * (complexConjugation p * x * (complexConjugation p)⁻¹) ∈ epsKer p := by
      rw [mem_epsKer]
      simp only [map_mul, map_inv]
      rw [mul_comm (eps p (complexConjugation p)) (eps p x)]
      group
    have hy : x⁻¹ * (complexConjugation p * x * (complexConjugation p)⁻¹) ∈ D'.Γ := Subgroup.mem_inf.2 ⟨hy1, hy2⟩
    have e1 := hγ.add x hx' _ ⟨LF _ hy1, LE _ hy1⟩
    rw [mul_inv_cancel_left, hc _ hy, add_zero, hγ.anti x hx'] at e1
    have : (2 : ℤ_[p]) * γ x = 0 := by linear_combination -e1
    exact (mul_eq_zero.1 this).resolve_left two_ne_zero
  obtain ⟨m, hm, hgm⟩ := exists_pow_mem D'.L₀ g
  have := L0 _ hgm
  rw [anti_pow hγ hg m] at this
  exact hne ((mul_eq_zero.1 this).resolve_left (by exact_mod_cast hm.ne'))

end ArtinAllFields.EF.LocalAtP.AuxiliaryFields
