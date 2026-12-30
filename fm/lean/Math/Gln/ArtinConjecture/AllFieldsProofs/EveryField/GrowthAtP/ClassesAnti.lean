import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.AnticyclotomicBase.InitialPoints
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.GrowthAtP.ClassesHomomorphism
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP.ClsAnti
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinAllFieldsProofs.GrowthAtP.ClsHom

variable {p : ℕ} [Fact p.Prime] {D : Setting p}

theorem conj_ne {F' : Subgroup (𝔾 p)} {Q : Set (Place p)} {γ : 𝔾 p → ℤ_[p]} (a : IsAnti D F' Q γ)
    (hc : complexConjugation p ∈ F') {h x : 𝔾 p} (hh : h ∈ F') (hx : x ∈ F' ⊓ D.E.E) (h0 : γ x ≠ 0) :
    γ (h * x * h⁻¹) ≠ 0 := by
  have nE : (D.E.E : Subgroup (𝔾 p)).Normal := Subgroup.normal_of_index_eq_two D.E.index_eq
  have conj : ∀ e ∈ F' ⊓ D.E.E, ∀ y ∈ F' ⊓ D.E.E, γ (e * y * e⁻¹) = γ y := by
    intro e he y hy
    rw [a.add _ (mul_mem he hy) _ (inv_mem he), a.add _ he _ hy]
    have e1 := a.add _ he _ (inv_mem he)
    rw [mul_inv_cancel, map_one_eq a.add] at e1
    linear_combination -e1
  by_cases hE : h ∈ D.E.E
  · rw [conj h ⟨hh, hE⟩ x hx]; exact h0
  · have cE : complexConjugation p ∉ D.E.E := by simpa using D.E.complex 1
    have eE : h * (complexConjugation p)⁻¹ ∈ D.E.E :=
      (Subgroup.mul_mem_iff_of_index_two D.E.index_eq).2 ⟨fun k => absurd k hE, fun k => absurd (inv_mem_iff.1 k) cE⟩
    have eT : h * (complexConjugation p)⁻¹ ∈ F' ⊓ D.E.E := ⟨F'.mul_mem hh (F'.inv_mem hc), eE⟩
    have yT : complexConjugation p * x * (complexConjugation p)⁻¹ ∈ F' ⊓ D.E.E :=
      ⟨F'.mul_mem (F'.mul_mem hc hx.1) (F'.inv_mem hc), nE.conj_mem _ hx.2 _⟩
    have e : h * x * h⁻¹ = (h * (complexConjugation p)⁻¹) * (complexConjugation p * x * (complexConjugation p)⁻¹) * (h * (complexConjugation p)⁻¹)⁻¹ := by group
    rw [e, conj _ eT _ yT, a.anti x hx, neg_ne_zero]
    exact h0

theorem Γ_le (s : Seeds D) : D.Γ ≤ (s.F' : Subgroup (𝔾 p)) ⊓ D.E.E :=
  fun _ h => ⟨s.galois.le (D.galois.le h.1), D.L₀_le_E h.1⟩

theorem L₀_le (s : Seeds D) : (D.L₀ : Subgroup (𝔾 p)) ≤ (s.F' : Subgroup (𝔾 p)) ⊓ D.E.E :=
  fun _ h => ⟨s.galois.le (D.galois.le h), D.L₀_le_E h⟩

theorem exists_mem_of_ne {Q : Set (Place p)} {γ : 𝔾 p → ℤ_[p]} (s : Seeds D) (a : IsAnti D s.F' Q γ)
    (ne : ∃ g ∈ D.Γ, γ g ≠ 0) (M : LimitField p) : ∃ h ∈ D.Γ, h ∈ M ∧ γ h ≠ 0 := by
  by_contra hn
  push_neg at hn
  obtain ⟨g, hg, h0⟩ := ne
  have add : ∀ g ∈ D.Γ, ∀ h ∈ D.Γ, γ (g * h) = γ g + γ h := fun g hg h hh => a.add g (Γ_le s hg) h (Γ_le s hh)
  exact h0 (eq_zero_of_open add M hn g hg)

theorem ne_γ₁ (s : Seeds D) : ∃ g ∈ D.Γ, s.γ₁ g ≠ 0 := by
  by_contra hn
  push_neg at hn
  have a := s.anti₁
  have hL : ∀ x ∈ (D.L₀ : Subgroup (𝔾 p)), s.γ₁ x = 0 := by
    intro x hx
    have y := D.central hx D.c_mem
    have hc : complexConjugation p * x * (complexConjugation p)⁻¹ = (complexConjugation p * x * (complexConjugation p)⁻¹ * x⁻¹) * x := by group
    have e1 := a.anti x (L₀_le s hx)
    rw [hc, a.add _ (Γ_le s y) _ (L₀_le s hx), hn _ y, zero_add] at e1
    have e2 : (2 : ℤ_[p]) * s.γ₁ x = 0 := by linear_combination e1
    exact (mul_eq_zero.1 e2).resolve_left two_ne_zero
  have hT := eq_zero_of_open a.add D.L₀ (fun x _ m => hL x m)
  obtain ⟨g, ⟨gI, gF⟩, g0⟩ := s.ne₁.1 D.E.v D.E.v_mem
  exact g0 (hT g ⟨gF, D.E.split (Place.I_le_D _ gI)⟩)

theorem exists_point (s : Seeds D) {g : 𝔾 p} (hg : g ∈ D.Γ) (M : LimitField p) :
    ∃ g₀ ∈ D.Γ, g⁻¹ * g₀ ∈ M ∧ s.γ g₀ ≠ 0 ∧ s.γ' g₀ ≠ 0 ∧ s.γ₁ g₀ ≠ 0 := by
  obtain ⟨g', hg', n1, n2⟩ := s.ne
  obtain ⟨h₁, m₁, M₁, e₁⟩ := exists_mem_of_ne s s.anti ⟨g', hg', n1⟩ M
  obtain ⟨h₂, m₂, M₂, e₂⟩ := exists_mem_of_ne s s.anti' ⟨g', hg', n2⟩ M
  obtain ⟨h₃, m₃, M₃, e₃⟩ := exists_mem_of_ne s s.anti₁ (ne_γ₁ s) M
  have T := Γ_le s
  obtain ⟨a, ha⟩ := (bad_subsingleton s.anti.add (T hg) (T m₁) (.inr e₁)).finite.exists_notMem
  set x₁ := g * h₁ ^ a
  have mx₁ : x₁ ∈ D.Γ := mul_mem hg (pow_mem m₁ a)
  have ha : s.γ x₁ ≠ 0 := ha
  obtain ⟨b, hb⟩ := ((bad_subsingleton s.anti.add (T mx₁) (T m₂) (.inl ha)).finite.union
    (bad_subsingleton s.anti'.add (T mx₁) (T m₂) (.inr e₂)).finite).exists_notMem
  set x₂ := x₁ * h₂ ^ b
  have mx₂ : x₂ ∈ D.Γ := mul_mem mx₁ (pow_mem m₂ b)
  have hb1 : s.γ x₂ ≠ 0 := fun e => hb (.inl e)
  have hb2 : s.γ' x₂ ≠ 0 := fun e => hb (.inr e)
  obtain ⟨c, hc⟩ := (((bad_subsingleton s.anti.add (T mx₂) (T m₃) (.inl hb1)).finite.union
    (bad_subsingleton s.anti'.add (T mx₂) (T m₃) (.inl hb2)).finite).union
    (bad_subsingleton s.anti₁.add (T mx₂) (T m₃) (.inr e₃)).finite).exists_notMem
  refine ⟨x₂ * h₃ ^ c, mul_mem mx₂ (pow_mem m₃ c), ?_, fun e => hc (.inl (.inl e)),
    fun e => hc (.inl (.inr e)), fun e => hc (.inr e)⟩
  have e : g⁻¹ * (x₂ * h₃ ^ c) = h₁ ^ a * h₂ ^ b * h₃ ^ c := by simp only [x₂, x₁]; group
  rw [e]
  exact mul_mem (mul_mem (pow_mem M₁ a) (pow_mem M₂ b)) (pow_mem M₃ c)

end ArtinAllFieldsProofs.GrowthAtP.ClsAnti
