import Gln.ArtinConjecture.GaloisFields.Statements.ResidualImage.PadicRank
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.PadicHomomorphisms.QuadraticCharacterPair

set_option autoImplicit false

open DworkFamily.St (AbsGaloisRat Gal)
open ArtinGalois.Data (sqrtF)

open scoped Classical

noncomputable section
namespace ArtinGaloisProofs.b1_indep2

def ext {p : ℕ} [Fact p.Prime] {H : Subgroup AbsGaloisRat} (θ : H →* Multiplicative ℤ_[p]) (g : AbsGaloisRat) : ℚ_[p] :=
  if h : g ∈ H then (((θ ⟨g, h⟩).toAdd : ℤ_[p]) : ℚ_[p]) else 0

lemma ext_mem {p : ℕ} [Fact p.Prime] {H : Subgroup AbsGaloisRat} (θ : H →* Multiplicative ℤ_[p]) (x : AbsGaloisRat) (hx : x ∈ H) :
    ext θ x = (((θ ⟨x, hx⟩).toAdd : ℤ_[p]) : ℚ_[p]) := dif_pos hx

lemma fin_of {p : ℕ} [Fact p.Prime] {H : Subgroup AbsGaloisRat} (θ1 θ2 : H →* Multiplicative ℤ_[p]) (g1 g2 : H)
    (c1 : Continuous θ1) (c2 : Continuous θ2) (a1 : θ1 g1 ≠ 1) (b1 : θ2 g1 = 1) (a2 : θ2 g2 ≠ 1) (b2 : θ1 g2 = 1) :
    ∃ m1 m2 : AbsGaloisRat → ℚ_[p], (∀ x ∈ H, ∀ y ∈ H, m1 (x * y) = m1 x + m1 y) ∧
      (∀ x ∈ H, ∀ y ∈ H, m2 (x * y) = m2 x + m2 y) ∧
      ContinuousOn m1 (H : Set AbsGaloisRat) ∧ ContinuousOn m2 (H : Set AbsGaloisRat) ∧
      ∀ r1 r2 : ℚ_[p], (∀ g ∈ H, r1 * m1 g + r2 * m2 g = 0) → r1 = 0 ∧ r2 = 0 := by
  have add : ∀ θ : H →* Multiplicative ℤ_[p], ∀ x ∈ H, ∀ y ∈ H, ext θ (x * y) = ext θ x + ext θ y := by
    intro θ x hx y hy
    rw [ext_mem θ _ (mul_mem hx hy), ext_mem θ x hx, ext_mem θ y hy,
      show (⟨x * y, mul_mem hx hy⟩ : H) = ⟨x, hx⟩ * ⟨y, hy⟩ from rfl, map_mul, toAdd_mul, PadicInt.coe_add]
  have cont : ∀ θ : H →* Multiplicative ℤ_[p], Continuous θ → ContinuousOn (ext θ) (H : Set AbsGaloisRat) := by
    intro θ hθ
    rw [continuousOn_iff_continuous_domRestrict]
    have e : (H : Set AbsGaloisRat).domRestrict (ext θ) = fun x => (((θ x).toAdd : ℤ_[p]) : ℚ_[p]) :=
      funext fun x => ext_mem θ x.1 x.2
    rw [e]
    exact continuous_subtype_val.comp (continuous_toAdd.comp hθ)
  refine ⟨ext θ1, ext θ2, add θ1, add θ2, cont θ1 c1, cont θ2 c2, fun r1 r2 hr => ?_⟩
  have nz : ∀ y : Multiplicative ℤ_[p], y ≠ 1 → ((y.toAdd : ℤ_[p]) : ℚ_[p]) ≠ 0 := fun y hy e =>
    hy (toAdd_eq_zero.1 (PadicInt.coe_eq_zero.1 e))
  have h1 := hr g1 g1.2
  have h2 := hr g2 g2.2
  rw [ext_mem θ1 _ g1.2, ext_mem θ2 _ g1.2] at h1
  rw [ext_mem θ1 _ g2.2, ext_mem θ2 _ g2.2] at h2
  simp only [Subtype.coe_eta, b1, b2, toAdd_one, PadicInt.coe_zero, mul_zero, add_zero, zero_add] at h1 h2
  exact ⟨(mul_eq_zero.1 h1).resolve_right (nz _ a1), (mul_eq_zero.1 h2).resolve_right (nz _ a2)⟩

end ArtinGaloisProofs.b1_indep2

theorem ArtinGalois.BNodes21.indep2_holds : ArtinGalois.BNodes21.Indep2 := by
  unfold ArtinGalois.BNodes21.Indep2
  intro p _ a ha h
  obtain ⟨θ1, θ2, g1, g2, c1, c2, a1, b1, a2, b2⟩ := ArtinGaloisProofs.b1_indep2.exists_independent_character_pair (p := p) ha h
  exact ArtinGaloisProofs.b1_indep2.fin_of θ1 θ2 g1 g2 c1 c2 a1 b1 a2 b2
