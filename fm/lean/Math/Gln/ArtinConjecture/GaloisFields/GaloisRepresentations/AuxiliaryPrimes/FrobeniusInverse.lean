import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Ramification.Frobenius
import Gln.ArtinConjecture.GaloisFields.NumberFields.CyclotomicTower.RootsOfUnityInTower
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BasePoint.Reduction
set_option autoImplicit false
open DworkFamily.St ArtinGalois.Data Polynomial
noncomputable section
namespace ArtinGaloisProofs.AuxiliaryPrimesFrobenius

variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7} {d9 : I9 d8} {d10 : AuxiliaryFieldDatum d9}

theorem inv_app (φ : AbsGaloisRat) (x : Qb) : φ⁻¹ (φ x) = x := by
  rw [← AlgEquiv.mul_apply, inv_mul_cancel]; rfl

theorem app_inv (φ : AbsGaloisRat) (x : Qb) : φ (φ⁻¹ x) = x := by
  rw [← AlgEquiv.mul_apply, mul_inv_cancel]; rfl

theorem fdF (d11 : ReflectionTowerDatum d10) : FiniteDimensional ℚ d9.F := by
  have h := d11.fin 0
  have := h.1
  exact Module.Finite.of_injective (IntermediateField.inclusion h.2.1).toLinearMap
    (IntermediateField.inclusion h.2.1).toRingHom.injective

theorem exists_frob (d11 : ReflectionTowerDatum d10) {g : AbsGaloisRat} (hg : g ∈ d11.gs) (n : ℕ) :
    ∃ φ, IsFrob d9.F (d11.q g n) φ := by
  have := (d11.frob g hg n).1
  have := fdF d11
  have := ArtinSoluble.FrobeniusInertiaGalois₂.nf d9.F
  exact ArtinSoluble.FrobeniusInertiaGalois₂.exists_frob d9.F (d11.q g n)

theorem frob_inv (d11 : ReflectionTowerDatum d10) {g : AbsGaloisRat} (hg : g ∈ d11.gs) (n : ℕ) {φ : AbsGaloisRat}
    (hφ : IsFrob d9.F (d11.q g n) φ) {x : Qb} (hx : x ∈ d11.Fn n) : φ⁻¹ x = g x :=
  (d11.frob g hg n).2.2 φ hφ x hx

theorem frob_fix (d11 : ReflectionTowerDatum d10) {g : AbsGaloisRat} (hg : g ∈ d11.gs) (n : ℕ) {φ : AbsGaloisRat}
    (hφ : IsFrob d9.F (d11.q g n) φ) {x : Qb} (hx : x ∈ d11.Fn n) (hgx : g x = x) : φ x = x := by
  have e := (frob_inv d11 hg n hφ hx).trans hgx
  calc φ x = φ (φ⁻¹ x) := by rw [e]
    _ = x := app_inv φ x

theorem inertia_fixes_tower_field (d11 : ReflectionTowerDatum d10) {g : AbsGaloisRat} (hg : g ∈ d11.gs) (n : ℕ) {i : AbsGaloisRat}
    (hi : i ∈ Ine (d11.q g n) ⊓ Gal d9.F) {x : Qb} (hx : x ∈ d11.Fn n) : i x = x := by
  have := (d11.frob g hg n).1
  have := fdF d11
  have := ArtinSoluble.FrobeniusInertiaGalois₂.nf d9.F
  obtain ⟨φ, hφ⟩ := exists_frob d11 hg n
  have hi1 := (Subgroup.mem_inf.1 hi).1
  have hi2 := (Subgroup.mem_inf.1 hi).2
  have hD : φ ∈ DecompositionGroupAt (d11.q g n) := ArtinSoluble.FrobeniusInertiaGalois₂.frob_Dec hφ
  have hφi : IsFrob d9.F (d11.q g n) (φ * i) := by
    refine ⟨mul_mem hφ.1 hi2, fun y => ?_⟩
    have h1 : i • y - y ∈ d11.q g n := (ArtinSoluble.FrobeniusInertiaGalois₂.mem_Ine.1 hi1) y
    have h2 : φ • (i • y - y) ∈ d11.q g n := (ArtinSoluble.FrobeniusInertiaGalois₂.smul_mem_iff_of_Dec hD _).2 h1
    have e : (φ * i) • y - y ^ qN d9.F (d11.q g n) = φ • (i • y - y) + (φ • y - y ^ qN d9.F (d11.q g n)) := by
      rw [smul_sub, mul_smul]; ring
    rw [e]; exact add_mem h2 (hφ.2 y)
  have hy : φ x ∈ d11.Fn n := (d11.fin n).2.2 φ hφ.1 x hx
  have e1 := frob_inv d11 hg n hφi hy
  have e2 := frob_inv d11 hg n hφ hy
  rw [← e2, mul_inv_rev, AlgEquiv.mul_apply, inv_app] at e1
  calc i x = i (i⁻¹ x) := by rw [e1]
    _ = x := app_inv i x

theorem dec_fix (d11 : ReflectionTowerDatum d10) {g : AbsGaloisRat} (hg : g ∈ d11.gs) (n : ℕ) {h : AbsGaloisRat}
    (hh : h ∈ DecompositionGroupAt (d11.q g n) ⊓ Gal d9.F) {x : Qb} (hx : x ∈ d11.Fn n) (hgx : g x = x) : h x = x := by
  have := (d11.frob g hg n).1
  have := fdF d11
  have := ArtinSoluble.FrobeniusInertiaGalois₂.nf d9.F
  have := (d11.fin n).1
  obtain ⟨φ, hφ⟩ := exists_frob d11 hg n
  obtain ⟨j, i, hi, m, hm, rfl⟩ :=
    ArtinSoluble.FrobeniusInertiaGalois₂.cyc (d11.Fn n) (d11.fin n).2.1 hφ (Subgroup.mem_inf.1 hh).2 (Subgroup.mem_inf.1 hh).1
  have hfx := frob_fix d11 hg n hφ hx hgx
  have pow_degree_mem_gal_of_step : ∀ k : ℕ, (φ ^ k) x = x := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, AlgEquiv.mul_apply, hfx, ih]
  have mfix : m x = x := ArtinSoluble.FrobeniusInertiaGalois₂.mem_Gal.1 hm x hx
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, mfix, inertia_fixes_tower_field d11 hg n hi hx, pow_degree_mem_gal_of_step j]

end ArtinGaloisProofs.AuxiliaryPrimesFrobenius
