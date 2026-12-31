import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Ramification.TameInertia
set_option autoImplicit false
open scoped NumberField
noncomputable section
namespace ArtinGaloisProofs.TameCharacterExistence₂
open ArtinSoluble ArtinSoluble.FrobeniusInertiaGalois₂

variable {P : Ideal AlgebraicIntegers₃} {l : ℕ}

lemma ne_zero_app {u : Qb} (u0 : u ≠ 0) (g : G) : g u ≠ 0 := fun e => u0 (g.injective (by rw [e, map_zero]))

lemma chi_mul (hP : P.IsMaximal) (hl : l.Prime) (h : (l : AlgebraicIntegers₃) ∈ P) {n : ℕ} (hn : n.Coprime l) {u : Qb}
    (hu : u ^ n = l) {g k : G} (hg : g ∈ Ine P) :
    (g * k) u / u = (g u / u) * (k u / u) := by
  have u0 : u ≠ 0 := root_ne hl (cop_pos hl hn) hu
  have hc : g (k u / u) = k u / u := inertia_fixes_rootOfUnity_of_coprime hP hl h hn (ratio_pow hl hu) hg
  set c := k u / u with hcdef
  have hku : k u = c * u := by rw [hcdef]; field_simp
  rw [AlgEquiv.mul_apply, hku, map_mul, hc]
  ring

lemma chi_root (hP : P.IsMaximal) (hl : l.Prime) (h : (l : AlgebraicIntegers₃) ∈ P) {n : ℕ} (hn : n.Coprime l) {u u' : Qb}
    (hu : u ^ n = l) (hu' : u' ^ n = l) {g : G} (hg : g ∈ Ine P) : g u / u = g u' / u' := by
  have u0 : u ≠ 0 := root_ne hl (cop_pos hl hn) hu
  have u0' : u' ≠ 0 := root_ne hl (cop_pos hl hn) hu'
  have hz : (u' / u) ^ n = 1 := by
    rw [div_pow, hu, hu', div_self (by exact_mod_cast hl.ne_zero)]
  have hc : g (u' / u) = u' / u := inertia_fixes_rootOfUnity_of_coprime hP hl h hn hz hg
  have e1 : u' = u' / u * u := by field_simp
  have e2 : g u' = u' / u * g u := by rw [e1, map_mul, hc]; field_simp
  rw [e2]; field_simp

def chi (hP : P.IsMaximal) (hl : l.Prime) (h : (l : AlgebraicIntegers₃) ∈ P) {n : ℕ} (hn : n.Coprime l) {u : Qb}
    (hu : u ^ n = l) (H : Subgroup G) (hH : H ≤ Ine P) : H →* Qbˣ where
  toFun g := Units.mk0 ((g : G) u / u)
    (div_ne_zero (ne_zero_app (root_ne hl (cop_pos hl hn) hu) g) (root_ne hl (cop_pos hl hn) hu))
  map_one' := Units.ext (by simp [root_ne hl (cop_pos hl hn) hu])
  map_mul' x y := Units.ext (by
    simp only [Units.val_mk0, Units.val_mul, Subgroup.coe_mul]; exact chi_mul hP hl h hn hu (hH x.2))

lemma chi_val (hP : P.IsMaximal) (hl : l.Prime) (h : (l : AlgebraicIntegers₃) ∈ P) {n : ℕ} (hn : n.Coprime l) {u : Qb}
    (hu : u ^ n = l) (H : Subgroup G) (hH : H ≤ Ine P) (g : H) :
    ((chi hP hl h hn hu H hH g : Qbˣ) : Qb) = (g : G) u / u := rfl

lemma level_gen (hP : P.IsMaximal) (hl : l.Prime) (h : (l : AlgebraicIntegers₃) ∈ P) {n : ℕ} (hn : n.Coprime l) {u : Qb}
    (hu : u ^ n = l) (H : Subgroup G) (hH : H ≤ Ine P) :
    ∃ τ ∈ H, ∀ g ∈ H, ∃ j : ℤ, g u / u = (τ u / u) ^ j := by
  set χ := chi hP hl h hn hu H hH
  have : NeZero n := ⟨(cop_pos hl hn).ne'⟩
  have hle : χ.range ≤ rootsOfUnity n Qb := by
    rintro _ ⟨g, rfl⟩
    rw [mem_rootsOfUnity]
    exact Units.ext (by rw [Units.val_pow_eq_pow_val, chi_val]; simpa using ratio_pow (g := (g : G)) hl hu)
  have : Finite χ.range := Finite.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)
  obtain ⟨⟨x, hx⟩, hgen⟩ := IsCyclic.exists_generator (α := χ.range)
  obtain ⟨τ, rfl⟩ := hx
  refine ⟨τ, τ.2, fun g hg => ?_⟩
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 (hgen ⟨χ ⟨g, hg⟩, ⟨_, rfl⟩⟩)
  have hj' := congrArg (fun y : χ.range => ((y : Qbˣ) : Qb)) hj
  simp only [Subgroup.coe_zpow, Units.val_zpow_eq_zpow_val] at hj'
  exact ⟨j, hj'.symm⟩

end ArtinGaloisProofs.TameCharacterExistence₂
