import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.LocalizedPolynomialRing

noncomputable section

namespace PadicSections
namespace G
namespace RedFiltB

open Polynomial StableImageTrace

variable {R R' : Type} [CommRing R] [CommRing R'] [DecidableEq R']

abbrev PuncturePolynomial (R : Type) [CommRing R] (Y : Finset R) : R[X] := X * ∏ a ∈ Y, (X - C a)

theorem monic_EE (Y : Finset R) : (PuncturePolynomial R Y).Monic :=
  monic_X.mul (monic_prod_of_monic _ _ (fun a _ => monic_X_sub_C a))

theorem map_EE_eq_EE_image (φ : R →+* R') (Y : Finset R) (hinj : Set.InjOn φ Y) :
    (PuncturePolynomial R Y).map φ = PuncturePolynomial R' (Y.image φ) := by
  simp only [PuncturePolynomial, Polynomial.map_mul, map_X, Polynomial.map_prod, Polynomial.map_sub, map_C]
  rw [Finset.prod_image (fun x hx y hy h => hinj hx hy h)]

theorem alg_inj (Y : Finset R) : Function.Injective (algebraMap R[X] (A0 R Y)) :=
  IsLocalization.injective (A0 R Y) (M := Submonoid.powers (PuncturePolynomial R Y))
    ((Submonoid.powers_le).mpr (monic_EE Y).mem_nonZeroDivisors)

theorem isUnit_algebraMap_EE (Y : Finset R) : IsUnit (algebraMap R[X] (A0 R Y) (PuncturePolynomial R Y)) :=
  IsLocalization.Away.algebraMap_isUnit _

def rho (φ : R →+* R') (Y : Finset R) (hinj : Set.InjOn φ Y) : A0 R Y →+* A0 R' (Y.image φ) :=
  IsLocalization.Away.lift (PuncturePolynomial R Y) (g := (algebraMap R'[X] (A0 R' (Y.image φ))).comp (mapRingHom φ))
    (by simp only [RingHom.comp_apply, coe_mapRingHom]; rw [map_EE_eq_EE_image φ Y hinj]; exact isUnit_algebraMap_EE _)

theorem rho_alg (φ : R →+* R') (Y : Finset R) (hinj : Set.InjOn φ Y) (g : R[X]) :
    rho φ Y hinj (algebraMap R[X] (A0 R Y) g) = algebraMap R'[X] (A0 R' (Y.image φ)) (g.map φ) := by
  unfold rho
  rw [IsLocalization.Away.lift_eq]
  rfl

omit [DecidableEq R'] in
theorem ker_poly (φ : R →+* R') (π : R) (hker : ∀ x, φ x = 0 → ∃ y, x = π * y) (g : R[X])
    (hg : g.map φ = 0) : ∃ h : R[X], h.natDegree ≤ g.natDegree ∧ g = C π * h := by
  have hc : ∀ j, ∃ y, g.coeff j = π * y := fun j => hker _ (by
    rw [← coeff_map, hg, coeff_zero])
  choose y hy using hc
  refine ⟨∑ j ∈ Finset.range (g.natDegree + 1), C (y j) * X ^ j, ?_, ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro j hj
    refine (natDegree_C_mul_X_pow_le _ _).trans ?_
    have := Finset.mem_range.mp hj
    omega
  · conv_lhs => rw [as_sum_range_C_mul_X_pow g]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hy j, C_mul, mul_assoc]

theorem mem_filtration_iff_exists_degree_le (Y : Finset R) (N : ℕ) (z : A0 R Y) :
    z ∈ PoleOrderFiltrationStep R Y N ↔ ∃ g : R[X], g.natDegree ≤ N * (Y.card + 2) ∧
      z * algebraMap R[X] (A0 R Y) (PuncturePolynomial R Y) ^ N = algebraMap R[X] (A0 R Y) g := by
  constructor
  · intro hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, hj, hx⟩ := hx
      exact ⟨X ^ j, (natDegree_X_pow_le j).trans hj, by rw [map_pow]; exact hx⟩
    | zero => exact ⟨0, by simp, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨g1, h1, e1⟩ := hx
      obtain ⟨g2, h2, e2⟩ := hy
      exact ⟨g1 + g2, (natDegree_add_le _ _).trans (max_le h1 h2), by rw [add_mul, e1, e2, map_add]⟩
    | smul c x _ hx =>
      obtain ⟨g1, h1, e1⟩ := hx
      refine ⟨C c * g1, (natDegree_C_mul_le _ _).trans h1, ?_⟩
      rw [Algebra.smul_def, mul_assoc, e1, map_mul]
      rfl
  · rintro ⟨g, hg, e⟩
    obtain ⟨u, hu⟩ := (isUnit_algebraMap_EE Y).pow N
    have hz : z = algebraMap R[X] (A0 R Y) g * (↑u⁻¹ : A0 R Y) := by
      rw [← e, mul_assoc, ← hu, Units.mul_inv, mul_one]
    rw [hz, as_sum_range_C_mul_X_pow' g (Nat.lt_succ_of_le hg), map_sum, Finset.sum_mul]
    refine Submodule.sum_mem _ (fun j hj => ?_)
    have hj' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have : algebraMap R[X] (A0 R Y) (C (g.coeff j) * X ^ j) * (↑u⁻¹ : A0 R Y) =
        g.coeff j • (yA R Y ^ j * (↑u⁻¹ : A0 R Y)) := by
      rw [Algebra.smul_def, map_mul, map_pow, mul_assoc]
      rfl
    rw [this]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj', ?_⟩)
    show yA R Y ^ j * ↑u⁻¹ * algebraMap R[X] (A0 R Y) (PuncturePolynomial R Y) ^ N = yA R Y ^ j
    rw [mul_assoc, ← hu, Units.inv_mul, mul_one]

theorem rho_ker (φ : R →+* R') (Y : Finset R) (hinj : Set.InjOn φ Y) (π : R)
    (hker : ∀ x, φ x = 0 → ∃ y, x = π * y) (c : A0 R Y) (hc : rho φ Y hinj c = 0) :
    ∃ c', c = algebraMap R[X] (A0 R Y) (C π) * c' := by
  obtain ⟨n, g, hg⟩ := IsLocalization.Away.surj (PuncturePolynomial R Y) c
  have h1 := congrArg (rho φ Y hinj) hg
  rw [map_mul, hc, zero_mul, rho_alg] at h1
  have h2 : g.map φ = 0 := alg_inj _ (by rw [← h1, map_zero])
  obtain ⟨h, -, hh⟩ := ker_poly φ π hker g h2
  obtain ⟨u, hu⟩ := (isUnit_algebraMap_EE Y).pow n
  refine ⟨algebraMap R[X] (A0 R Y) h * ↑u⁻¹, ?_⟩
  rw [← mul_assoc, ← map_mul, ← hh, ← hg, ← hu, mul_assoc, Units.mul_inv, mul_one]

theorem exists_eq_C_mul_of_mem_filtration_of_rho_eq_zero (φ : R →+* R') (Y : Finset R) (hinj : Set.InjOn φ Y) (π : R)
    (hker : ∀ x, φ x = 0 → ∃ y, x = π * y) (N : ℕ) (c : A0 R Y) (hcN : c ∈ PoleOrderFiltrationStep R Y N)
    (hc : rho φ Y hinj c = 0) :
    ∃ c' ∈ PoleOrderFiltrationStep R Y N, c = algebraMap R[X] (A0 R Y) (C π) * c' := by
  obtain ⟨g, hgd, hg⟩ := (mem_filtration_iff_exists_degree_le Y N c).mp hcN
  have h1 := congrArg (rho φ Y hinj) hg
  rw [map_mul, hc, zero_mul, rho_alg] at h1
  have h2 : g.map φ = 0 := alg_inj _ (by rw [← h1, map_zero])
  obtain ⟨h, hhd, hh⟩ := ker_poly φ π hker g h2
  obtain ⟨u, hu⟩ := (isUnit_algebraMap_EE Y).pow N
  refine ⟨algebraMap R[X] (A0 R Y) h * ↑u⁻¹, (mem_filtration_iff_exists_degree_le Y N _).mpr ⟨h, hhd.trans hgd, ?_⟩, ?_⟩
  · rw [← hu, mul_assoc, Units.inv_mul, mul_one]
  · rw [← mul_assoc, ← map_mul, ← hh, ← hg, ← hu, mul_assoc, Units.mul_inv, mul_one]

theorem rho_puncturePolynomial (φ : R →+* R') (Y : Finset R) (hinj : Set.InjOn φ Y) :
    rho φ Y hinj (algebraMap R[X] (A0 R Y) (PuncturePolynomial R Y)) = algebraMap R'[X] (A0 R' (Y.image φ)) (PuncturePolynomial R' (Y.image φ)) := by
  rw [rho_alg, map_EE_eq_EE_image φ Y hinj]

theorem rho_mem_filtration (φ : R →+* R') (Y : Finset R) (hinj : Set.InjOn φ Y) (N : ℕ) (z : A0 R Y)
    (hz : z ∈ PoleOrderFiltrationStep R Y N) : rho φ Y hinj z ∈ PoleOrderFiltrationStep R' (Y.image φ) N := by
  obtain ⟨g, hgd, hg⟩ := (mem_filtration_iff_exists_degree_le Y N z).mp hz
  refine (mem_filtration_iff_exists_degree_le _ N _).mpr ⟨g.map φ, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj]; exact (natDegree_map_le).trans hgd
  · rw [← rho_puncturePolynomial φ Y hinj, ← map_pow, ← map_mul, hg, rho_alg]

theorem exists_mem_filtration_rho_eq (φ : R →+* R') (hsurj : Function.Surjective φ) (Y : Finset R)
    (hinj : Set.InjOn φ Y) (N : ℕ) (z' : A0 R' (Y.image φ)) (hz : z' ∈ PoleOrderFiltrationStep R' (Y.image φ) N) :
    ∃ z ∈ PoleOrderFiltrationStep R Y N, rho φ Y hinj z = z' := by
  obtain ⟨g', hgd, hg⟩ := (mem_filtration_iff_exists_degree_le _ N z').mp hz
  rw [Finset.card_image_of_injOn hinj] at hgd
  choose l hl using hsurj
  set g : R[X] := ∑ j ∈ Finset.range (N * (Y.card + 2) + 1), C (l (g'.coeff j)) * X ^ j with hgdef
  have hgm : g.map φ = g' := by
    rw [hgdef, Polynomial.map_sum]
    conv_rhs => rw [as_sum_range_C_mul_X_pow' g' (Nat.lt_succ_of_le hgd)]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Polynomial.map_mul, map_C, hl, Polynomial.map_pow, map_X]
  have hgd' : g.natDegree ≤ N * (Y.card + 2) := by
    apply natDegree_sum_le_of_forall_le
    intro j hj
    refine (natDegree_C_mul_X_pow_le _ _).trans ?_
    have := Finset.mem_range.mp hj
    omega
  obtain ⟨u, hu⟩ := (isUnit_algebraMap_EE Y).pow N
  have hzm : algebraMap R[X] (A0 R Y) g * ↑u⁻¹ ∈ PoleOrderFiltrationStep R Y N :=
    (mem_filtration_iff_exists_degree_le Y N _).mpr ⟨g, hgd', by rw [← hu, mul_assoc, Units.inv_mul, mul_one]⟩
  refine ⟨_, hzm, ?_⟩
  have hU : IsUnit (algebraMap R'[X] (A0 R' (Y.image φ)) (PuncturePolynomial R' (Y.image φ)) ^ N) := (isUnit_algebraMap_EE _).pow N
  apply hU.mul_right_cancel
  rw [hg, ← rho_puncturePolynomial φ Y hinj, ← map_pow, ← map_mul, ← hu, mul_assoc, Units.inv_mul, mul_one, rho_alg, hgm]

theorem rho_C (φ : R →+* R') (Y : Finset R) (hinj : Set.InjOn φ Y) (c : R) :
    rho φ Y hinj (algebraMap R[X] (A0 R Y) (C c)) = algebraMap R'[X] (A0 R' (Y.image φ)) (C (φ c)) := by
  rw [rho_alg, map_C]

theorem rho_y (φ : R →+* R') (Y : Finset R) (hinj : Set.InjOn φ Y) :
    rho φ Y hinj (yA R Y) = yA R' (Y.image φ) := by
  rw [rho_alg, map_X]

end RedFiltB
end G
end PadicSections
