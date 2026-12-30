import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModel.AffineDilatation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.AffineDilatation.RegularGenerator
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.AffineDilatation.UniversalProperty
section
namespace FermatProofs.S_AffineDilatation_mem_subalgebra_iff_exists_mem_pow

set_option autoImplicit false

universe u

namespace AffineDilatation
p2m_export "AffineDilatation" "subalgebra gen_subset"
namespace PowDescription
p2m_open "AffineDilatation"

variable {A : Type u} [CommRing A]

def den (a : A) (n : ℕ) : Submonoid.powers a := ⟨a ^ n, n, rfl⟩

@[scoped simp] theorem coe_den (a : A) (n : ℕ) : ((den a n : Submonoid.powers a) : A) = a ^ n := rfl

theorem den_add (a : A) (m n : ℕ) : den a (m + n) = den a m * den a n :=
  Subtype.ext (pow_add a m n)

theorem den_zero (a : A) : den a 0 = 1 := Subtype.ext (pow_zero a)

theorem den_one (a : A) : den a 1 = ⟨a, Submonoid.mem_powers a⟩ := Subtype.ext (pow_one a)

noncomputable def frac (a : A) (n : ℕ) (g : A) : Localization.Away a :=
  IsLocalization.mk' (Localization.Away a) g (den a n)

theorem frac_zero_right (a : A) (g : A) : frac a 0 g = algebraMap A (Localization.Away a) g := by
  rw [frac, den_zero, IsLocalization.mk'_one]

theorem frac_eq_mul (a : A) (n : ℕ) (g : A) :
    frac a n g = algebraMap A (Localization.Away a) g * frac a n 1 :=
  IsLocalization.mk'_eq_mul_mk'_one g (den a n)

theorem frac_add_num (a : A) (n : ℕ) (g h : A) :
    frac a n (g + h) = frac a n g + frac a n h := by
  rw [frac_eq_mul, map_add, add_mul, ← frac_eq_mul, ← frac_eq_mul]

theorem frac_add (a : A) (m n : ℕ) (g h : A) :
    frac a m g + frac a n h = frac a (m + n) (g * a ^ n + h * a ^ m) := by
  rw [frac, frac, frac, ← IsLocalization.mk'_add, den_add]
  rfl

theorem frac_mul (a : A) (m n : ℕ) (g h : A) :
    frac a m g * frac a n h = frac a (m + n) (g * h) := by
  rw [frac, frac, frac, ← IsLocalization.mk'_mul, den_add]

theorem frac_mem_of_mem_pow (I : Ideal A) (a : A) :
    ∀ (n : ℕ) (g : A), g ∈ I ^ n → frac a n g ∈ subalgebra I a := by
  intro n
  induction n with
  | zero =>
      intro g _
      rw [frac_zero_right]
      exact Subalgebra.algebraMap_mem _ g
  | succ n ih =>
      intro g hg
      rw [pow_succ] at hg
      refine Submodule.mul_induction_on hg ?_ ?_
      · intro x hx y hy
        rw [← frac_mul]
        refine Subalgebra.mul_mem _ (ih x hx) ?_
        rw [frac, den_one]
        exact gen_subset I a ⟨y, hy, rfl⟩
      · intro x y hx hy
        rw [frac_add_num]
        exact Subalgebra.add_mem _ hx hy

theorem exists_pow_of_mem (I : Ideal A) (a : A) (ha : a ∈ I) (x : Localization.Away a)
    (hx : x ∈ subalgebra I a) : ∃ n : ℕ, ∃ g ∈ I ^ n, frac a n g = x := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
      obtain ⟨g, hg, rfl⟩ := hx
      refine ⟨1, g, by simpa using hg, ?_⟩
      rw [frac, den_one]
  | algebraMap r =>
      exact ⟨0, r, by simp, frac_zero_right a r⟩
  | add x y _ _ ihx ihy =>
      obtain ⟨m, g, hg, rfl⟩ := ihx
      obtain ⟨n, h, hh, rfl⟩ := ihy
      refine ⟨m + n, g * a ^ n + h * a ^ m, ?_, (frac_add a m n g h).symm⟩
      refine Ideal.add_mem _ ?_ ?_
      · rw [pow_add]; exact Ideal.mul_mem_mul hg (Ideal.pow_mem_pow ha n)
      · rw [add_comm, pow_add]; exact Ideal.mul_mem_mul hh (Ideal.pow_mem_pow ha m)
  | mul x y _ _ ihx ihy =>
      obtain ⟨m, g, hg, rfl⟩ := ihx
      obtain ⟨n, h, hh, rfl⟩ := ihy
      refine ⟨m + n, g * h, ?_, (frac_mul a m n g h).symm⟩
      rw [pow_add]; exact Ideal.mul_mem_mul hg hh

end AffineDilatation.PowDescription
p2m_reactivate "FermatProofs.S_AffineDilatation_mem_subalgebra_iff_exists_mem_pow.AffineDilatation FermatProofs.S_AffineDilatation_mem_subalgebra_iff_exists_mem_pow.AffineDilatation.PowDescription"
p2m_reactivate "FermatProofs.S_AffineDilatation_mem_subalgebra_iff_exists_mem_pow.AffineDilatation"

theorem solution
    {A : Type u} [CommRing A] (I : Ideal A) (a : A) (ha : a ∈ I) (x : Localization.Away a) :
    x ∈ AffineDilatation.subalgebra I a ↔
      ∃ (n : ℕ) (g : A), g ∈ I ^ n ∧
        IsLocalization.mk' (Localization.Away a) g (⟨a ^ n, n, rfl⟩ : Submonoid.powers a) = x :=
  ⟨fun hx => by
    obtain ⟨n, g, hg, hgx⟩ := AffineDilatation.PowDescription.exists_pow_of_mem I a ha x hx
    exact ⟨n, g, hg, hgx⟩,
   fun ⟨n, g, hg, hx⟩ => hx ▸ AffineDilatation.PowDescription.frac_mem_of_mem_pow I a n g hg⟩
end S_AffineDilatation_mem_subalgebra_iff_exists_mem_pow
end FermatProofs
end
section

set_option autoImplicit false

universe u

theorem AffineDilatation.mem_subalgebra_iff_exists_mem_pow
    {A : Type u} [CommRing A] (I : Ideal A) (a : A) (ha : a ∈ I) (x : Localization.Away a) :
    x ∈ AffineDilatation.subalgebra I a ↔
      ∃ (n : ℕ) (g : A), g ∈ I ^ n ∧
        IsLocalization.mk' (Localization.Away a) g (⟨a ^ n, n, rfl⟩ : Submonoid.powers a) = x := by p2m_exact_reverting @_root_.FermatProofs.S_AffineDilatation_mem_subalgebra_iff_exists_mem_pow.solution
end
section
namespace FermatProofs.S_AffineDilatation_exists_algHom_isLocalization_map

set_option autoImplicit false

universe u v

namespace AffineDilatation
p2m_export "AffineDilatation" "subalgebra Ring isSMulRegular_and_map_eq_span_singleton nonempty_algHom_and_subsingleton_of_isSMulRegular mem_subalgebra_iff_exists_mem_pow"
namespace DilatationLocalization
p2m_open "AffineDilatation"

p2m_open "AffineDilatation FermatProofs.S_AffineDilatation_exists_algHom_isLocalization_map.AffineDilatation"

variable {A : Type u} [CommRing A] (I : Ideal A) (a : A)
variable (M : Submonoid A) (A' : Type v) [CommRing A'] [Algebra A A'] [IsLocalization M A']

local notation "I'" => Ideal.map (algebraMap A A') I
local notation "a'" => algebraMap A A' a
local notation "D" => AffineDilatation.Ring I a
local notation "D'" => AffineDilatation.Ring (Ideal.map (algebraMap A A') I) (algebraMap A A' a)

omit [IsLocalization M A'] in
theorem mem_map (ha : a ∈ I) : a' ∈ I' := Ideal.mem_map_of_mem _ ha

omit [IsLocalization M A'] in

theorem isSMulRegular_target (ha : a ∈ I) : IsSMulRegular D' a := by
  have h := (AffineDilatation.isSMulRegular_and_map_eq_span_singleton I' a' (mem_map I a A' ha)).1
  intro x y hxy
  apply h
  change a' • x = a' • y
  rw [algebraMap_smul, algebraMap_smul]
  exact hxy

omit [IsLocalization M A'] in
theorem algebraMap_eq_comp : algebraMap A D' = (algebraMap A' D').comp (algebraMap A A') :=
  IsScalarTower.algebraMap_eq A A' D'

omit [IsLocalization M A'] in

theorem map_le_span (ha : a ∈ I) :
    I.map (algebraMap A D') ≤ Ideal.span {algebraMap A D' a} := by
  have h := (AffineDilatation.isSMulRegular_and_map_eq_span_singleton I' a' (mem_map I a A' ha)).2
  rw [algebraMap_eq_comp, ← Ideal.map_map, h]
  rfl

omit [IsLocalization M A'] in

theorem nonempty_algHom (ha : a ∈ I) : Nonempty (D →ₐ[A] D') :=
  (AffineDilatation.nonempty_algHom_and_subsingleton_of_isSMulRegular I a
    (isSMulRegular_target I a A' ha) (map_le_span I a A' ha)).1

omit [IsLocalization M A'] in

theorem pow_smul_eq_of_coe_eq {B : Type v} [CommRing B] (J : Ideal B) (b : B) (n : ℕ) (g : B)
    (x : AffineDilatation.Ring J b)
    (hx : (x : Localization.Away b) =
      IsLocalization.mk' (Localization.Away b) g (⟨b ^ n, n, rfl⟩ : Submonoid.powers b)) :
    b ^ n • x = algebraMap B (AffineDilatation.Ring J b) g := by
  apply Subtype.ext
  change (b ^ n • x : AffineDilatation.Ring J b).1 = algebraMap B (Localization.Away b) g
  rw [Algebra.smul_def]
  change algebraMap B (Localization.Away b) (b ^ n) * (x : Localization.Away b) = _
  rw [hx, mul_comm]
  exact IsLocalization.mk'_spec (Localization.Away b) g (⟨b ^ n, n, rfl⟩ : Submonoid.powers b)

omit [IsLocalization M A'] in

theorem pow_smul_map_eq (φ : D →ₐ[A] D') (n : ℕ) (g : A) (x : D)
    (hx : (x : Localization.Away a) =
      IsLocalization.mk' (Localization.Away a) g (⟨a ^ n, n, rfl⟩ : Submonoid.powers a)) :
    a ^ n • φ x = algebraMap A D' g := by
  rw [← map_smul, pow_smul_eq_of_coe_eq I a n g x hx, φ.commutes]

omit [IsLocalization M A'] in

theorem isSMulRegular_pow (ha : a ∈ I) (n : ℕ) : IsSMulRegular D' (a ^ n) :=
  IsSMulRegular.pow n (isSMulRegular_target I a A' ha)

private theorem _root_.AffineDilatation.DilatationLocalization.map_units (φ : D →ₐ[A] D') (m : M) :
    IsUnit (φ (algebraMap A D (m : A))) := by
  rw [φ.commutes, algebraMap_eq_comp, RingHom.comp_apply]
  exact (IsLocalization.map_units A' m).map (algebraMap A' D')

p2m_export "AffineDilatation.DilatationLocalization" "map_units"

theorem surj (ha : a ∈ I) (φ : D →ₐ[A] D') (y : D') :
    ∃ (x : D) (m : M), y * φ (algebraMap A D (m : A)) = φ x := by

  obtain ⟨n, g', hg', hy⟩ :=
    (AffineDilatation.mem_subalgebra_iff_exists_mem_pow I' a' (mem_map I a A' ha) y.1).1 y.2
  rw [← Ideal.map_pow] at hg'
  obtain ⟨⟨⟨g₀, hg₀⟩, m⟩, hgm⟩ := (IsLocalization.mem_map_algebraMap_iff M A').1 hg'

  simp only at hgm

  have hx₀ : IsLocalization.mk' (Localization.Away a) g₀ (⟨a ^ n, n, rfl⟩ : Submonoid.powers a) ∈
      AffineDilatation.subalgebra I a :=
    (AffineDilatation.mem_subalgebra_iff_exists_mem_pow I a ha _).2 ⟨n, g₀, hg₀, rfl⟩
  refine ⟨⟨_, hx₀⟩, m, ?_⟩

  apply isSMulRegular_pow I a A' ha n
  change a ^ n • (y * φ (algebraMap A D (m : A))) = a ^ n • φ ⟨_, hx₀⟩
  rw [pow_smul_map_eq I a A' φ n g₀ ⟨_, hx₀⟩ rfl, ← smul_mul_assoc]
  have hy' : a ^ n • y = algebraMap A' D' g' := by
    rw [← algebraMap_smul A' (a ^ n) y, map_pow]
    exact pow_smul_eq_of_coe_eq I' a' n g' y hy.symm
  rw [hy', φ.commutes, algebraMap_eq_comp, RingHom.comp_apply, RingHom.comp_apply, ← map_mul, hgm]

theorem exists_of_eq (ha : a ∈ I) (φ : D →ₐ[A] D') (x₁ x₂ : D) (h : φ x₁ = φ x₂) :
    ∃ c : Algebra.algebraMapSubmonoid D M, (c : D) * x₁ = (c : D) * x₂ := by
  obtain ⟨n₁, g₁, hg₁, hx₁⟩ := (AffineDilatation.mem_subalgebra_iff_exists_mem_pow I a ha x₁.1).1 x₁.2
  obtain ⟨n₂, g₂, hg₂, hx₂⟩ := (AffineDilatation.mem_subalgebra_iff_exists_mem_pow I a ha x₂.1).1 x₂.2

  have h₁ : a ^ (n₁ + n₂) • φ x₁ = algebraMap A D' (a ^ n₂ * g₁) := by
    rw [pow_add, mul_comm, mul_smul, pow_smul_map_eq I a A' φ n₁ g₁ x₁ hx₁.symm, Algebra.smul_def,
      ← map_mul]
  have h₂ : a ^ (n₁ + n₂) • φ x₂ = algebraMap A D' (a ^ n₁ * g₂) := by
    rw [pow_add, mul_smul, pow_smul_map_eq I a A' φ n₂ g₂ x₂ hx₂.symm, Algebra.smul_def, ← map_mul]
  have h12 : algebraMap A D' (a ^ n₂ * g₁) = algebraMap A D' (a ^ n₁ * g₂) := by
    rw [← h₁, ← h₂, h]

  have h12' : algebraMap A' (Localization.Away a') (algebraMap A A' (a ^ n₂ * g₁ - a ^ n₁ * g₂)) = 0 := by
    have := congrArg (fun z : D' => (z : Localization.Away a')) h12
    change algebraMap A (Localization.Away a') (a ^ n₂ * g₁) =
      algebraMap A (Localization.Away a') (a ^ n₁ * g₂) at this
    rw [IsScalarTower.algebraMap_apply A A' (Localization.Away a'),
      IsScalarTower.algebraMap_apply A A' (Localization.Away a') (a ^ n₁ * g₂)] at this
    rw [map_sub, map_sub, this, sub_self]
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers a')
    (Localization.Away a') _).1 h12'

  have hk' : algebraMap A A' (a ^ k * (a ^ n₂ * g₁ - a ^ n₁ * g₂)) = 0 := by
    rw [map_mul, map_pow]; exact hk
  obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff M A' _).1 hk'

  refine ⟨⟨algebraMap A D (m : A), m, m.2, rfl⟩, ?_⟩
  apply Subtype.ext
  change algebraMap A (Localization.Away a) (m : A) * (x₁ : Localization.Away a) =
    algebraMap A (Localization.Away a) (m : A) * (x₂ : Localization.Away a)
  rw [← hx₁, ← hx₂, IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mul_mk'_eq_mk'_of_mul,
    IsLocalization.eq]
  refine ⟨⟨a ^ k, k, rfl⟩, ?_⟩
  simp only
  have hm' := hm
  rw [mul_sub, mul_sub, sub_eq_zero] at hm'

  calc a ^ k * (a ^ n₂ * ((m : A) * g₁)) = (m : A) * (a ^ k * (a ^ n₂ * g₁)) := by ring
    _ = (m : A) * (a ^ k * (a ^ n₁ * g₂)) := hm'
    _ = a ^ k * (a ^ n₁ * ((m : A) * g₂)) := by ring

theorem isLocalization (ha : a ∈ I) (φ : D →ₐ[A] D') :
    @IsLocalization _ _ (Algebra.algebraMapSubmonoid D M) D' _ φ.toRingHom.toAlgebra := by
  letI : Algebra D D' := φ.toRingHom.toAlgebra
  have hφ : ∀ x : D, algebraMap D D' x = φ x := fun _ => rfl
  refine (isLocalization_iff _ _).2 ⟨?_, ?_, ?_⟩
  · rintro ⟨_, m, hm, rfl⟩
    rw [hφ]
    exact map_units I a M A' φ ⟨m, hm⟩
  · intro y
    obtain ⟨x, m, hxm⟩ := surj I a M A' ha φ y
    exact ⟨⟨x, ⟨algebraMap A D (m : A), m, m.2, rfl⟩⟩, by rw [hφ, hφ]; exact hxm⟩
  · intro x₁ x₂ hx
    rw [hφ, hφ] at hx
    exact exists_of_eq I a M A' ha φ x₁ x₂ hx

end AffineDilatation.DilatationLocalization

theorem solution
    {A : Type u} [CommRing A] (I : Ideal A) (a : A) (ha : a ∈ I)
    (M : Submonoid A) (A' : Type v) [CommRing A'] [Algebra A A'] [IsLocalization M A'] :
    ∃ φ : AffineDilatation.Ring I a →ₐ[A]
        AffineDilatation.Ring (I.map (algebraMap A A')) (algebraMap A A' a),
      @IsLocalization _ _ (Algebra.algebraMapSubmonoid (AffineDilatation.Ring I a) M)
        (AffineDilatation.Ring (I.map (algebraMap A A')) (algebraMap A A' a)) _
        φ.toRingHom.toAlgebra := by
  obtain ⟨φ⟩ := AffineDilatation.DilatationLocalization.nonempty_algHom I a A' ha
  exact ⟨φ, AffineDilatation.DilatationLocalization.isLocalization I a M A' ha φ⟩
end S_AffineDilatation_exists_algHom_isLocalization_map
end FermatProofs
end
section

set_option autoImplicit false

universe u v

theorem AffineDilatation.exists_algHom_isLocalization_map
    {A : Type u} [CommRing A] (I : Ideal A) (a : A) (ha : a ∈ I)
    (M : Submonoid A) (A' : Type v) [CommRing A'] [Algebra A A'] [IsLocalization M A'] :
    ∃ φ : AffineDilatation.Ring I a →ₐ[A]
        AffineDilatation.Ring (I.map (algebraMap A A')) (algebraMap A A' a),
      @IsLocalization _ _ (Algebra.algebraMapSubmonoid (AffineDilatation.Ring I a) M)
        (AffineDilatation.Ring (I.map (algebraMap A A')) (algebraMap A A' a)) _
        φ.toRingHom.toAlgebra := by p2m_exact_reverting @_root_.FermatProofs.S_AffineDilatation_exists_algHom_isLocalization_map.solution
end
