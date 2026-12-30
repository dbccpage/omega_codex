import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.IntermediateStatements
namespace AbsoluteGrothendieck.InertiaProjectiveLifting.CentralGaschutzEmbedding
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.InertiaProjectiveLifting
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def fixedUnitsSubgroup (N : Subgroup (padicInertiaSubgroup p)) : Subgroup (PadicAlgebraicClosure p)ˣ where
  carrier := {u | (u : PadicAlgebraicClosure p) ∈ InertiaFixedElements₂ p N}
  mul_mem' := by
    intro a b ha hb σ hσ
    have h1 := ha σ hσ
    have h2 := hb σ hσ
    simp only [Units.val_mul, map_mul, h1, h2]
  one_mem' := by
    intro σ _
    simp
  inv_mem' := by
    intro a ha σ hσ
    have h1 := ha σ hσ
    rw [Units.val_inv_eq_inv_val, map_inv₀, h1]

variable {p}

theorem cen_mem_A {N : Subgroup (padicInertiaSubgroup p)} {u : (PadicAlgebraicClosure p)ˣ} :
    u ∈ fixedUnitsSubgroup p N ↔ (u : PadicAlgebraicClosure p) ∈ InertiaFixedElements₂ p N := Iff.rfl

abbrev kerInAmbient {H : Subgroup (padicInertiaSubgroup p)} {Γ : Type} [Group Γ] (ρ : H →* Γ) :
    Subgroup (padicInertiaSubgroup p) := ρ.ker.map H.subtype

theorem cen_mem_K {H : Subgroup (padicInertiaSubgroup p)} {Γ : Type} [Group Γ] (ρ : H →* Γ)
    (σ : padicInertiaSubgroup p) : σ ∈ kerInAmbient ρ ↔ ∃ n : H, ρ n = 1 ∧ (n : padicInertiaSubgroup p) = σ := by
  simp [kerInAmbient, Subgroup.mem_map, MonoidHom.mem_ker]

theorem mem_fixedField_kerInAmbient_iff {H : Subgroup (padicInertiaSubgroup p)} {Γ : Type} [Group Γ] (ρ : H →* Γ)
    (x : PadicAlgebraicClosure p) : x ∈ InertiaFixedElements₂ p (kerInAmbient ρ) ↔
      ∀ n : H, ρ n = 1 → ((n : padicInertiaSubgroup p) : padicAbsGaloisGroup p) x = x := by
  constructor
  · intro hx n hn
    exact hx _ ((cen_mem_K ρ _).2 ⟨n, hn, rfl⟩)
  · intro hx σ hσ
    obtain ⟨n, hn, rfl⟩ := (cen_mem_K ρ _).1 hσ
    exact hx n hn

theorem cen_mul_apply {H : Subgroup (padicInertiaSubgroup p)} (g h : H) (x : PadicAlgebraicClosure p) :
    (((g * h : H) : padicInertiaSubgroup p) : padicAbsGaloisGroup p) x =
      ((g : padicInertiaSubgroup p) : padicAbsGaloisGroup p) (((h : padicInertiaSubgroup p) : padicAbsGaloisGroup p) x) := rfl

theorem cen_inv_apply {H : Subgroup (padicInertiaSubgroup p)} (g : H) (x : PadicAlgebraicClosure p) :
    (((g⁻¹ : H) : padicInertiaSubgroup p) : padicAbsGaloisGroup p) (((g : padicInertiaSubgroup p) : padicAbsGaloisGroup p) x) = x := by
  rw [← cen_mul_apply, inv_mul_cancel]; rfl

theorem fixedField_kerInAmbient_stable {H : Subgroup (padicInertiaSubgroup p)} {Γ : Type} [Group Γ] (ρ : H →* Γ)
    (h : H) {x : PadicAlgebraicClosure p} (hx : x ∈ InertiaFixedElements₂ p (kerInAmbient ρ)) :
    ((h : padicInertiaSubgroup p) : padicAbsGaloisGroup p) x ∈ InertiaFixedElements₂ p (kerInAmbient ρ) := by
  rw [mem_fixedField_kerInAmbient_iff] at hx ⊢
  intro n hn
  have h1 : ρ (h⁻¹ * n * h) = 1 := by simp [hn]
  have h2 := hx _ h1
  rw [cen_mul_apply, cen_mul_apply] at h2
  have h3 := congrArg (fun y => ((h : padicInertiaSubgroup p) : padicAbsGaloisGroup p) y) h2
  rw [← cen_mul_apply h h⁻¹, mul_inv_cancel] at h3
  exact h3

theorem cen_eq_of_eq {H : Subgroup (padicInertiaSubgroup p)} {Γ : Type} [Group Γ] (ρ : H →* Γ)
    {g h : H} (hgh : ρ g = ρ h) {x : PadicAlgebraicClosure p} (hx : x ∈ InertiaFixedElements₂ p (kerInAmbient ρ)) :
    ((g : padicInertiaSubgroup p) : padicAbsGaloisGroup p) x = ((h : padicInertiaSubgroup p) : padicAbsGaloisGroup p) x := by
  rw [mem_fixedField_kerInAmbient_iff] at hx
  have h1 : ρ (h⁻¹ * g) = 1 := by simp [hgh]
  have h2 := hx _ h1
  rw [cen_mul_apply] at h2
  have h3 := congrArg (fun y => ((h : padicInertiaSubgroup p) : padicAbsGaloisGroup p) y) h2
  rw [← cen_mul_apply h h⁻¹, mul_inv_cancel] at h3
  exact h3

def galoisUnitsMap (σ : padicAbsGaloisGroup p) : (PadicAlgebraicClosure p)ˣ →* (PadicAlgebraicClosure p)ˣ := Units.map (σ : PadicAlgebraicClosure p →* PadicAlgebraicClosure p)

@[simp] theorem galoisUnitsMap_val (σ : padicAbsGaloisGroup p) (u : (PadicAlgebraicClosure p)ˣ) :
    ((galoisUnitsMap σ u : (PadicAlgebraicClosure p)ˣ) : PadicAlgebraicClosure p) = σ (u : PadicAlgebraicClosure p) := rfl

def quotientSmulFixedUnits {H : Subgroup (padicInertiaSubgroup p)} {Γ : Type} [Group Γ] (ρ : H →* Γ)
    (hρ : Function.Surjective ρ) (g : Γ) (u : fixedUnitsSubgroup p (kerInAmbient ρ)) :
    fixedUnitsSubgroup p (kerInAmbient ρ) :=
  ⟨galoisUnitsMap (((Function.surjInv hρ g : H) : padicInertiaSubgroup p) : padicAbsGaloisGroup p) u.1,
    fixedField_kerInAmbient_stable ρ _ u.2⟩

theorem quotientSmulFixedUnits_val {H : Subgroup (padicInertiaSubgroup p)} {Γ : Type} [Group Γ] (ρ : H →* Γ)
    (hρ : Function.Surjective ρ) (h : H) (u : fixedUnitsSubgroup p (kerInAmbient ρ)) :
    (((quotientSmulFixedUnits ρ hρ (ρ h) u : fixedUnitsSubgroup p (kerInAmbient ρ)) : (PadicAlgebraicClosure p)ˣ) : PadicAlgebraicClosure p) =
      ((h : padicInertiaSubgroup p) : padicAbsGaloisGroup p) ((u : (PadicAlgebraicClosure p)ˣ) : PadicAlgebraicClosure p) :=
  cen_eq_of_eq ρ (Function.surjInv_eq hρ (ρ h)) u.2

theorem fixedUnitsSubgroup_ext {N : Subgroup (padicInertiaSubgroup p)} {u v : fixedUnitsSubgroup p N}
    (h : ((u : (PadicAlgebraicClosure p)ˣ) : PadicAlgebraicClosure p) = ((v : (PadicAlgebraicClosure p)ˣ) : PadicAlgebraicClosure p)) : u = v :=
  Subtype.ext (Units.ext h)

@[reducible] def quotientActionFixedUnits {H : Subgroup (padicInertiaSubgroup p)} {Γ : Type} [Group Γ] (ρ : H →* Γ)
    (hρ : Function.Surjective ρ) : MulDistribMulAction Γ (fixedUnitsSubgroup p (kerInAmbient ρ)) where
  smul := quotientSmulFixedUnits ρ hρ
  one_smul := by
    intro u
    apply fixedUnitsSubgroup_ext
    show (((quotientSmulFixedUnits ρ hρ 1 u : fixedUnitsSubgroup p (kerInAmbient ρ)) : (PadicAlgebraicClosure p)ˣ) : PadicAlgebraicClosure p) = _
    rw [← map_one ρ, quotientSmulFixedUnits_val]; rfl
  mul_smul := by
    intro g h u
    apply fixedUnitsSubgroup_ext
    obtain ⟨g, rfl⟩ := hρ g
    obtain ⟨h, rfl⟩ := hρ h
    show (((quotientSmulFixedUnits ρ hρ (ρ g * ρ h) u : fixedUnitsSubgroup p (kerInAmbient ρ)) : (PadicAlgebraicClosure p)ˣ) : PadicAlgebraicClosure p) =
      (((quotientSmulFixedUnits ρ hρ (ρ g) (quotientSmulFixedUnits ρ hρ (ρ h) u) :
        fixedUnitsSubgroup p (kerInAmbient ρ)) : (PadicAlgebraicClosure p)ˣ) : PadicAlgebraicClosure p)
    rw [← map_mul ρ, quotientSmulFixedUnits_val, quotientSmulFixedUnits_val, quotientSmulFixedUnits_val, cen_mul_apply]
  smul_mul := by
    intro g u v
    apply fixedUnitsSubgroup_ext
    obtain ⟨g, rfl⟩ := hρ g
    show (((quotientSmulFixedUnits ρ hρ (ρ g) (u * v) : fixedUnitsSubgroup p (kerInAmbient ρ)) : (PadicAlgebraicClosure p)ˣ) : PadicAlgebraicClosure p) =
      (((quotientSmulFixedUnits ρ hρ (ρ g) u : fixedUnitsSubgroup p (kerInAmbient ρ)) : (PadicAlgebraicClosure p)ˣ) : PadicAlgebraicClosure p) *
      (((quotientSmulFixedUnits ρ hρ (ρ g) v : fixedUnitsSubgroup p (kerInAmbient ρ)) : (PadicAlgebraicClosure p)ˣ) : PadicAlgebraicClosure p)
    rw [quotientSmulFixedUnits_val, quotientSmulFixedUnits_val, quotientSmulFixedUnits_val]
    simp
  smul_one := by
    intro g
    apply fixedUnitsSubgroup_ext
    obtain ⟨g, rfl⟩ := hρ g
    show (((quotientSmulFixedUnits ρ hρ (ρ g) 1 : fixedUnitsSubgroup p (kerInAmbient ρ)) : (PadicAlgebraicClosure p)ˣ) : PadicAlgebraicClosure p) = 1
    rw [quotientSmulFixedUnits_val]
    simp

end
end AbsoluteGrothendieck.InertiaProjectiveLifting.CentralGaschutzEmbedding
