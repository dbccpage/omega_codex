import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeRationality.Defs
import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeFunctionalEquation.PrincipalDivisorValues

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem divisor_deg_zero₄ : (0 : B.HDiv ka K).deg = 0 := by simp [B.HDiv.deg]

theorem isUnitAtAllPlaces_one : IsUnitAtAllPlaces (1 : Ide ka K) := fun v => by simp

theorem conductor_eq_empty_of_trivial_on_degree_zero {R : Type} [CommMonoid R] (pi : B.HPlace ka K → Kˣ) (M : Finset (B.HPlace ka K))
    (ch : Ide ka K →* Rˣ)
    (hdeg : ∀ (E : B.HDiv ka K) (u : Ide ka K), E.deg = 0 → IsUnitAtAllPlaces u → ch (piE pi E * u) = 1) :
    HeckeConductorPlaces M ch = ∅ := by
  unfold HeckeConductorPlaces
  rw [Finset.filter_eq_empty_iff]
  rintro v - ⟨x, hx, hne⟩
  apply hne
  have hu : IsUnitAtAllPlaces x := by
    intro w
    by_cases h : w = v
    · subst h; exact hx.2
    · rw [hx.1 w h]; simp
  have := hdeg 0 x divisor_deg_zero₄ hu
  rwa [piE_map_zero, one_mul] at this

theorem idele_mul_inv_uniformizerIdele_unit (pi : B.HPlace ka K → Kˣ) (hpi : ∀ V, B.IsUnif V (pi V : K)) {x : Ide ka K}
    {D : B.HDiv ka K} (hx : IsIdDiv x D) : IsUnitAtAllPlaces (x * (piE pi D)⁻¹) := by
  intro v
  have h1 := hx v (pi v) (hpi v)
  have h0 : v.1.valuation ((pi v : Kˣ) : K) ≠ 0 := (Valuation.ne_zero_iff _).2 (Units.ne_zero _)
  change v.1.valuation (((x : B.HPlace ka K → Kˣ) v * ((pi v) ^ D v)⁻¹ : Kˣ) : K) = 1
  rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val, map_mul, map_inv₀,
    map_zpow₀, h1, mul_inv_cancel₀ (zpow_ne_zero _ h0)]

theorem character_eq_zpow_deg_of_trivial_on_degree_zero {R : Type} [CommGroup R] (pi : B.HPlace ka K → Kˣ)
    (hpi : ∀ V, B.IsUnif V (pi V : K)) (ch : Ide ka K →* R)
    (hdeg : ∀ (E : B.HDiv ka K) (u : Ide ka K), E.deg = 0 → IsUnitAtAllPlaces u → ch (piE pi E * u) = 1)
    (D1 : B.HDiv ka K) (hD1 : D1.deg = 1) :
    ∀ (x : Ide ka K) (D : B.HDiv ka K), IsIdDiv x D → ch x = ch (piE pi D1) ^ D.deg := by
  intro x D hx
  have hu := idele_mul_inv_uniformizerIdele_unit pi hpi hx
  have hxD : ch x = ch (piE pi D) := by
    have h2 := hdeg 0 _ divisor_deg_zero₄ hu
    rw [piE_map_zero, one_mul, map_mul, map_inv, mul_inv_eq_one] at h2
    exact h2
  let φ : B.HDiv ka K →+ Additive R :=
    { toFun := fun E => Additive.ofMul (ch (piE pi E))
      map_zero' := by simp [piE_map_zero]
      map_add' := fun E E' => by simp [piE_map_add] }
  have hz : ∀ n : ℤ, ch (piE pi (n • D1)) = ch (piE pi D1) ^ n := by
    intro n
    have := congrArg Additive.toMul (map_zsmul φ n D1)
    simpa [φ] using this
  have hd0 : (D - D.deg • D1).deg = 0 := by
    have := map_sub (B.degHom ka K) D (D.deg • D1)
    rw [map_zsmul] at this
    change (D - D.deg • D1).deg = D.deg - D.deg • D1.deg at this
    rw [this, hD1, smul_eq_mul, mul_one, sub_self]
  have h3 := hdeg (D - D.deg • D1) 1 hd0 isUnitAtAllPlaces_one
  rw [mul_one] at h3
  rw [hxD, ← sub_add_cancel D (D.deg • D1), piE_map_add, map_mul, h3, one_mul, hz,
    sub_add_cancel]

theorem Gs_empty_eq_character_piE_neg {l : ℕ} [Fact l.Prime] (ψ : AddChar ka (PadicAlgCl l))
    (om : (B.HPlace ka K → K) →ₗ[ka] ka) (pi : B.HPlace ka K → Kˣ) (K0 : B.HDiv ka K)
    (ch : Ide ka K →* (PadicAlgCl l)ˣ) : HeckeGaussSum₂ ψ om pi K0 ch ∅ = (ch (piE pi (-K0)) : PadicAlgCl l) := by
  have : IsEmpty (↥(∅ : Finset (B.HPlace ka K))) := ⟨fun x => Finset.notMem_empty _ x.2⟩
  unfold HeckeGaussSum₂
  rw [finsum_unique]
  have hf : fD (∅ : Finset (B.HPlace ka K)) = 0 := by simp [fD]
  have hu : ∀ u, residueLiftIdele (∅ : Finset (B.HPlace ka K)) u = 1 := by
    intro u; apply Subtype.ext; funext w; simp [residueLiftIdele]
  have ho : ∀ a : Ide ka K, onF (∅ : Finset (B.HPlace ka K)) a = 0 := by
    intro a; funext w; simp [onF]
  rw [hf, sub_zero, hu, mul_one, ho, map_zero, AddChar.map_zero_eq_one, mul_one]

end FunctionFieldLFunctionRoots
end G
end PadicSections
