import Mathlib
import Gln.AnabelianGeometry.Foundations.Adeles.RealPlaces.FiniteAdeleExtension
noncomputable section
open Classical NumberField TensorProduct
namespace PadicSections.G.HilbertFormsSmallSlope
open PadicSections.G.HilbertFormsHodgeTate hiding G1 IsSmallSlopeEigenform HeckeSemisimplicity
open QuaternionEmbeddingHasseTheta (FiniteAdeles₁₀ IntegralFiniteAdeles₇ ih)
open CuspFormModules (AdelicGLTwo₃ Au mk an lo IsRayCharacter₂)
open CompatibleSystemConstruction (FinitePrime₆ od)

namespace ExtensionExists₂

theorem exists_monoidHom_extend_of_divisible {G K : Type} [CommGroup G] [CommGroup K] (hK : ∀ (x : K) (n : ℕ), 0 < n → ∃ y, y ^ n = x)
    (H : Subgroup G) (f : H →* K) : ∃ e : G →* K, ∀ h : H, e h = f h := by
  let _ : DivisibleBy (Additive K) ℤ := divisibleByOfSMulRightSurj (Additive K) ℤ fun {n} hn x => by
    obtain ⟨y, hy⟩ := hK (Additive.toMul x) n.natAbs (Int.natAbs_pos.mpr hn)
    rcases Int.natAbs_eq n with h | h
    · refine ⟨Additive.ofMul y, ?_⟩
      change Additive.ofMul (y ^ n) = x
      rw [h, zpow_natCast, hy]; rfl
    · refine ⟨Additive.ofMul y⁻¹, ?_⟩
      change Additive.ofMul (y⁻¹ ^ n) = x
      rw [h, inv_zpow', neg_neg, zpow_natCast, hy]; rfl
  have hB : Module.Baer ℤ (Additive K) := Module.Baer.of_divisible (Additive K)
  obtain ⟨g, hg⟩ := hB.extension_property_addMonoidHom (MonoidHom.toAdditive H.subtype)
    (fun x y h => Subtype.val_injective h) (MonoidHom.toAdditive f)
  refine ⟨MonoidHom.toAdditive.symm g, fun h => ?_⟩
  have := DFunLike.congr_fun hg (Additive.ofMul h)
  exact congrArg Additive.toMul this

theorem factor {P Q K : Type} [CommGroup P] [CommGroup Q] [CommGroup K] (hK : ∀ (x : K) (n : ℕ), 0 < n → ∃ y, y ^ n = x)
    (φ : P →* Q) (c : P →* K) (hc : ∀ p, φ p = 1 → c p = 1) : ∃ f : Q →* K, ∀ p, f (φ p) = c p := by
  have hk : φ.ker ≤ c.ker := fun p hp => hc p hp
  let c' : φ.range →* K := (QuotientGroup.lift φ.ker c hk).comp (QuotientGroup.quotientKerEquivRange φ).symm.toMonoidHom
  obtain ⟨f, hf⟩ := exists_monoidHom_extend_of_divisible hK φ.range c'
  refine ⟨f, fun p => ?_⟩
  have e1 : (QuotientGroup.quotientKerEquivRange φ).symm ⟨φ p, p, rfl⟩ = (p : P ⧸ φ.ker) := by
    rw [MulEquiv.symm_apply_eq]; rfl
  rw [hf ⟨φ p, p, rfl⟩]
  simp only [c', MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply, e1, QuotientGroup.lift_mk]

theorem ge1Ext_of : ge1Ext := by
  intro G K P _ _ _ R B χ ι a b hK hR hR2 hab t1 t2
  obtain ⟨r, hr⟩ := exists_monoidHom_extend_of_divisible (K := R) (fun x n hn => by
      obtain ⟨y, hy, h⟩ := hR x x.2 n hn; exact ⟨⟨y, hy⟩, Subtype.ext (by simpa using h)⟩) R (MonoidHom.id R)
  have hr' : ∀ x : K, x ∈ R → ((r x : R) : K) = x := fun x hx => by
    have := hr ⟨x, hx⟩; simp at this; rw [this]
  obtain ⟨e1, he1⟩ := exists_monoidHom_extend_of_divisible hK B b
  obtain ⟨f, hf⟩ := factor hK ((QuotientGroup.mk' B).comp ι) (a / e1.comp ι) (fun p hp => by
    have hpB : ι p ∈ B := (QuotientGroup.eq_one_iff _).mp hp
    simp only [MonoidHom.div_apply, MonoidHom.coe_comp, Function.comp_apply]
    rw [hab p hpB, ← he1 ⟨ι p, hpB⟩, div_self'])
  let e2 : G →* K := e1 * f.comp (QuotientGroup.mk' B)
  have he2P : ∀ p, e2 (ι p) = a p := fun p => by
    have := hf p
    simp only [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.div_apply] at this
    simp only [e2, MonoidHom.mul_apply, MonoidHom.coe_comp, Function.comp_apply, this]
    exact mul_div_cancel _ _
  have he2B : ∀ g : B, e2 g = b g := fun g => by
    have h1 : (QuotientGroup.mk' B) (g : G) = 1 := (QuotientGroup.eq_one_iff _).mpr g.2
    simp only [e2, MonoidHom.mul_apply, MonoidHom.coe_comp, Function.comp_apply, he1, h1, map_one, mul_one]
  let ψ : G →* K := χ / e2 ^ 2
  let δ : G →* K := ψ / (R.subtype.comp r).comp ψ
  have hrr : ∀ x : K, r ((r x : R) : K) = r x := fun x => Subtype.ext (hr' _ (r x).2)
  have hδr : ∀ g, r (δ g) = 1 := fun g => by
    simp only [δ, MonoidHom.div_apply, MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype, map_div, hrr, div_self']
  have hψP : ∀ p, ψ (ι p) = 1 := fun p => by
    simp only [ψ, MonoidHom.div_apply, MonoidHom.pow_apply, he2P, t1, div_self']
  have hψB : ∀ g : B, ψ g = 1 := fun g => by
    simp only [ψ, MonoidHom.div_apply, MonoidHom.pow_apply, he2B, t2, div_self']
  have hex : ∀ g, ∃ y : K, r y = 1 ∧ y ^ 2 = δ g := fun g => by
    obtain ⟨x, hx⟩ := hK (δ g) 2 (by norm_num)
    refine ⟨x * ((r x : R) : K)⁻¹, ?_, ?_⟩
    · rw [map_mul, map_inv, hrr, mul_inv_cancel]
    · have h1 : ((r x : R) : K) ^ 2 = 1 := by
        rw [← Subgroup.coe_pow, ← map_pow, hx, hδr]; rfl
      rw [mul_pow, inv_pow, h1, inv_one, mul_one, hx]
  have huniq : ∀ y y' : K, r y = 1 → r y' = 1 → y ^ 2 = y' ^ 2 → y = y' := fun y y' hy hy' h => by
    have h2 : (y / y') ^ 2 = 1 := by rw [div_pow, h, div_self']
    have hm := hR2 _ h2
    have h3 := hr' _ hm
    rw [map_div, hy, hy', div_self'] at h3
    exact div_eq_one.mp (by rw [← h3]; rfl)
  let s : G →* K := MonoidHom.mk' (fun g => (hex g).choose) (fun g h => by
    apply huniq _ _ (hex _).choose_spec.1 (by rw [map_mul, (hex g).choose_spec.1, (hex h).choose_spec.1, mul_one])
    rw [(hex _).choose_spec.2, mul_pow, (hex g).choose_spec.2, (hex h).choose_spec.2, map_mul])
  have hs1 : ∀ g, δ g = 1 → s g = 1 := fun g hg => huniq _ _ (hex g).choose_spec.1 (map_one r)
    (by show (hex g).choose ^ 2 = 1 ^ 2; rw [(hex g).choose_spec.2, hg, one_pow])
  have hδP : ∀ p, δ (ι p) = 1 := fun p => by
    simp only [δ, MonoidHom.div_apply, MonoidHom.coe_comp, Function.comp_apply, hψP, map_one, Subgroup.coe_subtype,
      OneMemClass.coe_one, div_one]
  have hδB : ∀ g : B, δ g = 1 := fun g => by
    simp only [δ, MonoidHom.div_apply, MonoidHom.coe_comp, Function.comp_apply, hψB, map_one, Subgroup.coe_subtype,
      OneMemClass.coe_one, div_one]
  refine ⟨e2 * s, fun p => ?_, fun g => ?_, fun g => ?_⟩
  · rw [MonoidHom.mul_apply, he2P, hs1 _ (hδP p), mul_one]
  · rw [MonoidHom.mul_apply, he2B, hs1 _ (hδB g), mul_one]
  · have h1 : s g ^ 2 = δ g := (hex g).choose_spec.2
    have h2 : χ g * ((e2 * s) g ^ 2)⁻¹ = ((r (ψ g) : R) : K) := by
      rw [MonoidHom.mul_apply, mul_pow, h1]
      have hl : ∀ x u z : K, x * (u * (x / u / z))⁻¹ = z := fun x u z => by
        rw [div_div, ← mul_div_assoc, mul_div_mul_left_eq_div, inv_div, mul_div_cancel]
      exact hl _ _ _
    rw [h2]; exact (r (ψ g)).2

end ExtensionExists₂
end PadicSections.G.HilbertFormsSmallSlope
