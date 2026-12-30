import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.Statement
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Defs

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

open B HR

theorem character_ext_of_marked_elements (hP4 : kummerCharactersOfPuncturedLine) {k' : Type} [Field k'] [IsAlgClosed k'] (l : ℕ)
    [Fact l.Prime] (hl0 : (l : k') ≠ 0) (n : ℕ) (hn : 3 ≤ n) (a : Fin n → Option k')
    (ha : PtNorm a) (y : {i : Fin n // i.1 ≠ 2} → MarkedLineGaloisGroup l a)
    (hy : ∀ i, ∃ W : towerPlace k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l (ptS a),
      twOverSet k' (RatFunc k') {V | OverPt (a i.1) V} _ W.1 ∧ ∃ g : MarkedLineGaloisGroup l a,
      g * y i * g⁻¹ ∈ twStab W ∧
      (Subgroup.zpowers (g * y i * g⁻¹)).topologicalClosure = twStab W)
    (χ₁ χ₂ : CgChar l (⊤ : Subgroup (MarkedLineGaloisGroup l a)))
    (h : ∀ i, χ₁.1 ⟨y i, Subgroup.mem_top _⟩ = χ₂.1 ⟨y i, Subgroup.mem_top _⟩) : χ₁ = χ₂ := by
  obtain ⟨ζ, r, ch, -, -, -, -, -, -, hcomb, hst⟩ := hP4 k' l hl0 n hn a ha
  let ι : MarkedLineGaloisGroup l a →* (⊤ : Subgroup (MarkedLineGaloisGroup l a)) :=
    { toFun := fun σ => ⟨σ, Subgroup.mem_top σ⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hι : Continuous ι := continuous_id.subtype_mk _
  let χ : MarkedLineGaloisGroup l a →* Multiplicative (ZMod l) := (χ₁.1 * χ₂.1⁻¹).comp ι
  have hχo : IsOpen (χ.ker : Set (MarkedLineGaloisGroup l a)) := by
    have h1 : IsOpen ((((χ₁.1.ker ⊓ χ₂.1.ker : Subgroup (⊤ : Subgroup (MarkedLineGaloisGroup l a))))) :
        Set (⊤ : Subgroup (MarkedLineGaloisGroup l a))) := by
      rw [Subgroup.coe_inf]; exact χ₁.2.inter χ₂.2
    have h2 : IsOpen ((((χ₁.1.ker ⊓ χ₂.1.ker).comap ι : Subgroup (MarkedLineGaloisGroup l a))) : Set (MarkedLineGaloisGroup l a)) :=
      h1.preimage hι
    refine Subgroup.isOpen_mono (H₁ := (χ₁.1.ker ⊓ χ₂.1.ker).comap ι) ?_ h2
    intro x hx
    simp only [Subgroup.mem_comap, Subgroup.mem_inf, MonoidHom.mem_ker] at hx
    simp [χ, MonoidHom.mem_ker, hx.1, hx.2]
  obtain ⟨v, hv⟩ := hcomb χ hχo
  have hv0 : ∀ i, v i = 0 := by
    intro i
    obtain ⟨W, hW, g, hσ, hgen⟩ := hy i
    obtain ⟨e, he, -, hu⟩ := hst i.1 W hW _ hσ
    have hunit : IsUnit e := hu.mpr hgen
    have hχy : χ (g * y i * g⁻¹) = 1 := by
      rw [map_mul, map_mul, map_inv, mul_comm (χ g), mul_assoc, mul_inv_cancel, mul_one]
      show χ₁.1 (ι (y i)) * (χ₂.1 (ι (y i)))⁻¹ = 1
      have := h i
      change χ₁.1 (ι (y i)) = χ₂.1 (ι (y i)) at this
      rw [this, mul_inv_cancel]
    have hs := hv (g * y i * g⁻¹)
    rw [hχy] at hs
    simp only [toAdd_one] at hs
    have hsum : ∑ i', v i' * PadicInt.toZMod (Multiplicative.toAdd (ch i' (g * y i * g⁻¹))) =
        v i * PadicInt.toZMod e := by
      rw [Finset.sum_eq_single i]
      · rw [he i]; simp
      · intro b _ hb
        rw [he b]
        have : ¬ (i.1.1 = 2 ∨ b.1 = i.1) := by
          rintro (h2 | h2)
          · exact i.2 h2
          · exact hb (Subtype.ext h2)
        rw [if_neg this]; simp
      · intro hh; exact absurd (Finset.mem_univ i) hh
    rw [hsum] at hs
    have hu' : IsUnit (PadicInt.toZMod e) := hunit.map PadicInt.toZMod
    exact (mul_eq_zero.mp hs.symm).resolve_right hu'.ne_zero
  apply Subtype.ext
  apply MonoidHom.ext
  intro x
  have hx := hv x.1
  simp only [hv0, zero_mul, Finset.sum_const_zero] at hx
  have : χ x.1 = 1 := by
    apply Multiplicative.toAdd.injective; simpa using hx
  have hxx : ι x.1 = x := rfl
  change χ₁.1 (ι x.1) * (χ₂.1 (ι x.1))⁻¹ = 1 at this
  rw [hxx] at this
  exact mul_inv_eq_one.mp this

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
