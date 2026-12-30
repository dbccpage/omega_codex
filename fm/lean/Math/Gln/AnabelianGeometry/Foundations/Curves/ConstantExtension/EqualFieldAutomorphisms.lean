import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.BackAndForth

noncomputable section
namespace PadicSections
namespace G

theorem valuationSubring_eq_top_of_comap_eq_top₂ {L E : Type} [Field L] [Field E] [Algebra L E] [Algebra.IsIntegral L E]
    (W : ValuationSubring E) (h : W.comap (algebraMap L E) = ⊤) : W = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hv := Valuation.valuationSubring.integers W.valuation
  have hL : ∀ c : L, algebraMap L E c ∈ W.valuation.valuationSubring := by
    intro c
    rw [W.valuationSubring_valuation]
    have : c ∈ W.comap (algebraMap L E) := h ▸ trivial
    exact this
  let φ : L →+* W.valuation.valuationSubring :=
    (algebraMap L E).codRestrict W.valuation.valuationSubring.toSubring hL
  have hi : IsIntegral W.valuation.valuationSubring x := by
    have := IsIntegral.map_of_comp_eq φ (RingHom.id E) (by ext c; rfl)
      (Algebra.IsIntegral.isIntegral (R := L) x)
    simpa using this
  have := hv.mem_of_integral hi
  rw [Valuation.mem_integer_iff] at this
  exact (W.valuation_le_one_iff x).1 this


theorem exists_algEquiv_restrict_of_normal {L A : Type} [Field L] [Field A] [Algebra L A] {N T : IntermediateField L A}
    (hle : N ≤ T) [Normal L N] (σ : T ≃ₐ[L] T) :
    ∃ τ : N ≃ₐ[L] N, ∀ x : N, ((σ ⟨x, hle x.2⟩ : T) : A) = τ x := by
  let f : N →ₐ[L] A := T.val.comp (σ.toAlgHom.comp (IntermediateField.inclusion hle))
  have hf : f.fieldRange = N := AlgHom.fieldRange_of_normal f
  have hmem : ∀ x : N, f x ∈ N.toSubalgebra := fun x => by
    have h1 : f x ∈ f.fieldRange := AlgHom.mem_fieldRange.2 ⟨x, rfl⟩
    rw [hf] at h1; exact h1
  let g : N →ₐ[L] N := f.codRestrict N.toSubalgebra hmem
  have hinj : Function.Injective g := g.toRingHom.injective
  have hsurj : Function.Surjective g := by
    intro y
    have : (y : A) ∈ f.fieldRange := by rw [hf]; exact y.2
    obtain ⟨x, hx⟩ := AlgHom.mem_fieldRange.1 this
    exact ⟨x, Subtype.ext hx⟩
  exact ⟨AlgEquiv.ofBijective g ⟨hinj, hsurj⟩, fun x => rfl⟩

section
variable {L A : Type} [Field L] [Field A] [Algebra L A] {E F : IntermediateField L A}

def autContinuousMulEquivOfEq (h : E = F) : (E ≃ₐ[L] E) ≃ₜ* (F ≃ₐ[L] F) := by
  subst h; exact ContinuousMulEquiv.refl _

def valuationSubringEquivOfEq (h : E = F) : ValuationSubring E ≃ ValuationSubring F := by
  subst h; exact Equiv.refl _

theorem autContinuousMulEquivOfEq_apply (h : E = F) (g : E ≃ₐ[L] E) (x : E) (y : F) (hxy : (x : A) = y) :
    ((autContinuousMulEquivOfEq h g y : F) : A) = g x := by
  subst h
  obtain rfl : x = y := Subtype.ext hxy
  rfl

theorem autContinuousMulEquivOfEq_symm_apply (h : E = F) (g : F ≃ₐ[L] F) (x : E) (y : F) (hxy : (x : A) = y) :
    (((autContinuousMulEquivOfEq h).symm g x : E) : A) = g y := by
  subst h
  obtain rfl : x = y := Subtype.ext hxy
  rfl

theorem valuationSubringEquivOfEq_mem (h : E = F) (W : ValuationSubring E) (x : E) (y : F) (hxy : (x : A) = y) :
    y ∈ valuationSubringEquivOfEq h W ↔ x ∈ W := by
  subst h
  obtain rfl : x = y := Subtype.ext hxy
  rfl

theorem valuationSubringEquivOfEq_prop (h : E = F) (R : ∀ X : IntermediateField L A, ValuationSubring X → Prop)
    (W : ValuationSubring E) : R E W ↔ R F (valuationSubringEquivOfEq h W) := by
  subst h; rfl

theorem autContinuousMulEquivOfEq_image (h : E = F)
    (P : ∀ X : IntermediateField L A, ValuationSubring X → Set (X ≃ₐ[L] X))
    (W : ValuationSubring E) : autContinuousMulEquivOfEq h '' P E W = P F (valuationSubringEquivOfEq h W) := by
  subst h
  ext g
  constructor
  · rintro ⟨g', hg', rfl⟩; exact hg'
  · intro hg; exact ⟨g, hg, rfl⟩

theorem autContinuousMulEquivOfEq_sub (h : E = F) (Q : ∀ X : IntermediateField L A, Subgroup (X ≃ₐ[L] X) → Prop)
    (H : Subgroup (E ≃ₐ[L] E)) : Q E H ↔ Q F (H.map (autContinuousMulEquivOfEq h).toMulEquiv.toMonoidHom) := by
  subst h
  have : H.map (autContinuousMulEquivOfEq (rfl : E = E)).toMulEquiv.toMonoidHom = H := by
    ext g
    constructor
    · rintro ⟨g', hg', rfl⟩; exact hg'
    · intro hg; exact ⟨g, hg, rfl⟩
  rw [this]

end

end G
end PadicSections
end
