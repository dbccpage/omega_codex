import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.TwistedConjugation.UnramifiedSubgroup

namespace PadicSections
namespace G

variable (p : ℕ) {E A : Type} [Field E] [Field A] [Algebra E A]

theorem isOpenNormalGalois_top : IsOpenNormalGalois (⊤ : Subgroup (GaloisClosureAutGroup E A)) :=
  ⟨inferInstance, ∅, fun _ _ => Subgroup.mem_top _⟩

theorem isOpenNormalGalois_inf {N₁ N₂ : Subgroup (GaloisClosureAutGroup E A)} (h₁ : IsOpenNormalGalois N₁)
    (h₂ : IsOpenNormalGalois N₂) : IsOpenNormalGalois (N₁ ⊓ N₂) := by
  classical
  obtain ⟨hn₁, s₁, hs₁⟩ := h₁
  obtain ⟨hn₂, s₂, hs₂⟩ := h₂
  refine ⟨Subgroup.normal_inf_normal N₁ N₂, s₁ ∪ s₂, fun g hg => ?_⟩
  exact ⟨hs₁ g fun a ha => hg a (Finset.mem_union_left _ ha),
    hs₂ g fun a ha => hg a (Finset.mem_union_right _ ha)⟩

def UnramifiedCharSubgroup (r c : ℕ) (N : Subgroup (GaloisClosureAutGroup E A)) (x : GaloisClosureAutGroup E A) :
    Subgroup (GeometricSpanWith p N x →* Multiplicative (ZMod (r ^ c))) where
  carrier := {ψ | IsUnramifiedCharModPrimePow p r c N x ψ}
  one_mem' := ⟨⟨⊤, isOpenNormalGalois_top, fun _ _ => rfl⟩, fun _ _ _ _ => rfl⟩
  mul_mem' := by
    rintro ψ φ ⟨⟨N₁, h₁, k₁⟩, i₁⟩ ⟨⟨N₂, h₂, k₂⟩, i₂⟩
    refine ⟨⟨N₁ ⊓ N₂, isOpenNormalGalois_inf h₁ h₂, fun h hh => ?_⟩, fun h W hW hi => ?_⟩
    · show ψ h * φ h = 1
      rw [k₁ h hh.1, k₂ h hh.2, one_mul]
    · show ψ h * φ h = 1
      rw [i₁ h W hW hi, i₂ h W hW hi, one_mul]
  inv_mem' := by
    rintro ψ ⟨⟨N₁, h₁, k₁⟩, i₁⟩
    refine ⟨⟨N₁, h₁, fun h hh => ?_⟩, fun h W hW hi => ?_⟩
    · show (ψ h)⁻¹ = 1
      rw [k₁ h hh, inv_one]
    · show (ψ h)⁻¹ = 1
      rw [i₁ h W hW hi, inv_one]

variable {p}

def GeometricSpanConj {N : Subgroup (GaloisClosureAutGroup E A)} {x s : GaloisClosureAutGroup E A}
    (hs : ∀ h : GaloisClosureAutGroup E A, h ∈ GeometricSpanWith p N x ↔ s * h * s⁻¹ ∈ GeometricSpanWith p N x) :
    GeometricSpanWith p N x →* GeometricSpanWith p N x where
  toFun h := ⟨s * h * s⁻¹, (hs h).mp h.2⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [mul_assoc]

def TwistedConjSubOne {N : Subgroup (GaloisClosureAutGroup E A)} {x s : GaloisClosureAutGroup E A}
    (hs : ∀ h : GaloisClosureAutGroup E A, h ∈ GeometricSpanWith p N x ↔ s * h * s⁻¹ ∈ GeometricSpanWith p N x) (n k : ℕ) :
    (GeometricSpanWith p N x →* Multiplicative (ZMod n)) →* (GeometricSpanWith p N x →* Multiplicative (ZMod n)) where
  toFun ψ := (ψ.comp (GeometricSpanConj hs)) ^ k * ψ⁻¹
  map_one' := by ext; simp
  map_mul' a b := by
    ext h
    simp only [MonoidHom.mul_apply, MonoidHom.comp_apply, MonoidHom.pow_apply,
      MonoidHom.inv_apply, mul_pow, mul_inv]
    ac_rfl

theorem twistedConjSubOne_apply {N : Subgroup (GaloisClosureAutGroup E A)} {x s : GaloisClosureAutGroup E A}
    (hs : ∀ h : GaloisClosureAutGroup E A, h ∈ GeometricSpanWith p N x ↔ s * h * s⁻¹ ∈ GeometricSpanWith p N x) (n k : ℕ)
    (ψ : GeometricSpanWith p N x →* Multiplicative (ZMod n)) (h : GeometricSpanWith p N x) :
    TwistedConjSubOne hs n k ψ h = ψ ⟨s * h * s⁻¹, (hs h).mp h.2⟩ ^ k * (ψ h)⁻¹ := rfl

theorem twistedConjSubOne_mem {N : Subgroup (GaloisClosureAutGroup E A)} {x s : GaloisClosureAutGroup E A}
    (hs : ∀ h : GaloisClosureAutGroup E A, h ∈ GeometricSpanWith p N x ↔ s * h * s⁻¹ ∈ GeometricSpanWith p N x) (r c k : ℕ)
    (ψ : GeometricSpanWith p N x →* Multiplicative (ZMod (r ^ c))) (hψ : ψ ∈ UnramifiedCharSubgroup p r c N x) :
    TwistedConjSubOne hs (r ^ c) k ψ ∈ UnramifiedCharSubgroup p r c N x := by
  obtain ⟨⟨N₁, h₁, k₁⟩, i₁⟩ := hψ
  refine ⟨⟨N₁, h₁, fun h hh => ?_⟩, fun h W hW hi => ?_⟩
  · rw [twistedConjSubOne_apply, k₁ h hh, inv_one, mul_one]
    obtain ⟨hn, -⟩ := h₁
    have : s * (h : GaloisClosureAutGroup E A) * s⁻¹ ∈ N₁ := by
      exact hn.conj_mem (h : GaloisClosureAutGroup E A) hh s
    rw [k₁ _ this, one_pow]
  · rw [twistedConjSubOne_apply, i₁ h W hW hi, inv_one, mul_one]
    rw [i₁ ⟨s * h * s⁻¹, (hs h).mp h.2⟩ (ValuationSubringImage s W) (move_ne_top s hW) (isInertiaElement_conj_valuationSubringImage s hi), one_pow]

end G
end PadicSections
