import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineGroupQuotient.AutomorphismRestriction

namespace AbsoluteGrothendieck.LocalLinesDensityOne.LineGroupQuotient
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.LocalLinesDensityOne
open scoped IntermediateField
noncomputable section
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {pr : E →* AbsGaloisGroup₂ k} {ι : Kb k →+* Qb p} {N : Subgroup E} {KK : Type} [Field KK]
  [Algebra (Qb p) KK] {ac : Gam pr p ι →* RingAut KK} {t : KK} {m : ℕ} {x : Fin (m + 3) → E}
  {y : Fin (m + 2) → ℚ_[p]}
variable {Ω : Type} [Field Ω] [Algebra KK Ω] [IsAlgClosure KK Ω] [Algebra ℚ_[p] Ω] [Algebra (Qb p) Ω]
  [IsScalarTower ℚ_[p] (Qb p) Ω] [IsScalarTower (Qb p) KK Ω] [Algebra (RatFunc ℚ_[p]) Ω]
  [IsScalarTower ℚ_[p] (RatFunc ℚ_[p]) Ω]
variable [CompactSpace E]

def lineAutGroupElement (hT : IsGaloisFieldOverLine pr x p ι N ac t y) (hc : Continuous pr) (hs : Function.Surjective (prG pr p ι))
    (hX : algebraMap (RatFunc ℚ_[p]) Ω RatFunc.X = algebraMap KK Ω t) (γ : Ω ≃ₐ[RatFunc ℚ_[p]] Ω) :
    Gam pr p ι :=
  Classical.choose (exists_action_eq_restriction hT hc hs hX γ)

section
variable (hT : IsGaloisFieldOverLine pr x p ι N ac t y) (hc : Continuous pr) (hs : Function.Surjective (prG pr p ι))
  (hX : algebraMap (RatFunc ℚ_[p]) Ω RatFunc.X = algebraMap KK Ω t)

theorem lineAutGroupElement_spec (γ : Ω ≃ₐ[RatFunc ℚ_[p]] Ω) (z : KK) :
    γ (algebraMap KK Ω z) = algebraMap KK Ω (ac (lineAutGroupElement hT hc hs hX γ) z) :=
  Classical.choose_spec (exists_action_eq_restriction hT hc hs hX γ) z

def lnF (γ : Ω ≃ₐ[RatFunc ℚ_[p]] Ω) : E ⧸ N := (((lineAutGroupElement hT hc hs hX γ : Gam pr p ι) : E × padicAbsGaloisGroup p).1 : E ⧸ N)

theorem lineAutGroupElement_snd_eq_and_quotient_eq (γ : Ω ≃ₐ[RatFunc ℚ_[p]] Ω) (g : Gam pr p ι)
    (h : ∀ z : KK, γ (algebraMap KK Ω z) = algebraMap KK Ω (ac g z)) :
    ((lineAutGroupElement hT hc hs hX γ : Gam pr p ι) : E × padicAbsGaloisGroup p).2 = (g : E × padicAbsGaloisGroup p).2 ∧
      lnF hT hc hs hX γ = ((g : E × padicAbsGaloisGroup p).1 : E ⧸ N) :=
  snd_eq_and_mk_fst_eq_of_action hT fun z ↦ (algebraMap KK Ω).injective (by rw [← lineAutGroupElement_spec, h])

variable [N.Normal]

def lineGroupToQuotient : (Ω ≃ₐ[RatFunc ℚ_[p]] Ω) →* E ⧸ N where
  toFun := lnF hT hc hs hX
  map_one' := by
    rw [(lineAutGroupElement_snd_eq_and_quotient_eq hT hc hs hX 1 1 fun z ↦ by rw [map_one]; rfl).2]
    rfl
  map_mul' γ1 γ2 := by
    rw [(lineAutGroupElement_snd_eq_and_quotient_eq hT hc hs hX (γ1 * γ2) (lineAutGroupElement hT hc hs hX γ1 * lineAutGroupElement hT hc hs hX γ2) fun z ↦ ?_).2]
    · rfl
    · rw [AlgEquiv.mul_apply, lineAutGroupElement_spec hT hc hs hX γ2, lineAutGroupElement_spec hT hc hs hX γ1, map_mul]
      rfl

theorem lineGroupToQuotient_apply (γ : Ω ≃ₐ[RatFunc ℚ_[p]] Ω) :
    lineGroupToQuotient hT hc hs hX γ = (((lineAutGroupElement hT hc hs hX γ : Gam pr p ι) : E × padicAbsGaloisGroup p).1 : E ⧸ N) := rfl

theorem lineGroupToQuotient_compatible_constants (hN : N ≤ pr.ker) (γ : Ω ≃ₐ[RatFunc ℚ_[p]] Ω) (e : E) (he : lineGroupToQuotient hT hc hs hX γ = (e : E ⧸ N))
    (z : Kb k) : ((algebraMap (Qb p) Ω).comp ι) (pr e z) = γ (((algebraMap (Qb p) Ω).comp ι) z) := by
  have h1 : pr e = pr ((lineAutGroupElement hT hc hs hX γ : Gam pr p ι) : E × padicAbsGaloisGroup p).1 := by
    have h2 : (((lineAutGroupElement hT hc hs hX γ : Gam pr p ι) : E × padicAbsGaloisGroup p).1 : E ⧸ N) = e := he
    rw [QuotientGroup.eq] at h2
    have h3 := hN h2
    rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at h3
    exact h3.symm
  simp only [RingHom.comp_apply]
  rw [h1, (lineAutGroupElement hT hc hs hX γ).prop z, IsScalarTower.algebraMap_apply (Qb p) KK Ω,
    IsScalarTower.algebraMap_apply (Qb p) KK Ω, lineAutGroupElement_spec hT hc hs hX γ, hT.semi]

end
end
end AbsoluteGrothendieck.LocalLinesDensityOne.LineGroupQuotient
