import Gln.AnabelianGeometry.Foundations.TraceFormula.UniversalCocycle.TwistedConjugacy

noncomputable section
namespace PadicSections
namespace G
namespace SemidirectIntRepresentation

section Gen

variable {Q : Type} [Group Q] {a : Q ≃* Q} {R V W : Type} [CommRing R] [AddCommGroup V]
  [Module R V] [AddCommGroup W] [Module R W]

theorem intertwine_of_gen (ρ1 : Representation R (SG Q a) V) (ρ2 : Representation R (SG Q a) W)
    (ε : V →ₗ[R] W)
    (h1 : ∀ q, ε ∘ₗ ρ1 (SemidirectProduct.inl q) = ρ2 (SemidirectProduct.inl q) ∘ₗ ε)
    (h2 : ε ∘ₗ ρ1 (sSig Q a) = ρ2 (sSig Q a) ∘ₗ ε) (g : SG Q a) :
    ε ∘ₗ ρ1 g = ρ2 g ∘ₗ ε := by
  let S : Subgroup (SG Q a) :=
    { carrier := {g | ε ∘ₗ ρ1 g = ρ2 g ∘ₗ ε}
      mul_mem' := by
        intro g h hg hh
        simp only [Set.mem_setOf_eq, map_mul, Module.End.mul_eq_comp] at *
        rw [← LinearMap.comp_assoc, hg, LinearMap.comp_assoc, hh, LinearMap.comp_assoc]
      one_mem' := by
        show ε ∘ₗ ρ1 1 = ρ2 1 ∘ₗ ε
        rw [map_one, map_one]; rfl
      inv_mem' := by
        intro g hg
        simp only [Set.mem_setOf_eq] at *
        have e1 : ρ1 g * ρ1 g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
        have e2 : ρ2 g⁻¹ * ρ2 g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
        calc ε ∘ₗ ρ1 g⁻¹ = (ρ2 g⁻¹ * ρ2 g) ∘ₗ ε ∘ₗ ρ1 g⁻¹ := by rw [e2]; rfl
          _ = ρ2 g⁻¹ ∘ₗ (ε ∘ₗ ρ1 g) ∘ₗ ρ1 g⁻¹ := by
              rw [hg]; rfl
          _ = ρ2 g⁻¹ ∘ₗ ε ∘ₗ (ρ1 g * ρ1 g⁻¹) := rfl
          _ = ρ2 g⁻¹ ∘ₗ ε := by rw [e1]; rfl }
  have hinl : ∀ q, SemidirectProduct.inl q ∈ S := h1
  have hsig : sSig Q a ∈ S := h2
  have hinr : ∀ n : Multiplicative ℤ, (SemidirectProduct.inr n : SG Q a) ∈ S := by
    intro n
    have : (SemidirectProduct.inr n : SG Q a) = sSig Q a ^ (Multiplicative.toAdd n) := by
      rw [sSig, ← map_zpow]; congr 1
      rw [← ofAdd_zsmul, smul_eq_mul, mul_one]; rfl
    rw [this]; exact S.zpow_mem hsig _
  have : g ∈ S := by
    rw [← SemidirectProduct.inl_left_mul_inr_right g]
    exact S.mul_mem (hinl _) (hinr _)
  exact this

def subRep (ρ : Representation R (SG Q a) V) (p : Submodule R V)
    (h : ∀ g, ∀ v ∈ p, ρ g v ∈ p) : Representation R (SG Q a) p where
  toFun g := (ρ g).restrict (h g)
  map_one' := by ext v; simp
  map_mul' g g' := by ext v; simp

end Gen

section Misc

open Classical

lemma leftTranslationProdRep_single {R Q ι : Type} [CommRing R] [Group Q] (q : Q) (c : Q × ι) :
    leftTranslationProdRep R Q ι q (Pi.single c 1) = Pi.single (q * c.1, c.2) 1 := by
  funext c'
  simp only [leftTranslationProdRep_apply]
  by_cases h : c' = (q * c.1, c.2)
  · subst h; simp
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne]
    intro h'; apply h
    subst h'
    simp

lemma mkRep_sig_inv {Q : Type} [Group Q] {a : Q ≃* Q} {R V : Type} [CommRing R] [AddCommGroup V]
    [Module R V] (τ : Representation R Q V) (s : V ≃ₗ[R] V) (h : Semi a τ s) (v : V) :
    mkRep a τ s h (sSig Q a)⁻¹ v = s.symm v := by
  have e : mkRep a τ s h (sSig Q a)⁻¹ * mkRep a τ s h (sSig Q a) = 1 := by
    rw [← map_mul, inv_mul_cancel, map_one]
  have e2 : mkRep a τ s h (sSig Q a) = (s : V →ₗ[R] V) := mkRep_one τ s h
  conv_lhs => rw [← s.apply_symm_apply v]
  have := congrArg (fun f => f (s.symm v)) e
  simpa [e2] using this

lemma aug_perm {Q : Type} [Group Q] [Fintype Q] (a : Q ≃* Q) (R : Type) [CommRing R]
    (g : SG Q a) : aug R Q ∘ₗ permRep R a g = aug R Q := by
  have := intertwine_of_gen (permRep R a) (Representation.trivial R (SG Q a) R) (aug R Q)
    (by
      intro q; ext f
      simp only [permRep, mkRep_inl, LinearMap.comp_apply, Representation.trivial_apply, aug,
        LinearMap.coe_mk, AddHom.coe_mk, leftTranslation_apply₂]
      exact Fintype.sum_equiv (Equiv.mulLeft q⁻¹) _ _ (fun _ => rfl))
    (by
      ext f
      simp only [permRep, sSig, mkRep_one, LinearMap.comp_apply, Representation.trivial_apply, aug,
        LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.coe_coe, automorphismTransport_apply]
      exact Fintype.sum_equiv a.symm.toEquiv _ _ (fun _ => rfl)) g
  simpa using this

end Misc

end SemidirectIntRepresentation
end G
end PadicSections
