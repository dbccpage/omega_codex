import Gln.AnabelianGeometry.SectionConjecture.ExtensionOfASection.RestrictionOfAutomorphisms

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂.SectionExtension₂
open scoped IntermediateField Classical Cardinal

variable {K F F₀ : Type} [Field K] [CharZero K] [Field F] [Algebra K F] [Field F₀] [Algebra F F₀] [Algebra (AlgebraicClosure K) F₀]
  {k F' : Type} [Field k] [Algebra K k] [Field F'] [Algebra k F'] [Algebra (AlgebraicClosure K) (AlgebraicClosure k)] [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure k)]

structure MarkedCurve₂ (K : Type) {F F₀ : Type} [Field K] [Field F] [Algebra K F] [Field F₀] [Algebra F F₀] [Algebra (AlgebraicClosure K) F₀]
    {k F' : Type} [Field k] [Algebra K k] [Field F'] [Algebra k F'] [Algebra (AlgebraicClosure K) (AlgebraicClosure k)] (i : F →+* F') (z₀ : Red F₀ (AlgebraicClosure k)) (x : ValuationSubring F')
    (T : Type) [Field T] [Algebra F' T] {F₂ : Type} [Field F₂] [Algebra (AlgebraicClosure k) F₂] [Algebra F' F₂] [Algebra F₂ T]
    (i₂ : F₀ →+* F₂) (xb : Place (AlgebraicClosure k) F₂) : Prop where
  curve : IsCurve k F'
  place : IsPlace k x
  rat : ∀ a ∈ x, ∃ b : k, a - algebraMap k F' b ∈ x.nonunits
  unr : IsUnr k F' {x} T
  ce' : IsConstExt k F' (AlgebraicClosure k) F₂ (algebraMap F' F₂)
  ce : IsConstExt (AlgebraicClosure K) F₀ (AlgebraicClosure k) F₂ i₂
  comm (a : F) : i₂ (algebraMap F F₀ a) = algebraMap F' F₂ (i a)
  above (v : ValuationSubring F₂) : v.comap (algebraMap F' F₂) = x ↔ v = xb.1
  isUnramified_geometric : IsUnr (AlgebraicClosure k) F₂ {xb.1} T
  sends (a b) : z₀.Sends a b → i₂ a - algebraMap (AlgebraicClosure k) F₂ b ∈ xb.1.nonunits

namespace MarkedCurve₂
variable {i : F →+* F'} {z₀ : Red F₀ (AlgebraicClosure k)} {x : ValuationSubring F'} {T : Type} [Field T] [Algebra F' T] [Algebra k T] [IsScalarTower k F' T]
  {F₂ : Type} [Field F₂] [Algebra (AlgebraicClosure k) F₂] [Algebra F' F₂] [Algebra F₂ T] [Algebra (AlgebraicClosure k) T] [IsScalarTower F' F₂ T] [IsScalarTower (AlgebraicClosure k) F₂ T]
  [IsScalarTower k (AlgebraicClosure k) T] {i₂ : F₀ →+* F₂} {xb : Place (AlgebraicClosure k) F₂} (m : MarkedCurve₂ K i z₀ x T i₂ xb)
  {ν : (T ≃ₐ[F₂] T) →ₜ* (T ≃ₐ[F'] T)} (hν : ∀ δ y, ν δ y = δ y)
include m

theorem galois : IsGalois F' T := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap K k).injective
  obtain ⟨e⟩ := m.unr
  exact IsGalois.of_algEquiv e.symm

theorem galois₂ : IsGalois F₂ T := by
  have := m.galois
  exact IsGalois.tower_top_of_isGalois F' F₂ T

theorem above_iff (c : ValuationSubring T) : c.comap (algebraMap F' T) = x ↔ c.comap (algebraMap F₂ T) = xb.1 := by
  rw [← m.above, ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]

theorem above_push (γ : T ≃ₐ[F'] T) {c : ValuationSubring T} (hc : c.comap (algebraMap F₂ T) = xb.1) :
    (push γ c).comap (algebraMap F₂ T) = xb.1 := by
  rw [← m.above_iff] at hc ⊢
  rw [← hc]
  ext a
  rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, ← carries_push γ c, γ.commutes]

theorem pres (h : T ≃ₐ[F'] T) (a a' : F₂) (e : h (algebraMap F₂ T a) = algebraMap F₂ T a') : a ∈ xb.1 ↔ a' ∈ xb.1 := by
  obtain ⟨c, hc⟩ := exists_comap_eq (E := T) xb.1
  have h1 : a ∈ xb.1 ↔ algebraMap F₂ T a ∈ c := by rw [← hc]; rfl
  have h2 : a' ∈ xb.1 ↔ algebraMap F₂ T a' ∈ push h c := by rw [← m.above_push h hc]; rfl
  rw [h1, h2, ← e, carries_push h c]

theorem act (h₀ : IsConstExt K F (AlgebraicClosure K) F₀ (algebraMap F F₀)) (h : T ≃ₐ[F'] T) (a₀ : F₀ ≃ₐ[F] F₀) (ρ : Gal K)
    (h₁ : ∀ a : (AlgebraicClosure K), a₀ (algebraMap _ _ a) = algebraMap _ _ (ρ a))
    (h₂ : ∀ a : (AlgebraicClosure K), h (algebraMap (AlgebraicClosure k) T (algebraMap _ _ a)) = algebraMap (AlgebraicClosure k) T (algebraMap _ _ (ρ a))) (a : F₀) :
    h (algebraMap F₂ T (i₂ a)) = algebraMap F₂ T (i₂ (a₀ a)) := by
  refine RingHom.congr_fun (hom_ext h₀ ((h : T →+* T).comp ((algebraMap F₂ T).comp i₂))
    (((algebraMap F₂ T).comp i₂).comp (a₀ : F₀ →+* F₀)) (fun b => ?_) fun b => ?_) a
  · change h (algebraMap F₂ T (i₂ _)) = algebraMap F₂ T (i₂ (a₀ _))
    rw [a₀.commutes, m.comm, ← IsScalarTower.algebraMap_apply, h.commutes]
  · change h (algebraMap F₂ T (i₂ _)) = algebraMap F₂ T (i₂ (a₀ _))
    rw [h₁, m.ce.comm, m.ce.comm, ← IsScalarTower.algebraMap_apply (AlgebraicClosure k) F₂ T, ← IsScalarTower.algebraMap_apply (AlgebraicClosure k) F₂ T, h₂]

include hν

theorem mem_range (γ : T ≃ₐ[F'] T) : γ ∈ Set.range ν ↔ pr F' (IsScalarTower.toAlgHom k (AlgebraicClosure k) T) γ = 1 := by
  rw [constantProjection_eq_iff]
  constructor
  · rintro ⟨δ, rfl⟩ a
    change ν δ (algebraMap (AlgebraicClosure k) T a) = algebraMap (AlgebraicClosure k) T a
    rw [hν, IsScalarTower.algebraMap_apply (AlgebraicClosure k) F₂ T, δ.commutes]
  · intro h
    have := hom_ext m.ce' ((γ : T →+* T).comp (algebraMap F₂ T)) (algebraMap F₂ T)
      (fun b => by rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply]; exact γ.commutes b)
      fun b => by rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply]; exact h b
    exact ⟨{ γ.toRingEquiv with commutes' := RingHom.congr_fun this }, AlgEquiv.ext fun y => hν _ y⟩

theorem mem_geo (γ : T ≃ₐ[F'] T) : γ ∈ geo k F' T ↔ γ ∈ Set.range ν := by
  rw [m.mem_range hν, constantProjection_eq_iff, geo, mem_fixingSubgroup_iff]
  refine ⟨fun h a => h _ ((Algebra.IsAlgebraic.isAlgebraic a).algHom (IsScalarTower.toAlgHom k (AlgebraicClosure k) T)), fun h y hy => ?_⟩
  have hy' : IsIntegral (AlgebraicClosure k) y := (IsAlgebraic.isIntegral hy).tower_top
  obtain ⟨a, rfl⟩ := minpoly.mem_range_of_degree_eq_one (AlgebraicClosure k) y (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible hy'))
  exact h a

theorem map_stab (c : ValuationSubring T) : (stab F₂ c).map ν.toMonoidHom = stab F' c ⊓ geo k F' T := by
  ext γ
  rw [Subgroup.mem_inf, m.mem_geo hν]
  constructor
  · rintro ⟨δ, hδ, rfl⟩
    exact ⟨fun y => (hν δ y).symm ▸ hδ y, δ, rfl⟩
  · rintro ⟨h, δ, rfl⟩
    exact ⟨δ, fun y => hν δ y ▸ h y, rfl⟩

theorem cuspInertiaGroups_eq : cuspInertiaGroups k F' {x} T = Subgroup.map ν.toMonoidHom '' cusps {xb.1} := by
  ext I
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    exact ⟨_, ⟨c, (m.above_iff c).1 hc, rfl⟩, m.map_stab hν c⟩
  · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    exact ⟨_, ⟨c, (m.above_iff c).2 hc, rfl⟩, (m.map_stab hν c).symm⟩

theorem conj_stab (γ : T ≃ₐ[F'] T) (c : ValuationSubring T) :
    ((stab F₂ c).map ν.toMonoidHom).map (MulAut.conj γ).toMonoidHom = (stab F₂ (push γ c)).map ν.toMonoidHom := by
  ext g
  obtain ⟨g, rfl⟩ := (MulAut.conj γ).surjective g
  rw [m.map_stab hν, m.map_stab hν]
  refine (Subgroup.mem_map_iff_mem (MulAut.conj γ).injective).trans ?_
  rw [Subgroup.mem_inf, Subgroup.mem_inf, m.mem_geo hν, m.mem_geo hν, m.mem_range hν, m.mem_range hν, MulAut.conj_apply]
  refine and_congr ?_ (by simp)
  change (∀ y, g y ∈ c ↔ y ∈ c) ↔ ∀ y, γ (g (γ.symm y)) ∈ push γ c ↔ y ∈ push γ c
  rw [γ.surjective.forall (p := fun y => γ (g (γ.symm y)) ∈ push γ c ↔ y ∈ push γ c)]
  simp only [carries_push γ c _, γ.symm_apply_apply]

theorem conj_cusps (γ : T ≃ₐ[F'] T) : ∀ I ∈ cusps (L := T) {xb.1}, ∃ J ∈ cusps (L := T) {xb.1},
    (I.map ν.toMonoidHom).map (MulAut.conj γ).toMonoidHom = J.map ν.toMonoidHom := by
  rintro _ ⟨c, hc, rfl⟩
  exact ⟨_, ⟨push γ c, m.above_push γ hc, rfl⟩, m.conj_stab hν γ c⟩

theorem exists_fix (c : ValuationSubring T) (hc : c.comap (algebraMap F₂ T) = xb.1) (σ : Gal k) :
    ∃ γ : T ≃ₐ[F'] T, pr F' (IsScalarTower.toAlgHom k (AlgebraicClosure k) T) γ = σ ∧ Carries γ c c := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap K k).injective
  have := m.galois
  have := m.galois₂
  obtain ⟨γ, rfl⟩ := constantProjection_surjective m.curve (IsScalarTower.toAlgHom k (AlgebraicClosure k) T) σ
  obtain ⟨δ, hδ⟩ := exists_carries ((m.above_push γ hc).trans hc.symm)
  refine ⟨ν δ * γ, by rw [map_mul, (m.mem_range hν _).1 ⟨δ, rfl⟩, one_mul], fun y => ?_⟩
  rw [AlgEquiv.mul_apply, hν, hδ, carries_push γ c]
end MarkedCurve₂

end SectionsAndComplements.FunctionField₂.SectionExtension₂
