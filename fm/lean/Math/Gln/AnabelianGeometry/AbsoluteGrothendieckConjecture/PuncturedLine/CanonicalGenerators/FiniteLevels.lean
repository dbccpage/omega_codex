import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.MarkingStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Inertia.ComplexLimit

namespace AbsoluteGrothendieck.PuncturedLineGroup.CanonicalGenerators
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Polynomial AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia AbsoluteGrothendieck.PuncturedLineGroup.In
open AbsoluteGrothendieck.LocalLinesDensityOne (IsPlaceOverPoint AtI Ine Geo)
open AbsoluteGrothendieck.GenusZeroProLGluing (Out)
noncomputable section

variable {Ω : Type} [Field Ω] [Algebra ℂ Ω] [Algebra (RatFunc ℂ) Ω] [IsScalarTower ℂ (RatFunc ℂ) Ω]
  [IsAlgClosure (RatFunc ℂ) Ω]

theorem exists_finite_level_canonical_generators (hA : GeneratorsActOnRootsByExp) {m : ℕ} {y : Fin m → ℂ} (hy : Function.Injective y) (V : Subgroup (Geo ℂ Ω))
    (hV : Adm ℂ y V) : ∃ δ : Fin (m + 1) → Geo ℂ Ω,
      ((∀ c : Fin m, ∃ O : ValuationSubring Ω, IsPlaceOverPoint ℂ O (algebraMap ℂ Ω (y c)) ∧
        Ine ℂ O (δ c.castSucc : Ω ≃ₐ[RatFunc ℂ] Ω)) ∧
      (∃ O : ValuationSubring Ω, AtI ℂ O ∧ Ine ℂ O (δ (Fin.last m) : Ω ≃ₐ[RatFunc ℂ] Ω)) ∧
      ∀ (c : Fin m) (M : ℕ+) (r : Ω), r ^ (M : ℕ) = algebraMap (RatFunc ℂ) Ω RatFunc.X - algebraMap ℂ Ω (y c) →
        (∀ γ ∈ V, (γ : Ω ≃ₐ[RatFunc ℂ] Ω) r = r) →
        (δ c.castSucc : Ω ≃ₐ[RatFunc ℂ] Ω) r = algebraMap ℂ Ω (eC M) * r) ∧
      (List.ofFn δ).prod ∈ V ∧ Subgroup.closure (Set.range δ) ⊔ V = ⊤ := by
  have : IsGalois (RatFunc ℂ) Ω := isGalois_ratFunc_closure
  obtain ⟨L, _, _, hL⟩ := in_fld V hV.1 hV.2.1
  let _ : Algebra ℂ L := ((algebraMap (RatFunc ℂ) L).comp (algebraMap ℂ (RatFunc ℂ))).toAlgebra
  have : IsScalarTower ℂ (RatFunc ℂ) L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let r : Geo ℂ Ω →* (L ≃ₐ[RatFunc ℂ] L) := (AlgEquiv.restrictNormalHom L).comp (Geo ℂ Ω).subtype
  have hk : r.ker = V := Subgroup.ext fun δ => by
    rw [hL, ← IntermediateField.restrictNormalHom_ker]
    rfl
  obtain ⟨g, h1, h2, ⟨W, h3, h4⟩, h7⟩ := hA L m y hy fun c W δ hc hW hδ => by
    obtain ⟨γ, rfl, O, hO, hI⟩ := in_up (Ω := Ω) hW hδ
    have h := hV.2.2 ⟨γ, in_geo γ⟩ ⟨O, _, hO, fun i e => hc i ((algebraMap ℂ Ω).injective e).symm, hI⟩
    rw [← hk] at h
    exact h
  have h5 : ∀ i : Fin m, ∃ γ : Ω ≃ₐ[RatFunc ℂ] Ω, AlgEquiv.restrictNormalHom L γ = g i ∧
      ∃ O : ValuationSubring Ω, IsPlaceOverPoint ℂ O (algebraMap ℂ Ω (y i)) ∧ Ine ℂ O γ := fun i => by
    obtain ⟨U, a, b⟩ := h1 i
    exact in_up a b
  choose γ hγ hγ' using h5
  have h6 : CurveFundamentalGroupGenerators.Keeps (List.ofFn g).prod⁻¹ W := fun z => by
    rw [h4 ((List.ofFn g).prod⁻¹ z), ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  obtain ⟨η, hη, hη'⟩ := exists_inertia_lift_at_infinity (Ω := Ω) h3 h6
  let δ : Fin (m + 1) → Geo ℂ Ω := Fin.lastCases ⟨η, in_geo η⟩ fun i => ⟨γ i, in_geo _⟩
  have e1 : ∀ i : Fin m, δ i.castSucc = ⟨γ i, in_geo _⟩ := fun i => Fin.lastCases_castSucc i
  have e2 : δ (Fin.last m) = ⟨η, in_geo η⟩ := Fin.lastCases_last
  have e3 : ∀ i : Fin m, r (δ i.castSucc) = g i := fun i => by rw [e1]; exact hγ i
  have e4 : r (δ (Fin.last m)) = (List.ofFn g).prod⁻¹ := by rw [e2]; exact hη
  refine ⟨δ, ⟨fun c => by rw [e1]; exact hγ' c, by rw [e2]; exact hη', fun c M z hz hf => ?_⟩, ?_, ?_⟩
  · have hzL : z ∈ L := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup L, IntermediateField.mem_fixedField_iff]
      exact fun f h => hf ⟨f, in_geo f⟩ ((hL _).2 h)
    obtain ⟨u, rfl⟩ : ∃ u : L, algebraMap L Ω u = z := ⟨⟨z, hzL⟩, rfl⟩
    have h8 := h7 c M u ((algebraMap L Ω).injective (by
      rw [map_pow, hz, map_sub, in_cL, ← IsScalarTower.algebraMap_apply]))
    rw [e1]
    show γ c (algebraMap L Ω u) = _
    rw [← AlgEquiv.restrictNormal_commutes, show (γ c).restrictNormal L = g c from hγ c, h8, map_mul, in_cL]
  · rw [← hk, MonoidHom.mem_ker, List.ofFn_succ', List.prod_concat, map_mul, e4, map_list_prod, List.map_ofFn]
    rw [show (r ∘ fun i : Fin m => δ i.castSucc) = g from funext e3, mul_inv_cancel]
  · rw [← hk, ← Subgroup.comap_map_eq, MonoidHom.map_closure, eq_top_iff, ← Subgroup.comap_top r, ← h2]
    refine Subgroup.comap_mono (Subgroup.closure_mono ?_)
    rintro _ ⟨i, rfl⟩
    exact ⟨_, ⟨_, rfl⟩, e3 i⟩

end
end AbsoluteGrothendieck.PuncturedLineGroup.CanonicalGenerators
