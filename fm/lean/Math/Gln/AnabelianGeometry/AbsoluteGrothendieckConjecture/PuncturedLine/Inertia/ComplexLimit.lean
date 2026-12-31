import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Inertia.InertiaClosed

namespace AbsoluteGrothendieck.PuncturedLineGroup.In
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Polynomial AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia
open AbsoluteGrothendieck.LocalLinesDensityOne (IsPlaceOverPoint AtI Ine Geo)
open AbsoluteGrothendieck.GenusZeroProLGluing (Out)
noncomputable section

variable {Ω : Type} [Field Ω] [Algebra ℂ Ω] [Algebra (RatFunc ℂ) Ω] [IsScalarTower ℂ (RatFunc ℂ) Ω]
  [IsAlgClosure (RatFunc ℂ) Ω]

theorem in_fld (V : Subgroup (Geo ℂ Ω)) (hN : V.Normal) (hO : IsOpen (V : Set (Geo ℂ Ω))) :
    ∃ L : IntermediateField (RatFunc ℂ) Ω, FiniteDimensional (RatFunc ℂ) L ∧ IsGalois (RatFunc ℂ) L ∧
      ∀ δ : Geo ℂ Ω, δ ∈ V ↔ (δ : Ω ≃ₐ[RatFunc ℂ] Ω) ∈ L.fixingSubgroup := by
  have : IsGalois (RatFunc ℂ) Ω := isGalois_ratFunc_closure
  have hsu : Function.Surjective (Geo ℂ Ω).subtype := fun γ => ⟨⟨γ, in_geo γ⟩, rfl⟩
  have hG : IsOpen (Geo ℂ Ω : Set (Ω ≃ₐ[RatFunc ℂ] Ω)) := by
    rw [Set.eq_univ_of_forall (s := (Geo ℂ Ω : Set (Ω ≃ₐ[RatFunc ℂ] Ω))) in_geo]
    exact isOpen_univ
  have hO' : IsOpen ((V.map (Geo ℂ Ω).subtype : Subgroup (Ω ≃ₐ[RatFunc ℂ] Ω)) : Set (Ω ≃ₐ[RatFunc ℂ] Ω)) :=
    hG.isOpenMap_subtype_val _ hO
  let H : ClosedSubgroup (Ω ≃ₐ[RatFunc ℂ] Ω) :=
    ⟨V.map (Geo ℂ Ω).subtype, Subgroup.isClosed_of_isOpen _ hO'⟩
  have hH := InfiniteGalois.fixingSubgroup_fixedField H
  obtain ⟨h1, h2⟩ := (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois
    (IntermediateField.fixedField H.1)).1 (by
      rw [hH]
      exact ⟨hO', hN.map _ hsu⟩)
  refine ⟨_, h1, h2, fun δ => ?_⟩
  rw [hH]
  exact (Subgroup.mem_map_iff_mem (Geo ℂ Ω).subtype_injective).symm

theorem in_fin (hA : AnalyticStatement) {m : ℕ} {y : Fin m → ℂ} (hy : Function.Injective y) (V : Subgroup (Geo ℂ Ω))
    (hV : Adm ℂ y V) : ∃ δ : Fin (m + 1) → Geo ℂ Ω,
      (∀ c : Fin m, ∃ O : ValuationSubring Ω, IsPlaceOverPoint ℂ O (algebraMap ℂ Ω (y c)) ∧
        Ine ℂ O (δ c.castSucc : Ω ≃ₐ[RatFunc ℂ] Ω)) ∧
      (∃ O : ValuationSubring Ω, AtI ℂ O ∧ Ine ℂ O (δ (Fin.last m) : Ω ≃ₐ[RatFunc ℂ] Ω)) ∧
      (List.ofFn δ).prod ∈ V ∧ Subgroup.closure (Set.range δ) ⊔ V = ⊤ := by
  have : IsGalois (RatFunc ℂ) Ω := isGalois_ratFunc_closure
  obtain ⟨L, _, _, hL⟩ := in_fld V hV.1 hV.2.1
  let _ : Algebra ℂ L := ((algebraMap (RatFunc ℂ) L).comp (algebraMap ℂ (RatFunc ℂ))).toAlgebra
  have : IsScalarTower ℂ (RatFunc ℂ) L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let r : Geo ℂ Ω →* (L ≃ₐ[RatFunc ℂ] L) := (AlgEquiv.restrictNormalHom L).comp (Geo ℂ Ω).subtype
  have hk : r.ker = V := Subgroup.ext fun δ => by
    rw [hL, ← IntermediateField.restrictNormalHom_ker]
    rfl
  obtain ⟨g, h1, h2, W, h3, h4⟩ := hA L m y hy fun c W δ hc hW hδ => by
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
  refine ⟨δ, fun c => by rw [e1]; exact hγ' c, by rw [e2]; exact hη', ?_, ?_⟩
  · rw [← hk, MonoidHom.mem_ker, List.ofFn_succ', List.prod_concat, map_mul, e4, map_list_prod, List.map_ofFn]
    rw [show (r ∘ fun i : Fin m => δ i.castSucc) = g from funext e3, mul_inv_cancel]
  · rw [← hk, ← Subgroup.comap_map_eq, MonoidHom.map_closure, eq_top_iff, ← Subgroup.comap_top r, ← h2]
    refine Subgroup.comap_mono (Subgroup.closure_mono ?_)
    rintro _ ⟨i, rfl⟩
    exact ⟨_, ⟨_, rfl⟩, e3 i⟩

theorem in_sumCharTensor (hA : AnalyticStatement) : ComplexGeneratorTuple := by
  intro Ω _ _ _ _ _ m y hy
  have : IsGalois (RatFunc ℂ) Ω := isGalois_ratFunc_closure
  have : CompactSpace (Geo ℂ Ω) := isCompact_iff_compactSpace.1 (ge_geo_closed (K := ℂ) (Ω := Ω)).isCompact
  let T : Fin (m + 1) → Set (Geo ℂ Ω) := Fin.lastCases
    {δ : Geo ℂ Ω | ∃ O : ValuationSubring Ω, AtI ℂ O ∧ Ine ℂ O (δ : Ω ≃ₐ[RatFunc ℂ] Ω)}
    fun c => {δ : Geo ℂ Ω | ∃ O : ValuationSubring Ω,
      IsPlaceOverPoint ℂ O (algebraMap ℂ Ω (y c)) ∧ Ine ℂ O (δ : Ω ≃ₐ[RatFunc ℂ] Ω)}
  have e1 : ∀ c : Fin m, T c.castSucc = {δ : Geo ℂ Ω | ∃ O : ValuationSubring Ω,
    IsPlaceOverPoint ℂ O (algebraMap ℂ Ω (y c)) ∧     Ine ℂ O (δ : Ω ≃ₐ[RatFunc ℂ] Ω)} := fun i => Fin.lastCases_castSucc i
  have e2 : T (Fin.last m) =
      {δ : Geo ℂ Ω | ∃ O : ValuationSubring Ω, AtI ℂ O ∧ Ine ℂ O (δ : Ω ≃ₐ[RatFunc ℂ] Ω)} :=
    Fin.lastCases_last
  obtain ⟨δ, h1, h2⟩ := in_lim T (fun c => by
      induction c using Fin.lastCases with
      | last => rw [e2]; exact isClosed_inertia_elements_at_infinity.preimage continuous_subtype_val
      | cast c => rw [e1]; exact (isClosed_inertia_elements_at_point (y c)).preimage continuous_subtype_val)
    (Adm ℂ y) ⟨inferInstance, isOpen_univ, fun _ _ => trivial⟩
    (fun V W hV hW => ⟨by have := hV.1; have := hW.1; infer_instance, hV.2.1.inter hW.2.1,
      fun δ h => ⟨hV.2.2 δ h, hW.2.2 δ h⟩⟩)
    (fun V hV => hV.2.1) fun V hV => by
      obtain ⟨δ, a, b, c⟩ := in_fin hA hy V hV
      refine ⟨δ, fun i => ?_, c⟩
      induction i using Fin.lastCases with
      | last => rw [e2]; exact b
      | cast i => rw [e1]; exact a i
  refine ⟨δ, fun c => ?_, ?_, h2⟩
  · have := h1 c.castSucc
    rwa [e1] at this
  · have := h1 (Fin.last m)
    rwa [e2] at this

end
end AbsoluteGrothendieck.PuncturedLineGroup.In
