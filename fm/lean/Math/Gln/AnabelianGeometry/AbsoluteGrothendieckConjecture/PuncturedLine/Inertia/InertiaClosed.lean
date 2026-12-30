import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Inertia.Places

namespace AbsoluteGrothendieck.PuncturedLineGroup.In
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia
open AbsoluteGrothendieck.LocalLinesDensityOne (IsPlaceOverPoint AtI Ine Geo)
noncomputable section
set_option synthInstance.maxHeartbeats 200000

theorem in_lim {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] {n : ℕ}
    (T : Fin n → Set H) (hT : ∀ c : Fin n, IsClosed (T c)) (A : Subgroup H → Prop) (h0 : A ⊤)
    (h1 : ∀ V W : Subgroup H, A V → A W → A (V ⊓ W)) (h2 : ∀ V : Subgroup H, A V → IsOpen (V : Set H))
    (h3 : ∀ V : Subgroup H, A V → ∃ δ : Fin n → H, (∀ c : Fin n, δ c ∈ T c) ∧ (List.ofFn δ).prod ∈ V ∧
      Subgroup.closure (Set.range δ) ⊔ V = ⊤) :
    ∃ δ : Fin n → H, (∀ c : Fin n, δ c ∈ T c) ∧ ∀ V : Subgroup H, A V → (List.ofFn δ).prod ∈ V ∧
      Subgroup.closure (Set.range δ) ⊔ V = ⊤ := by
  have : Nonempty {V : Subgroup H // A V} := ⟨⟨⊤, h0⟩⟩
  let S : {V : Subgroup H // A V} → Set (Fin n → H) := fun V =>
    {δ | ∀ c : Fin n, δ c ∈ T c} ∩ ({δ | (List.ofFn δ).prod ∈ V.1} ∩ {δ | Subgroup.closure (Set.range δ) ⊔ V.1 = ⊤})
  have hcl : ∀ V, IsClosed (S V) := fun V => by
    refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
    · rw [Set.ofPred_forall]
      exact isClosed_iInter fun c => (hT c).preimage (continuous_apply c)
    · have hc : Continuous fun δ : Fin n → H => (List.ofFn δ).prod := by
        simp only [List.ofFn_eq_map]
        exact continuous_list_prod (f := fun (i : Fin n) (δ : Fin n → H) => δ i) _ fun i _ => continuous_apply i
      exact (V.1.isClosed_of_isOpen (h2 V.1 V.2)).preimage hc
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro δ hδ
      have hev : ∀ᶠ η in nhds δ, ∀ c : Fin n, (δ c)⁻¹ * η c ∈ V.1 := by
        rw [Filter.eventually_all]
        intro c
        have hc : Continuous fun η : Fin n → H => (δ c)⁻¹ * η c := continuous_const.mul (continuous_apply c)
        exact ((h2 V.1 V.2).preimage hc).mem_nhds (by simp)
      filter_upwards [hev] with η hη h
      apply hδ
      refine top_le_iff.1 ((top_le_iff.2 h).trans (sup_le ((Subgroup.closure_le _).2 ?_) le_sup_right))
      rintro _ ⟨c, rfl⟩
      rw [← mul_inv_cancel_left (δ c) (η c)]
      exact Subgroup.mul_mem_sup (Subgroup.subset_closure ⟨c, rfl⟩) (hη c)
  have hm : ∀ V W : {V : Subgroup H // A V}, V.1 ≤ W.1 → S V ⊆ S W := fun V W h δ hδ =>
    ⟨hδ.1, h hδ.2.1, top_le_iff.1 ((top_le_iff.2 hδ.2.2).trans (sup_le_sup_left h _))⟩
  obtain ⟨δ, hδ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S
    (fun V W => ⟨⟨V.1 ⊓ W.1, h1 _ _ V.2 W.2⟩, hm _ _ inf_le_left, hm _ _ inf_le_right⟩)
    (fun V => h3 V.1 V.2) (fun V => (hcl V).isCompact) hcl
  rw [Set.mem_iInter] at hδ
  exact ⟨δ, (hδ ⟨⊤, h0⟩).1, fun V hV => (hδ ⟨V, hV⟩).2⟩

variable {Ω : Type} [Field Ω] [Algebra ℂ Ω] [Algebra (RatFunc ℂ) Ω] [IsScalarTower ℂ (RatFunc ℂ) Ω]
  [IsAlgClosure (RatFunc ℂ) Ω]

theorem in_cl (p : ValuationSubring Ω → Prop)
    (h1 : ∀ O O' : ValuationSubring Ω, p O → p O' → ∃ g : Ω ≃ₐ[RatFunc ℂ] Ω, ∀ z : Ω, z ∈ O ↔ g z ∈ O')
    (h2 : ∀ (O : ValuationSubring Ω) (g : Ω ≃ₐ[RatFunc ℂ] Ω), p O → p (O.comap (g : Ω →+* Ω))) :
    IsClosed {γ : Ω ≃ₐ[RatFunc ℂ] Ω | ∃ O : ValuationSubring Ω, p O ∧ Ine ℂ O γ} := by
  have : IsGalois (RatFunc ℂ) Ω := isGalois_ratFunc_closure
  by_cases h : ∃ O0, p O0
  swap
  · convert isClosed_empty
    exact Set.eq_empty_of_forall_notMem fun γ ⟨O, hO, _⟩ => h ⟨O, hO⟩
  obtain ⟨O0, h0⟩ := h
  have hc : Continuous fun q : (Ω ≃ₐ[RatFunc ℂ] Ω) × (Ω ≃ₐ[RatFunc ℂ] Ω) => q.1⁻¹ * q.2 * q.1 := by fun_prop
  have hk := ((isCompact_univ.prod (isClosed_setOf_inertia (K := ℂ) O0).isCompact).image hc).isClosed
  convert hk using 1
  ext γ
  constructor
  · rintro ⟨O, hO, hγ⟩
    obtain ⟨g, hg⟩ := h1 O O0 hO h0
    refine ⟨(g, g * γ * g⁻¹), ⟨trivial, in_geo _, fun z => ?_⟩, by group⟩
    show z ∈ O0 ↔ g (γ (g.symm z)) ∈ O0
    rw [← hg, ← hγ.2, hg, g.apply_symm_apply]
  · rintro ⟨⟨g, δ⟩, ⟨-, hδ⟩, rfl⟩
    refine ⟨_, h2 O0 g h0, in_geo _, fun z => ?_⟩
    show g z ∈ O0 ↔ g (g.symm (δ (g z))) ∈ O0
    rw [g.apply_symm_apply]
    exact hδ.2 _

theorem isClosed_inertia_elements_at_point (c : ℂ) :
    IsClosed {γ : Ω ≃ₐ[RatFunc ℂ] Ω | ∃ O : ValuationSubring Ω, IsPlaceOverPoint ℂ O (algebraMap ℂ Ω c) ∧ Ine ℂ O γ} := by
  refine in_cl _ (fun O O' hO hO' => ?_) fun O g hO => ⟨hO.1, fun a => ?_, ?_⟩
  · obtain ⟨a1, ha1, hne, hpos, -⟩ := ge_at hO
    obtain ⟨a2, ha2, hne', hpos', -⟩ := ge_at hO'
    obtain rfl : a1 = a2 := (algebraMap (AA ℂ Ω) Ω).injective (ha1.trans ha2.symm)
    have heq := congrArg Subtype.val (place_eq_of_ord_xm_pos hpos hpos')
    have := ge_gal (K := ℂ) (Ω := Ω)
    obtain ⟨g, hg⟩ := FunctionFieldAdelesRiemannRoch.valuationSubring_conj_of_isGalois (L := RatFunc (AA ℂ Ω)) O O' fun x => by
      rw [← ValuationSubring.mem_comap, ← ValuationSubring.mem_comap]
      exact Iff.of_eq (congrArg (x ∈ ·) heq)
    exact ⟨iota ℂ Ω g, hg⟩
  · show g _ ∈ O
    rw [in_geo g _ (isAlgebraic_algebraMap a)]
    exact hO.2.1 a
  · have h := hO.2.2
    rw [ValuationSubring.mem_nonunits_iff_or] at h ⊢
    refine h.imp_right fun h1 h2 => h1 ?_
    change g _ ∈ O at h2
    rwa [map_inv₀, map_sub, g.commutes, in_geo g _ hO.1] at h2

theorem isClosed_inertia_elements_at_infinity : IsClosed {γ : Ω ≃ₐ[RatFunc ℂ] Ω | ∃ O : ValuationSubring Ω, AtI ℂ O ∧ Ine ℂ O γ} := by
  refine in_cl _ (fun O O' ⟨hK, hX⟩ ⟨hK', hX'⟩ => ?_) fun O g hO => ⟨fun a => ?_, fun h2 => hO.2 ?_⟩
  · obtain ⟨hne, -⟩ := ge_inf hK hX
    obtain ⟨hne', -⟩ := ge_inf hK' hX'
    have hpl : pl O hK hne = pl O' hK' hne' := by
      by_contra h
      have h1 := (FunctionFieldAdelesRiemannRoch.in_pole (ge_inf_neg hK hX hne)).2 _ (Ne.symm h)
      have h2 := ge_inf_neg hK' hX' hne'
      omega
    have heq := congrArg Subtype.val hpl
    have := ge_gal (K := ℂ) (Ω := Ω)
    obtain ⟨g, hg⟩ := FunctionFieldAdelesRiemannRoch.valuationSubring_conj_of_isGalois (L := RatFunc (AA ℂ Ω)) O O' fun x => by
      rw [← ValuationSubring.mem_comap, ← ValuationSubring.mem_comap]
      exact Iff.of_eq (congrArg (x ∈ ·) heq)
    exact ⟨iota ℂ Ω g, hg⟩
  · show g _ ∈ O
    rw [in_geo g _ (isAlgebraic_algebraMap a)]
    exact hO.1 a
  · change g _ ∈ O at h2
    rwa [g.commutes] at h2

end
end AbsoluteGrothendieck.PuncturedLineGroup.In
