import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Quotients.ComponentStabiliser

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical

theorem quo_three : ComponentQuotient → ComponentStabilizerQuotient := by
  intro hL k _ _ _ X Γ _ _ A G v
  have hcard : Nat.card (stabilizerAutImage A G v) = {γ ∈ G | A.V γ v = v}.ncard := by
    rw [← Nat.card_congr (stabilizerEquivAutImage A G v).toEquiv]
    exact Nat.card_coe_set_eq _
  have hcl : ∀ δ P Q, autCarriesPlace (X.C v) (stabilizerAutImage A G v) δ P Q →
      P ∈ {P : (X.C v).FunctionFieldPlace | (⟨v, P⟩ : X.Pt) ∈ Set.range X.nd} → Q ∈ {P : (X.C v).FunctionFieldPlace | (⟨v, P⟩ : X.Pt) ∈ Set.range X.nd} := by
    intro δ P Q hPQ hP
    obtain ⟨η, hη⟩ := hP
    obtain ⟨γ, rfl⟩ := (stabilizerEquivAutImage A G v).surjective δ
    rw [autCarriesPlace_stabilizer_iff] at hPQ
    exact ⟨A.H γ.1 η, (A.ph γ.1 η).trans (by rw [hη]; exact hPQ)⟩
  have hfr : ∀ δ P, autCarriesPlace (X.C v) (stabilizerAutImage A G v) δ P P → δ = 1 ∨ P ∈ {P : (X.C v).FunctionFieldPlace | (⟨v, P⟩ : X.Pt) ∈ Set.range X.nd} := by
    intro δ P hP
    obtain ⟨γ, rfl⟩ := (stabilizerEquivAutImage A G v).surjective δ
    rw [autCarriesPlace_stabilizer_iff] at hP
    rcases A.fr γ.1 _ hP with h | h
    · left
      rw [show γ = 1 from Subtype.ext h, map_one]
    · exact Or.inr h
  obtain ⟨L, i, q, h1, h2, h3, h4, h5, h6⟩ := hL k (X.C v) (stabilizerAutImage A G v) {P : (X.C v).FunctionFieldPlace | (⟨v, P⟩ : X.Pt) ∈ Set.range X.nd}
    (autCarriesPlace (X.C v) (stabilizerAutImage A G v)) (fun _ _ _ => Iff.rfl) (finite_nodes_on_component v) hcl hfr
  refine ⟨L, i, q, ?_, h2, h3, ?_, ?_, ?_⟩
  · intro f
    rw [h1]
    constructor
    · intro H γ hγ hv
      have := H (stabilizerFieldAutHom A G v ⟨γ, (mem_componentStabilizer A G v γ).2 ⟨hγ, hv⟩⟩) ⟨_, rfl⟩
      exact (stabilizerFieldAut_spec A G v ⟨γ, (mem_componentStabilizer A G v γ).2 ⟨hγ, hv⟩⟩ f).trans this
    · intro H δ hδ
      obtain ⟨γ, rfl⟩ := MonoidHom.mem_range.1 hδ
      have hγ := (mem_componentStabilizer A G v γ.1).1 γ.2
      exact (stabilizerFieldAut_spec A G v γ f).symm.trans (H γ.1 hγ.1 hγ.2)
  · intro P Q
    rw [h4]
    constructor
    · rintro ⟨δ, hδ⟩
      obtain ⟨γ, rfl⟩ := (stabilizerEquivAutImage A G v).surjective δ
      exact ⟨γ.1, ((mem_componentStabilizer A G v γ.1).1 γ.2).1, (autCarriesPlace_stabilizer_iff A G v γ P Q).1 hδ⟩
    · rintro ⟨γ, hγ, h⟩
      have hv : A.V γ v = v := (A.pv γ ⟨v, P⟩).symm.trans (congrArg Sigma.fst h)
      exact ⟨stabilizerEquivAutImage A G v ⟨γ, (mem_componentStabilizer A G v γ).2 ⟨hγ, hv⟩⟩, (autCarriesPlace_stabilizer_iff A G v _ P Q).2 h⟩
  · rw [← hcard, ← h5]
    unfold GenusWeightedGraph.dg
    rw [ncard_halfEdges_eq_ncard_nodes]
    rfl
  · intro p hp hEl
    have hElD : IsElementaryAbelianQuotient p ⊥ (stabilizerAutImage A G v) := by
      intro a ha
      obtain ⟨γ, rfl⟩ := MonoidHom.mem_range.1 ha
      have hγ := ((mem_componentStabilizer A G v γ.1).1 γ.2).1
      obtain ⟨e1, e2⟩ := hEl γ.1 hγ
      refine ⟨?_, fun b hb => ?_⟩
      · rw [Subgroup.mem_bot] at e1 ⊢
        rw [← map_pow, show γ ^ p = 1 from Subtype.ext (by simpa using e1), map_one]
      · obtain ⟨δ, rfl⟩ := MonoidHom.mem_range.1 hb
        have e3 := e2 δ.1 ((mem_componentStabilizer A G v δ.1).1 δ.2).1
        rw [Subgroup.mem_bot] at e3 ⊢
        rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul,
          show γ * δ * γ⁻¹ * δ⁻¹ = 1 from Subtype.ext (by simpa using e3), map_one]
    obtain ⟨x, hx1, hx2, hx3⟩ := h6 p hp hElD
    let φ : componentStabilizer A G v →* G := Subgroup.inclusion (componentStabilizer_le A G v)
    let ψ : stabilizerAutImage A G v →* G := φ.comp (stabilizerEquivAutImage A G v).symm.toMonoidHom
    have hψ : Function.Injective ψ := (Subgroup.inclusion_injective (componentStabilizer_le A G v)).comp (stabilizerEquivAutImage A G v).symm.injective
    refine ⟨fun R => ψ (x R), ?_, fun χ => hx2 (χ.comp ψ), ?_⟩
    · intro P γ
      rw [Subgroup.mem_zpowers_iff]
      constructor
      · rintro ⟨n, hn⟩
        have hm : stabilizerEquivAutImage A G v ((stabilizerEquivAutImage A G v).symm (x (q P)) ^ n) ∈ Subgroup.zpowers (x (q P)) :=
          Subgroup.mem_zpowers_iff.2 ⟨n, by rw [map_zpow, MulEquiv.apply_symm_apply]⟩
        have := (autCarriesPlace_stabilizer_iff A G v _ P P).1 ((hx1 P _).1 hm)
        rw [← hn]
        exact this
      · intro h
        have hv : A.V γ v = v := (A.pv γ ⟨v, P⟩).symm.trans (congrArg Sigma.fst h)
        obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1
          ((hx1 P _).2 ((autCarriesPlace_stabilizer_iff A G v ⟨γ, (mem_componentStabilizer A G v γ).2 ⟨γ.2, hv⟩⟩ P P).2 h))
        refine ⟨n, ?_⟩
        rw [← map_zpow, hn]
        apply Subtype.ext
        show ((stabilizerEquivAutImage A G v).symm (stabilizerEquivAutImage A G v ⟨γ.1, (mem_componentStabilizer A G v γ).2 ⟨γ.2, hv⟩⟩)).1 = γ.1
        rw [MulEquiv.symm_apply_apply]
    · rw [← hcard]
      refine hx3.trans (le_of_eq ?_)
      congr 1
      rw [show (fun R => ψ (x R)) '' (q '' {P : (X.C v).FunctionFieldPlace | (⟨v, P⟩ : X.Pt) ∈ Set.range X.nd}) =
        ψ '' (x '' (q '' {P : (X.C v).FunctionFieldPlace | (⟨v, P⟩ : X.Pt) ∈ Set.range X.nd})) from (Set.image_image ψ x _).symm,
        ← MonoidHom.map_closure]
      exact (Subgroup.card_map_of_injective hψ).symm

end ProPGrothendieck.NodalCurveReduction
