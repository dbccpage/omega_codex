import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Reduction.ActionOnEdges
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Quotients.Statement

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
theorem reductionActionStatement_of_nrm_ga1_reg_chr_cnt : FunctionAndNormValues₂ → GaussValueGroupApproximation → RegionValuesAndResidues → CharacterMultisetStatement → ReductionCountFormula → ReductionActionStatement := by
  intro _ _ hR hC hN K _ _ _ k _ _ _ O π hπ T B h X Φ H _ nd hi ι hv hT hA hq Γ _ A
  have hb : PreservesTreeAndResidue O π T (RingEquiv.refl K) (RingEquiv.refl k) := ⟨fun _ => Iff.rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  have hR := hR K k O π hπ T B hT
  have hC := fun a => hC K k O π hπ T B _ (Φ a) hT (hA.2.2.2.2.1 a)
  have hN := fun a => hN K k O π hπ T B _ (Φ a) hT (hA.2.2.2.2.1 a)
  let S : Γ → ∀ a b : X.V, ((X.C a).F ≃ₐ[RatFunc K] (X.C b).F) → Prop := fun γ a b θ =>
    A.V γ a = b ∧ ∀ f : X.Fn, A.F γ f b = θ (f a)
  have sf : ∀ (a : X.V) (y : (X.C a).F), ∃ f : X.Fn, f a = y := fun a y => Function.surjective_eval (β := fun a => (X.C a).F) a y
  have us : ∀ γ a b θ θ', S γ a b θ → S γ a b θ' → θ = θ' := fun γ a b θ θ' s s' => AlgEquiv.ext fun y => by
    obtain ⟨f, rfl⟩ := sf a y
    exact (s.2 f).symm.trans (s'.2 f)
  have sp : ∀ γ a b θ, S γ a b θ → ∀ (δ : (Φ a).GaussFamilyDirection) (ε : (Φ b).GaussFamilyDirection) (φ : ((Φ a).F δ.1).F ≃ₐ[RatFunc k] ((Φ b).F ε.1).F),
      CarriesVertexInducing (Φ a) (Φ b) θ δ.1 ε.1 φ → CarriesPlace φ δ.2 ε.2 → ∀ P, (Φ a).SpecializesToDirection P δ →
      ∃ Q, A.P γ ⟨a, P⟩ = ⟨b, Q⟩ ∧ CoordinatisedFunctionField.xp Q = CoordinatisedFunctionField.xp P ∧ (Φ b).SpecializesToDirection Q ε := fun γ a b θ s δ ε φ t m P hP => by
    obtain ⟨Q, hQ⟩ := exists_carriesPlace_of_semilinear (isSemilinearCoordEquiv_refl_of_algEquiv θ) P
    refine ⟨Q, (quo_P A γ s.1 P Q).2 fun f => by rw [s.2]; exact hQ _, by simpa using xp_eq_map_of_carriesPlace (isSemilinearCoordEquiv_refl_of_algEquiv θ) hQ, ?_⟩
    exact sp_of_carriesPlace hb (isSemilinearCoordEquiv_refl_of_algEquiv θ) hT hπ (φ := φ.toRingEquiv) t m hQ (fun f hf => ((hC a).1 _ f hf).1 P hP.1) hP
  refine nonempty_action_of_component_isos _ Γ (fun γ v w φ => ∃ θ, S γ v.1 w.1 θ ∧ CarriesVertexInducing (Φ v.1) (Φ w.1) θ v.2 w.2 φ) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro γ ⟨a, v⟩
    obtain ⟨θ, hθ⟩ := quo_T A γ (v := a) rfl
    obtain ⟨w, φ, t⟩ := exists_carriesVertexInducing (Φ a) (Φ _) hb (isSemilinearCoordEquiv_refl_of_algEquiv θ) v
    exact ⟨⟨_, w⟩, AlgEquiv.ofRingEquiv (f := φ) (map_algebraMap_of_isSemilinearCoordEquiv_refl (t.sl hb (isSemilinearCoordEquiv_refl_of_algEquiv θ) hπ)), θ, ⟨rfl, hθ⟩, t⟩
  · rintro γ ⟨a, v⟩ ⟨b, w⟩ ⟨b', w'⟩ φ φ' ⟨θ, s, t⟩ ⟨θ', s', t'⟩
    obtain rfl : b = b' := s.1.symm.trans s'.1
    obtain rfl := us _ _ _ _ _ s s'
    refine congrArg _ (((Φ b).all _ _ ((Φ b).ga w)).unique ⟨rfl, rfl⟩ ⟨t'.i.trans t.i.symm, ValuationSubring.ext _ _ fun y => ?_⟩)
    obtain ⟨f, rfl⟩ := θ.surjective y
    exact (t'.R f).trans (t.R f).symm
  · rintro γ v w φ φ' ⟨θ, s, t⟩ ⟨θ', s', t'⟩
    obtain rfl := us _ _ _ _ _ s s'
    refine AlgEquiv.ext fun y => ?_
    obtain ⟨f, hf, rfl⟩ := ((Φ v.1).rs v.2).sur y
    exact (t.r f hf).trans (t'.r f hf).symm
  · exact fun v => ⟨AlgEquiv.refl, ⟨by rw [map_one]; rfl, fun f => by rw [map_one]; rfl⟩, rfl, fun _ => Iff.rfl, fun _ _ => rfl⟩
  · rintro γ γ' v w u φ φ' ⟨θ, s, t⟩ ⟨θ', s', t'⟩
    refine ⟨θ.trans θ', ⟨?_, fun f => ?_⟩, t'.i.trans t.i, fun f => (t'.R _).trans (t.R f), fun f hf => ?_⟩
    · rw [map_mul]; exact (congrArg (A.V γ') s.1).trans s'.1
    · rw [map_mul]; exact (s'.2 _).trans (congrArg θ' (s.2 f))
    · exact (congrArg φ' (t.r f hf)).trans (t'.r _ ((t.R f).2 hf))
  · rintro γ z ⟨⟨b, v⟩, p⟩ w ⟨⟨b', v'⟩, p'⟩ φ φ' ⟨θ, s, t⟩ m ⟨θ', s', t'⟩ m' e hz
    rw [hq]
    have ne : z ≠ w := by
      obtain ⟨η, rfl, rfl⟩ := hz
      exact fun e => (hv η).2 (hi e).symm
    rcases (hq _ _).1 hz with ⟨a, δ, ε, rfl, rfl, -, d⟩ | ⟨⟨a, P⟩, ⟨a', P'⟩, ⟨η, e1, e2⟩, ⟨δ, rfl, d⟩, ⟨ε, rfl, d'⟩⟩
    · obtain rfl : b = b' := s.1.symm.trans s'.1
      obtain rfl := us _ _ _ _ _ s s'
      refine Or.inl ⟨b, ⟨v, p⟩, ⟨v', p'⟩, rfl, rfl, fun c => ne (e ?_), ?_⟩
      · exact congrArg (fun δ : (Φ b).GaussFamilyDirection => (⟨⟨b, δ.1⟩, δ.2⟩ : Σ v : Σ a, (Φ a).V, ((Φ v.1).F v.2).FunctionFieldPlace)) c
      · exact ed_of_carriesVertexInducing hb (isSemilinearCoordEquiv_refl_of_algEquiv θ) hT hπ (φ := φ.toRingEquiv) (φ1 := φ'.toRingEquiv) t m t' m' d
    · obtain ⟨Q, q1, -, q2⟩ := sp γ a b θ s δ ⟨v, p⟩ φ t m P d
      obtain ⟨Q', r1, -, r2⟩ := sp γ a' b' θ' s' ε ⟨v', p'⟩ φ' t' m' P' d'
      refine Or.inr ⟨⟨b, Q⟩, ⟨b', Q'⟩, ⟨A.H γ η, (A.ph γ η).trans (e1 ▸ q1), ?_⟩, ⟨⟨v, p⟩, rfl, q2⟩, ⟨⟨v', p'⟩, rfl, r2⟩⟩
      exact (congrArg X.nd (A.ι γ η)).trans ((A.ph γ _).trans ((congrArg (A.P γ) e2).trans r1))
  · rintro γ ⟨⟨a, v⟩, p⟩ φ ⟨θ, s, t⟩ m
    let δ : (Φ a).GaussFamilyDirection := ⟨v, p⟩
    have hx : ∀ x, In O π T ((Φ a).dw δ) x → ∃ P, CoordinatisedFunctionField.xp P = x ∧ (Φ a).SpecializesToDirection P δ := fun x hx => by
      by_contra hn
      have e := ((hC a).2.2 δ).2 x hx
      have e1 : ∀ ε, (Φ a).en ε = (Φ a).en δ ∧ (Φ a).AreEdgeDirections ε δ ↔ ε = δ := fun ε =>
        ⟨fun c => (hN a).1 _ _ c.1 c.2, fun c => c ▸ ⟨rfl, ed_refl _ _⟩⟩
      have e2 := one_le_ramificationIndex δ.2
      simp only [e1, finsum_cond_eq_left, not_exists.1 hn, finsum_false, finsum_zero] at e
      omega
    suffices γ = 1 ∨ ∃ w, VertexPlaceRelation Φ ⟨⟨a, v⟩, p⟩ w from this.imp id fun ⟨w, c⟩ => ((hq _ _).2 c).imp fun _ c => c.1
    by_cases an : IsAnnulusDirection π T ((Φ a).dw δ)
    · obtain ⟨j, hj, e⟩ := an
      obtain ⟨x, c⟩ := (hR.2 ((Φ a).dw δ)).1
      obtain ⟨P, -, d⟩ := hx x c
      obtain ⟨ε, c1, d1⟩ := (hC a).2.1 P j none (e ▸ d.1)
      obtain ⟨ζ, c2, d2⟩ := (hC a).2.1 P (T.pa j) (some (π ((T.c j - T.c (T.pa j)) / T.ρ (T.pa j)))) (by
        have := d.1
        rwa [e, rd, if_neg hj] at this)
      by_cases n : δ = ε
      · refine Or.inr ⟨_, Or.inl ⟨a, δ, ζ, rfl, rfl, fun n' => ?_, d.edge_of₂ hR.1 d2⟩⟩
        rw [← n', n, c1] at c2
        simp at c2
      · exact Or.inr ⟨_, Or.inl ⟨a, δ, ε, rfl, rfl, n, d.edge_of₂ hR.1 d1⟩⟩
    · obtain ⟨x, c⟩ := (hR.2 _).2.1 an
      obtain ⟨P, rfl, d⟩ := hx x c.2.1
      obtain ⟨Q, q1, q2, q3⟩ := sp γ a a θ s δ δ φ t m P d
      obtain rfl := (hN a).2.1 δ P Q c q2 d q3
      refine (A.fr γ _ q1).imp id fun ⟨η, e⟩ => ?_
      obtain ⟨w, hw, -⟩ := hR.1 (CoordinatisedFunctionField.xp (X.nd (X.ι η)).2)
      obtain ⟨j, ξ, rfl⟩ := exists_rd_eq (π := π) w
      obtain ⟨ε, -, d'⟩ := (hC _).2.1 _ j ξ hw
      exact ⟨_, Or.inr ⟨⟨a, P⟩, _, ⟨η, e, rfl⟩, ⟨δ, rfl, d⟩, ⟨ε, rfl, d'⟩⟩⟩
end ProPGrothendieck.NodalCurveReduction
