import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.CurveFamilies
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Reduction.ActionFromComponents

noncomputable section
namespace ProPGrothendieck.CurveFamilyReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (gen)
theorem exists_nodalCurve_action_of_component_isos {k : Type} [Field k] (Y : NodalCurve k) (Γ : Type) [Group Γ] (R : Γ → ∀ v w : Y.V, ((Y.C v).F ≃ₐ[RatFunc k] (Y.C w).F) → Prop)
    (ex : ∀ γ v, ∃ w θ, R γ v w θ) (u1 : ∀ γ v w w' θ θ', R γ v w θ → R γ v w' θ' → w = w')
    (u2 : ∀ γ v w θ θ', R γ v w θ → R γ v w θ' → θ = θ') (one : ∀ v, R 1 v v AlgEquiv.refl)
    (mul : ∀ γ γ' v w u θ θ', R γ v w θ → R γ' w u θ' → R (γ' * γ) v u (θ.trans θ'))
    (pr : ∀ γ (z z' w w' : Y.Pt) θ θ', R γ z.1 z'.1 θ → CarriesPlace θ z.2 z'.2 → R γ w.1 w'.1 θ' → CarriesPlace θ' w.2 w'.2 →
      (z' = w' → z = w) → Y.NodalPointRelation z w → Y.NodalPointRelation z' w')
    (fr : ∀ γ (z : Y.Pt) θ, R γ z.1 z.1 θ → CarriesPlace θ z.2 z.2 → γ = 1 ∨ z ∈ Set.range Y.nd) :
    ∃ A : Y.Ac Γ, (∀ γ v w, A.V γ v = w ↔ ∃ θ, R γ v w θ) ∧ ∀ γ z w, A.P γ z = w ↔ ∃ θ, R γ z.1 w.1 θ ∧ CarriesPlace θ z.2 w.2 := by
  obtain ⟨V, hV⟩ := exists_perm_hom_of_graph (fun γ v w => ∃ θ, R γ v w θ) ex (fun γ v w w' ⟨_, a⟩ ⟨_, b⟩ => u1 _ _ _ _ _ _ a b) (fun v => ⟨_, one v⟩)
    fun _ _ _ _ _ ⟨_, a⟩ ⟨_, b⟩ => ⟨_, mul _ _ _ _ _ _ _ a b⟩
  obtain ⟨P, hP⟩ := exists_perm_hom_of_graph (fun γ (z w : Y.Pt) => ∃ θ, R γ z.1 w.1 θ ∧ CarriesPlace θ z.2 w.2)
    (fun γ z => by
      obtain ⟨w, θ, h⟩ := ex γ z.1
      obtain ⟨Q, hQ⟩ := exists_carriesPlace_of_semilinear (isSemilinearCoordEquiv_refl_of_algEquiv θ) z.2
      exact ⟨⟨w, Q⟩, θ, h, hQ⟩)
    (by
      rintro γ z ⟨w, Q⟩ ⟨w', Q'⟩ ⟨θ, a, a'⟩ ⟨θ', b, b'⟩
      obtain rfl : w = w' := u1 _ _ _ _ _ _ a b
      obtain rfl := u2 _ _ _ _ _ a b
      refine congrArg _ (Subtype.ext (ValuationSubring.ext _ _ fun y => ?_))
      obtain ⟨f, rfl⟩ := θ.surjective y
      exact (a' f).trans (b' f).symm)
    (fun z => ⟨_, one z.1, fun _ => Iff.rfl⟩)
    fun _ _ _ _ _ ⟨_, a, a'⟩ ⟨_, b, b'⟩ => ⟨_, mul _ _ _ _ _ _ _ a b, fun f => (b' _).trans (a' f)⟩
  have hp : ∀ γ η, Y.NodalPointRelation (P γ (Y.nd η)) (P γ (Y.nd (Y.ι η))) := fun γ η => by
    obtain ⟨θ, a, a'⟩ := (hP γ (Y.nd η) _).1 rfl
    obtain ⟨θ', b, b'⟩ := (hP γ (Y.nd (Y.ι η)) _).1 rfl
    exact pr γ _ _ _ _ θ θ' a a' b b' (fun e => (P γ).injective e) ⟨η, rfl, rfl⟩
  obtain ⟨H, hH⟩ := exists_perm_hom_of_graph (fun γ η ζ => Y.nd ζ = P γ (Y.nd η)) (fun γ η => (hp γ η).imp fun _ h => h.1)
    (fun _ _ _ _ a b => Y.inj (a.trans b.symm)) (fun _ => by simp) fun _ _ _ _ _ a b => by rw [b, a, map_mul]; rfl
  have su : ∀ γ w, ∃ v θ, R γ v w θ := fun γ w => ((V γ).surjective w).imp fun v h => (hV _ _ _).1 h
  obtain ⟨F, hF⟩ := exists_perm_hom_of_graph (fun γ (f g : Y.Fn) => ∀ v w θ, R γ v w θ → g w = θ (f v))
    (fun γ f => by
      choose v θ h using su γ
      refine ⟨fun w => θ w (f (v w)), fun v' w θ' h' => ?_⟩
      obtain rfl : v' = v w := (V γ).injective (((hV _ _ _).2 ⟨_, h'⟩).trans ((hV _ _ _).2 ⟨_, h w⟩).symm)
      rw [u2 _ _ _ _ _ h' (h w)])
    (fun γ f g g' a b => funext fun w => by
      obtain ⟨v, θ, h⟩ := su γ w
      rw [a _ _ _ h, b _ _ _ h])
    (fun f v w θ h => by
      obtain rfl := u1 _ _ _ _ _ _ (one v) h
      rw [u2 _ _ _ _ _ h (one v)]; rfl)
    fun γ γ' f g g' a b v u θ h => by
      obtain ⟨w, θ1, h1⟩ := ex γ v
      obtain ⟨u', θ2, h2⟩ := ex γ' w
      have h3 := mul _ _ _ _ _ _ _ h1 h2
      obtain rfl := u1 _ _ _ _ _ _ h h3
      rw [u2 _ _ _ _ _ h h3, b _ _ _ h2, a _ _ _ h1]; rfl
  have hf := fun γ f => (hF γ f _).1 rfl
  let F1 : Γ → (Y.Fn ≃ₐ[RatFunc k] Y.Fn) := fun γ =>
    { toEquiv := F γ
      map_mul' := fun f g => (hF _ _ _).2 fun v w θ h => by
        show F γ f w * F γ g w = θ (f v * g v)
        rw [hf γ f _ _ _ h, hf γ g _ _ _ h, map_mul]
      map_add' := fun f g => (hF _ _ _).2 fun v w θ h => by
        show F γ f w + F γ g w = θ (f v + g v)
        rw [hf γ f _ _ _ h, hf γ g _ _ _ h, map_add]
      commutes' := fun u => (hF _ _ _).2 fun v w θ _ => (θ.commutes u).symm }
  have pv : ∀ γ z, (P γ z).1 = V γ z.1 := fun γ z => ((hV _ _ _).2 (((hP γ z _).1 rfl).imp fun _ h => h.1)).symm
  refine ⟨{ V := V, H := H, P := P, pv := pv, ph := fun γ η => (hH γ η _).1 rfl
            s := fun γ η => (congrArg Sigma.fst ((hH γ η _).1 rfl)).trans (pv _ _)
            F := MonoidHom.mk' F1 fun γ γ' => AlgEquiv.ext fun f => congrArg (· f) (map_mul F γ γ')
            ι := fun γ η => ?_, fv := fun γ f v => ?_, fp := fun γ f z => ?_, fr := fun γ z h => ?_ }, hV, hP⟩
  · obtain ⟨ζ, a, b⟩ := hp γ η
    exact (congrArg Y.ι ((hH γ η ζ).2 a)).trans ((hH _ _ _).2 b).symm
  · obtain ⟨θ, h⟩ := (hV γ v _).1 rfl
    exact (hf γ f _ _ _ h).congr_left.trans (map_eq_zero θ)
  · obtain ⟨θ, h, h'⟩ := (hP γ z _).1 rfl
    show F γ f _ ∈ _ ↔ _
    rw [hf γ f _ _ _ h]; exact h' _
  · obtain ⟨θ, a, b⟩ := (hP _ _ _).1 h
    exact fr γ z θ a b
abbrev smoothAsNodalCurve {K : Type} [Field K] (M : CoordinatisedFunctionField K) : NodalCurve K :=
  { V := Unit, H := Empty, C := fun _ => M, nd := fun η => η.elim, inj := fun η => η.elim, ι := id, inv := fun η => η.elim }
theorem smoothAsNodalCurve_dg_eq {K : Type} [Field K] (M : CoordinatisedFunctionField K) (v : Unit) : (smoothAsNodalCurve M).G.dg v = 2 * gen K M.F - 2 := by
  have : {η : Empty | (smoothAsNodalCurve M).G.s η = v} = ∅ := Set.eq_empty_of_isEmpty _
  show 2 * (gen K M.F : ℤ) - 2 + ({η : Empty | (smoothAsNodalCurve M).G.s η = v}.ncard : ℤ) = _
  rw [this]; simp
theorem smoothAsNodalCurve_eu_eq {K : Type} [Field K] (M : CoordinatisedFunctionField K) : (smoothAsNodalCurve M).G.eu = 2 * gen K M.F - 2 := by
  show ∑ v : Unit, (smoothAsNodalCurve M).G.dg v = _
  exact (Fintype.sum_unique (ι := Unit) _).trans (smoothAsNodalCurve_dg_eq M _)
theorem levelFixedVertex_of_freeEdgeActionFixesVertex : SurfaceActionWeightCriterion.G0 → NodalCurveReduction.ReductionGraphStatement → NodalCurveReduction.ReductionNodesStatement → FreeEdgeActionFixesVertex → LevelFixedVertex := by
  intro _ hG hN hO K _ _ _ k _ _ _ O π hπ T B M Φ hT hE p Γ _ ρ hD _ hf
  have hA : (smoothAsNodalCurve M).IsAdmissibleNodalCurve B (gen K M.F) := ⟨⟨⟨()⟩, fun _ _ _ _ h => h⟩, fun v => hD.2.2.2.2.1.le.trans (smoothAsNodalCurve_dg_eq M v).ge, smoothAsNodalCurve_eu_eq M,
    ⟨_, (hT.ne T.o).2⟩, fun _ => hE, fun η => η.elim⟩
  obtain ⟨H, _, nd, hi, ι, hv, hq⟩ := hG K k O π hπ T B _ (smoothAsNodalCurve M) (fun _ => Φ) hT hA
  obtain ⟨hC, he⟩ := hN K k O π hπ T B _ (smoothAsNodalCurve M) (fun _ => Φ) H nd hi ι hv hT hA hq
  rw [smoothAsNodalCurve_eu_eq] at he
  have s : NodalCurveReduction.PreservesTreeAndInducesResidue O π T (RingEquiv.refl K) (RingEquiv.refl k) := ⟨fun _ => Iff.rfl, fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩, fun j hj => (hT.up j hj).2⟩
  have o : ∀ γ, LiesOverFixingCoordinate (RingEquiv.refl K) (ρ γ).toRingEquiv := fun γ => ⟨(isSemilinearCoordEquiv_refl_of_algEquiv (ρ γ)).cs, (isSemilinearCoordEquiv_refl_of_algEquiv (ρ γ)).x⟩
  have lf : ∀ γ (v w : Φ.V), MapsVertex (ρ γ).toRingEquiv v w → ∃ φ : (Φ.F v).F ≃ₐ[RatFunc k] (Φ.F w).F, ∀ f ∈ Φ.R v, φ (Φ.r v f) = Φ.r w (ρ γ f) := fun γ v w m => by
    obtain ⟨τ, a, b⟩ := exists_vertexField_equiv_of_mv hπ s (o γ) m
    exact ⟨AlgEquiv.ofRingEquiv (f := τ) (map_algebraMap_of_isSemilinearCoordEquiv_refl ⟨a.1, a.2⟩), b⟩
  have md : ∀ γ (δ ε : Φ.GaussFamilyDirection) (φ : (Φ.F δ.1).F ≃ₐ[RatFunc k] (Φ.F ε.1).F), MapsVertex (ρ γ).toRingEquiv δ.1 ε.1 →
      (∀ f ∈ Φ.R δ.1, φ (Φ.r δ.1 f) = Φ.r ε.1 (ρ γ f)) → CarriesPlace φ δ.2 ε.2 → MapsDirection (ρ γ).toRingEquiv δ ε := fun γ δ ε φ m t q =>
    (md_iff_mp m (τ := φ.toRingEquiv) t).2 q
  obtain ⟨A, hV, hP⟩ := exists_nodalCurve_action_of_component_isos (rc (X := smoothAsNodalCurve M) (fun _ => Φ) H nd hi ι hv) Γ
    (fun γ v w φ => MapsVertex (ρ γ).toRingEquiv v.2 w.2 ∧ ∀ f ∈ Φ.R v.2, φ (Φ.r v.2 f) = Φ.r w.2 (ρ γ f))
    (fun γ v => by
      obtain ⟨w, m, -⟩ := existsUnique_vertex_mv s (o γ) Φ v.2
      obtain ⟨φ, t⟩ := lf γ _ _ m
      exact ⟨⟨(), w⟩, φ, m, t⟩)
    (fun γ v w w' φ φ' a b => congrArg (Sigma.mk ()) ((existsUnique_vertex_mv s (o γ) Φ v.2).unique a.1 b.1))
    (fun γ v w φ φ' a b => AlgEquiv.ext fun y => by
      obtain ⟨f, hf, rfl⟩ := (Φ.rs v.2).sur y
      exact (a.2 f hf).trans (b.2 f hf).symm)
    (fun v => by rw [map_one]; exact ⟨⟨rfl, fun _ => Iff.rfl⟩, fun _ _ => rfl⟩)
    (fun γ γ' v w u φ φ' a b => by
      rw [map_mul]
      exact ⟨⟨b.1.1.trans a.1.1, fun f => (b.1.2 _).trans (a.1.2 f)⟩, fun f hf => (congrArg φ' (a.2 f hf)).trans (b.2 _ ((a.1.2 f).2 hf))⟩)
    (by
      rintro γ z ⟨⟨b, v⟩, p⟩ w ⟨⟨b', v'⟩, p'⟩ φ φ' t m t' m' e hz
      rw [hq]
      have ne : z ≠ w := by
        obtain ⟨η, rfl, rfl⟩ := hz
        exact fun e => (hv η).2 (hi e).symm
      rcases (hq _ _).1 hz with ⟨a, δ, ε, rfl, rfl, -, d⟩ | ⟨_, _, ⟨η, -⟩, -⟩
      · refine Or.inl ⟨(), ⟨v, p⟩, ⟨v', p'⟩, rfl, rfl, fun c => ne (e ?_), ?_⟩
        · exact congrArg (fun δ : Φ.GaussFamilyDirection => (⟨⟨(), δ.1⟩, δ.2⟩ : Σ v : Σ _ : Unit, Φ.V, (Φ.F v.2).FunctionFieldPlace)) c
        · exact ed_of_md hπ s (o γ) (md γ δ ⟨v, p⟩ φ t.1 t.2 m) (md γ ε ⟨v', p'⟩ φ' t'.1 t'.2 m') d
      · exact η.elim)
    (fun γ z φ t m => Or.inl (hf γ ⟨z.1.2, z.2⟩ (md γ ⟨z.1.2, z.2⟩ ⟨z.1.2, z.2⟩ φ t.1 t.2 m)))
  obtain ⟨v, h1, h2⟩ := hO k p _ Γ A hC (he ▸ hD) fun γ η e => by
    obtain ⟨φ, t, m⟩ := (hP γ _ _).1 ((A.ph γ η).symm.trans (congrArg nd e))
    exact hf γ ⟨(nd η).1.2, (nd η).2⟩ (md γ ⟨_, _⟩ ⟨_, _⟩ φ t.1 t.2 m)
  refine ⟨v.2, fun w => ⟨fun m => congrArg (fun u : Σ _ : Unit, Φ.V => u.2) ((h1 ⟨(), w⟩).1 fun γ => (hV _ _ _).2 ((lf γ _ _ (m γ)).imp fun _ t => ⟨m γ, t⟩)), ?_⟩, ?_⟩
  · rintro rfl γ
    obtain ⟨_, t, -⟩ := (hV γ v v).1 ((h1 v).2 rfl γ)
    exact t
  · rw [he] at h2
    change 2 * (gen k (Φ.F v.2).F : ℤ) - 2 = _ at h2
    omega
end ProPGrothendieck.CurveFamilyReduction
